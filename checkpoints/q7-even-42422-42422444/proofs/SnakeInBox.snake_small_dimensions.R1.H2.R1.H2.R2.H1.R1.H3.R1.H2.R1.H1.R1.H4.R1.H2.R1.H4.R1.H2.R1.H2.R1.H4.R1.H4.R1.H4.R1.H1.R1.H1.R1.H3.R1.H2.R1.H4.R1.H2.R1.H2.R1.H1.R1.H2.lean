import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s37058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 6124994653782087483412) (lf 90117)) (node (lf 123708011454621) (lf 123154631229512) (lf 1044936280029069354) (lf 123708011454621)) (node (lf 175926222913568) (lf 1026919677798449204) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1103496269055787046) (lf 1843297) (lf 1843297))) (node (node (lf 1269899) (lf 3391845) (lf 7453376399873705295892) (lf 1269899)) (node (lf 11879637157) (lf 125351439925255) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489704943750) (lf 1116992771199942710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 891794094777597960) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801122323) (lf 1035913685531148316) (lf 8781532967083465801750) (lf 46732801122323)) (node (lf 12819243183) (lf 8486367050803601473564) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791076936) (lf 1116998268758081600) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 792726996127137800) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 100059450884107) (lf 7674701306558673305632) (lf 1286173)) (node (lf 105015642841239) (lf 8412580083304722071596) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 134701314785288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 5903633720499123699724) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597573) (lf 3195205) (lf 6493974571253223391252) (lf 1597573)) (node (lf 12013838499) (lf 1008922871206674443) (lf 8781532981377116962864) (lf 12013838499)) (node (lf 5033730115) (lf 981883681927544884) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 134704134553680) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 3359091) (lf 828747003898052630) (lf 647179)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 116555346772026) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257893) (lf 936831191234035720) (lf 15638257893) (lf 15638257893))) (node (node (lf 12147925125) (lf 954857684640038923) (lf 7305649328194964455450) (lf 12147925125)) (node (lf 12953460909) (lf 8412679153700431380508) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 8043744303011894837332) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 107764488110088) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 1116992772475125814) (lf 7305676355290286866468) (lf 121506572230797)) (node (lf 136902151184567) (lf 8265105209906579554348) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 1103475376589717516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 6125039685380314759180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 11611185315) (lf 1026938369496236043) (lf 1071965575314260038) (lf 11611185315)) (node (lf 55530236715075) (lf 7822284278442500816950) (lf 55530236715075) (lf 55530236715075)) (node (lf 7047258149) (lf 1103512763877933126) (lf 7047258149) (lf 7047258149))) (node (node (lf 1433759) (lf 3416479) (lf 8781370837496880168982) (lf 1433759)) (node (lf 3020251173) (lf 7822230220953321111580) (lf 3020251173) (lf 3020251173)) (node (lf 14027366541) (lf 126450951569466) (lf 14027366541) (lf 14027366541)) (node (lf 876645) (lf 765699900402040840) (lf 876645) (lf 876645))) (node (node (lf 12282224791) (lf 94567328989228) (lf 909828290133966874) (lf 12282224791)) (node (lf 3691405347) (lf 810742494819418156) (lf 3691405347) (lf 3691405347)) (node (lf 1531270608053633044) (lf 8265123247394833252438) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161192) (lf 999906875724562440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112411) (lf 7114014731) (lf 7674638259462424887334) (lf 4228112411)) (node (lf 1414164371814629402) (lf 1116987273641803820) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810651) (lf 1103469879702585366) (lf 1810651) (lf 1810651)) (node (lf 3440925) (lf 7453232280287582666764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3473751) (lf 8560081965106489327636) (lf 188423)) (node (lf 1368103) (lf 119856096428122) (lf 8781695121958818873412) (lf 1368103)) (node (lf 47834058006599) (lf 8265105215404137693238) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 101164465094664) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3422740499) (lf 864776894657298443) (lf 7231916392896497319958) (lf 3422740499)) (node (lf 846773498580123788) (lf 8486322014807327686684) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 8486466149786613104704) (lf 6375989319) (lf 6375989319)) (node (lf 16040927441) (lf 882795691481792520) (lf 16040927441) (lf 16040927441))) (node (node (lf 1269787) (lf 981883680853491723) (lf 6494001599448057430048) (lf 1269787)) (node (lf 9002857885867424645268) (lf 8412535047308448284716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1035947768177016922) (lf 65426780905495) (lf 65426780905495)) (node (lf 15973728446) (lf 5682263784414951669772) (lf 15973728446) (lf 15973728446))) (node (node (lf 53330676293663) (lf 1035933474257109003) (lf 7674737338654227218470) (lf 53330676293663)) (node (lf 34638576148527) (lf 1008905279020417076) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 1103490771094913056) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 999900281742016524) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 7231799298206673846292) (lf 286727)) (node (lf 123708011454609) (lf 126453166161992) (lf 8560172049193664806954) (lf 123708011454609)) (node (lf 106115691389089) (lf 8043735278220454035508) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 1103496269324222506) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9887652997285959254020) (lf 3457383) (lf 8781541973183208931348) (lf 9887652997285959254020)) (node (lf 15637815463) (lf 1117018060974129252) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874311) (lf 1008911876090232890) (lf 57729796874311) (lf 57729796874311)) (node (lf 8781695141208057757862) (lf 1044916484389896200) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46732801122309) (lf 1116978477548142603) (lf 8560181045397803286550) (lf 46732801122309)) (node (lf 16040452267) (lf 981870486714122268) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 1035944469373550664) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 891806189405683720) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 954863182198259723) (lf 7674728328156437577760) (lf 18143888187405)) (node (lf 135801968320663) (lf 963864884029227052) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950551) (lf 134702925594632) (lf 16711950551) (lf 16711950551)) (node (lf 3178765) (lf 828744804203675660) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3260743) (lf 7674566191972782178324) (lf 1597575)) (node (lf 15235080355) (lf 1035944471588290644) (lf 882809992917844030) (lf 15235080355)) (node (lf 6644392003) (lf 1008905279691817012) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 1103490773108179006) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961593105864873558022) (lf 3506547) (lf 7674539171474529533974) (lf 9961593105864873558022)) (node (lf 58827831861283) (lf 774704902646890524) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 117654858416186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016101) (lf 720660604922314760) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136348821) (lf 1008900883591462956) (lf 7305658335394219212826) (lf 117110136348821)) (node (lf 12953460909) (lf 8486484144393913319452) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 8412697198885266473044) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 122058139484168) (lf 7986798647) (lf 7986798647))) (node (node (lf 6936696433977169445004) (lf 9060286522) (lf 882806693040783396) (lf 6936696433977169445004)) (node (lf 12953526453) (lf 8265123224305089069100) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350171) (lf 1103490769752735756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 7305631306099873546252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 8560036929110215540756) (lf 2483200005)) (node (lf 125906229436579) (lf 117657073172566) (lf 999913478834339920) (lf 125906229436579)) (node (lf 14295802051) (lf 864791191127326774) (lf 14295802051) (lf 14295802051)) (node (lf 128108474425541) (lf 1103512764146368586) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10805715085) (lf 117656804573195) (lf 7674584207470803320854) (lf 10805715085)) (node (lf 3020201997) (lf 8412526031313100505116) (lf 3020201997) (lf 3020201997)) (node (lf 114362766885004) (lf 1026926274868215872) (lf 114362766885004) (lf 114362766885004)) (node (lf 61030076833871) (lf 882793492458504200) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118209782145171) (lf 819754091852234759) (lf 7305793443383040573466) (lf 118209782145171)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 8412724221582542372950) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 936857579513495560) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805829787) (lf 136348770959418) (lf 909828290939273254) (lf 10805829787)) (node (lf 12953559213) (lf 7822239241346715402292) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1103490770423824406) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 828755799320117260) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3440987) (lf 909828289731313684) (lf 1368199)) (node (lf 10846928735012479320070) (lf 1026943869403299936) (lf 8781695123058330501190) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 8265123229802647207990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 936825693675814920) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10403094675) (lf 954848888546885643) (lf 891813891356016662) (lf 10403094675)) (node (lf 3288719403) (lf 954848888547131420) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8412697187890150195264) (lf 14027448523) (lf 14027448523)) (node (lf 15973810384) (lf 1044925280483049480) (lf 15973810384) (lf 15973810384))) (node (node (lf 50031738740763) (lf 1008905281906409524) (lf 7674593220167616217120) (lf 50031738740763)) (node (lf 65424633159703) (lf 864785690750566444) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248573974) (lf 9150612004428334268512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225564) (lf 1116998269764829248) (lf 7674755353052736733222) (lf 10625756967207516225564)) (node (lf 106115691372703) (lf 1116991671687921716) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 1103512761327796256) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8560145011103226118156) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 8191029990041315360788) (lf 286739)) (node (lf 2885984291) (lf 136348770959432) (lf 8560226092389193351210) (lf 2885984291)) (node (lf 106115557105825) (lf 9150539922645040398388) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 1103490772168654896) (lf 15101321377) (lf 15101321377))) (node (node (lf 10537279629) (lf 3457387) (lf 8781559987581718446100) (lf 10537279629)) (node (lf 15637880997) (lf 126450951569419) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 116553870278714) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 738672804676943880) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645083369476) (lf 819749693805658123) (lf 8560289131788860375062) (lf 10182981059645083369476)) (node (lf 1450033) (lf 85769021095964) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 1026940568519524424) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 855780690384781320) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305586188) (lf 1035927978913873974) (lf 7674737335355692335136) (lf 1279039888305586188)) (node (lf 9076626847213796245654) (lf 94565114118188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 134704133701640) (lf 1843413) (lf 1843413)) (node (lf 3293453) (lf 7674521151578461880332) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3457353) (lf 6125057704176870785044) (lf 1335443)) (node (lf 1351717) (lf 1117009263874179083) (lf 936856486981271620) (lf 1351717)) (node (lf 15235326147) (lf 9150611980239078457396) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103496271069052996) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 3408249) (lf 6493974572352735019030) (lf 1433745)) (node (lf 95669055742090) (lf 8412490002516081475612) (lf 95669055742090) (lf 95669055742090)) (node (lf 981897982089117834) (lf 1117012562409111610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960523) (lf 882790193923571720) (lf 7449960523) (lf 7449960523))) (node (node (lf 47832447049751) (lf 1026915279751708683) (lf 7305676349792728727578) (lf 47832447049751)) (node (lf 1450129) (lf 8486511165991677591580) (lf 1450129) (lf 1450129)) (node (lf 14430134467) (lf 8486511196778003169364) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 891817184522125320) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414155484147122316) (lf 119852807700491) (lf 7674728330355460833316) (lf 8117414155484147122316)) (node (lf 16711622837) (lf 9150566939844758159404) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1103469879568367636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 6125057699778824273932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 7231889370199221420052) (lf 11074117765)) (node (lf 12148056197) (lf 1008926169741606923) (lf 8560226103384309628990) (lf 12148056197)) (node (lf 14295801989) (lf 7896161326730020814902) (lf 14295801989) (lf 14295801989)) (node (lf 1099005867797004452) (lf 666609712007053320) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14027071633) (lf 774704906874748956) (lf 7305658333195195957270) (lf 14027071633)) (node (lf 103915460059301) (lf 819740897981153308) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 8265096213702441074752) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 999887084514967560) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237141) (lf 864790088797028363) (lf 8560181047596826542106) (lf 1237141)) (node (lf 169328347856932) (lf 9150395803058917769260) (lf 169328347856932) (lf 169328347856932)) (node (lf 9003002017000365523092) (lf 9150611998930776129622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 936859778536783880) (lf 1810621) (lf 1810621))) (node (node (lf 10671579287) (lf 954868683179196480) (lf 1071957877524906022) (lf 10671579287)) (node (lf 12684992669) (lf 8412535051706494795828) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1103509462121775126) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 8560054939110678544396) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188989884648439812) (lf 3211615) (lf 7305766418486741418004) (lf 1188989884648439812)) (node (lf 88859811120685952352403462) (lf 123154362876000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 9150566945342316298294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 675621309442588680) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12013723795) (lf 981870490002604060) (lf 1071957876451164182) (lf 12013723795)) (node (lf 3154468903) (lf 1035913683047759900) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 8412724209487914467392) (lf 13893198023) (lf 13893198023)) (node (lf 15570960560) (lf 855775192826560520) (lf 15570960560) (lf 15570960560))) (node (node (lf 85232590957989897410068490) (lf 1035926879402246196) (lf 7231916398394055458848) (lf 85232590957989897410068490)) (node (lf 105015777091763) (lf 1026915279751823404) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716439) (lf 1117018059967381604) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 116557292929096) (lf 8560226090190170095654) (lf 12953329823)) (node (lf 12819292335) (lf 8043645206227906461748) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099727) (lf 1103489671851704356) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 8191246158425383026700) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 828747003763834900) (lf 1106053)) (node (lf 3422871587) (lf 981901273039798283) (lf 7305793455477668479024) (lf 3422871587)) (node (lf 869299194036617376) (lf 963869283418030132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101206689) (lf 1103509463866605616) (lf 15101206689) (lf 15101206689))) (node (node (lf 11611119757) (lf 3285391) (lf 8560289130689348747284) (lf 11611119757)) (node (lf 127555161342116) (lf 1117019160754192486) (lf 127555161342116) (lf 127555161342116)) (node (lf 12101532526851584983048) (lf 981901273039798330) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500738633) (lf 101165136265224) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117108525670547) (lf 94567328596012) (lf 828750302701420570) (lf 117108525670547)) (node (lf 167130062790702) (lf 8412670146501176623132) (lf 167130062790702) (lf 167130062790702)) (node (lf 5839167571) (lf 125351439925320) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 936845484885409800) (lf 2007269) (lf 2007269))) (node (node (lf 121506840682651) (lf 100064618692662) (lf 8560226086891635212320) (lf 121506840682651)) (node (lf 12416639157) (lf 8486457131592242069548) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1103463281961631756) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3244363) (lf 8191093040436098662420) (lf 1089541)) (node (lf 55528894341157) (lf 981902375839809622) (lf 909835988728627270) (lf 55528894341157)) (node (lf 14161633475) (lf 954863182198292534) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 1103492972668338246) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695883) (lf 3506553) (lf 7305631311597431685142) (lf 1695883)) (node (lf 26941055131685) (lf 6715425576528734748700) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832722117) (lf 1117015860944044090) (lf 14832722117) (lf 14832722117)) (node (lf 7181262891) (lf 999883785980035080) (lf 7181262891) (lf 7181262891))) (node (node (lf 10256777044239291965446) (lf 1035922481624170540) (lf 828759098794573850) (lf 10256777044239291965446)) (node (lf 3959857203) (lf 9150611967044938924060) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1026937270387376212) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1071961172301299720) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846487) (lf 125353654517818) (lf 8781415882289246978086) (lf 2214846487)) (node (lf 2039993) (lf 1026915280154820652) (lf 2039993) (lf 2039993)) (node (lf 990912328639266970) (lf 1103490770289606676) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244315) (lf 6494001588452941152268) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 7231916391796985692180) (lf 13221798021)) (node (lf 125906229502117) (lf 1026940571136852058) (lf 8560181070686570725444) (lf 125906229502117)) (node (lf 1630279) (lf 8486457137089800208438) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 738667307118723080) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 819740897712504843) (lf 7231889371298733047830) (lf 1543675923)) (node (lf 103915728511117) (lf 7896026204447548293148) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 9150539929242110165056) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 765702099425329160) (lf 16040911023) (lf 16040911023))) (node (node (lf 1319061) (lf 954862082686615563) (lf 7231862355198526914592) (lf 1319061)) (node (lf 9002857885867424759972) (lf 7822239236948668891180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1008926170412744794) (lf 47834326425623) (lf 47834326425623)) (node (lf 16040845503) (lf 1044949469739221000) (lf 16040845503) (lf 16040845503))) (node (node (lf 14966579351) (lf 1008911878707740736) (lf 8191237165519779430438) (lf 14966579351)) (node (lf 35738356244527) (lf 98960878813236) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001999) (lf 1103492969715548186) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260709) (lf 7674638245168773726220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 221195) (lf 3440993) (lf 7674728321559367811092) (lf 221195)) (node (lf 15503581351) (lf 1035953265466703879) (lf 15503581351) (lf 15503581351)) (node (lf 963883583311200390) (lf 8486529194683838267446) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526567) (lf 792714901499052040) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 1026906483658555403) (lf 7453367393773962166294) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 7896071240443822080028) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 8486529200181396406336) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 936839987327189000) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 98965375500340) (lf 882806692772347936) (lf 8043492070650799079562)) (node (lf 135802505339063) (lf 864785691287486508) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631495) (lf 134700240912392) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 12953329821) (lf 119855827861576) (lf 882806693443436586) (lf 12953329821)) (node (lf 35738356162593) (lf 864790091615698996) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 1103509463061299236) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 8781587004781436207116) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 6272568606372032331796) (lf 155653)) (node (lf 12953329809) (lf 125353386082376) (lf 7305766430581369323562) (lf 12953329809)) (node (lf 106115691421881) (lf 1035926877187407924) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 1103478677137915946) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3457381) (lf 7674737328758622568468) (lf 1400971)) (node (lf 12416508069) (lf 125353386131556) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 954868679756480570) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 909808493555515400) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29139004465157) (lf 85770967531548) (lf 7453376400973216923670) (lf 29139004465157)) (node (lf 16040468655) (lf 864776897476165660) (lf 16040468655) (lf 16040468655)) (node (lf 184723389923400) (lf 981901273039798344) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007267) (lf 101166478606344) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 864791193073483830) (lf 8560145022098342395936) (lf 18143888236565)) (node (lf 105015642742935) (lf 8486367059599694495788) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255893) (lf 134701583253512) (lf 15101255893) (lf 15101255893)) (node (lf 3260681) (lf 6051207673089068548108) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1138823) (lf 3162439) (lf 7010483405318030360596) (lf 1138823)) (node (lf 15235063971) (lf 1008922874092453972) (lf 7453376415266868084784) (lf 15235063971)) (node (lf 5033746499) (lf 9150566944242804670516) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 134705074077790) (lf 7181492323) (lf 7181492323))) (node (node (lf 385055) (lf 3391859) (lf 7231817313704694988822) (lf 385055)) (node (lf 58827831877675) (lf 6715389547731715719196) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175256455500754599946) (lf 1117009263874179130) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016103) (lf 999881586956746760) (lf 16712016103) (lf 16712016103))) (node (node (lf 14295408773) (lf 954857688331354156) (lf 6272640667264605274138) (lf 14295408773)) (node (lf 11879686289) (lf 963856089278496796) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 963886875604074580) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 108863999754248) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638221) (lf 105562176487482) (lf 7010555471708161441828) (lf 103914654638221)) (node (lf 1515703) (lf 8412679162496524402732) (lf 1515703) (lf 1515703)) (node (lf 1558297154224209946) (lf 1103478675124649996) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195157) (lf 6493974566855176880140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 7305658332095684329492) (lf 1409392645)) (node (lf 12148056227) (lf 1026938372113596502) (lf 936859785516154954) (lf 12148056227)) (node (lf 55531042054213) (lf 7896071254737473241142) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 1103496271471706186) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695903) (lf 3383707) (lf 6125057705276382412822) (lf 1695903)) (node (lf 26941055082509) (lf 7896017197248293535772) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832771213) (lf 136347495776314) (lf 14832771213) (lf 14832771213)) (node (lf 876589) (lf 792721498568917000) (lf 876589) (lf 876589))) (node (node (lf 14429708439) (lf 1116987274648551468) (lf 936849887898239002) (lf 14429708439)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 8412697199984778100822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161192) (lf 1044942872669356040) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112407) (lf 9329000506) (lf 855785095410728998) (lf 4228112407)) (node (lf 1414164371814563866) (lf 819754092120686644) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 1103478675795738646) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 7674593209172499939340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3490135) (lf 8781442893991406600212) (lf 319495)) (node (lf 30239724199971) (lf 1117012563415990362) (lf 8560199086184591867974) (lf 30239724199971)) (node (lf 56630151028807) (lf 8412679167994082541622) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 882782497342062600) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570224147) (lf 85770967253020) (lf 7305703369191469744150) (lf 5570224147)) (node (lf 846771849111306380) (lf 819740901202378780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 963875880487796800) (lf 7449731143) (lf 7449731143)) (node (lf 16040927409) (lf 891802890870751240) (lf 16040927409) (lf 16040927409))) (node (node (lf 32437673631771) (lf 981883684142137396) (lf 828753601639006240) (lf 32437673631771)) (node (lf 1499191) (lf 8486322023603420708908) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 1117012562409242714) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 5903624713299868942348) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293661) (lf 1035933476740448320) (lf 8191246172719034187814) (lf 53330676293661)) (node (lf 11732417495893667069982) (lf 1026919677798334516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913148743045081579550) (lf 1103496268653133856) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 1044936278015803404) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 7305586274501646270484) (lf 155659)) (node (lf 8265006124671624773776) (lf 9060565064) (lf 8560181056392919564330) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 8265096207105371308084) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556703776) (lf 1103509463463952426) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1206980094170578948) (lf 3228009) (lf 7674755343157132083220) (lf 1206980094170578948)) (node (lf 15637880999) (lf 1117018059967332363) (lf 15637880999) (lf 15637880999)) (node (lf 44535120453641) (lf 1026926274868150330) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 1071938082556772360) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182836931262867980292) (lf 1116978478823964700) (lf 8781541974282720559126) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 1008892084880998428) (lf 12819226791) (lf 12819226791)) (node (lf 1712335) (lf 116555346772040) (lf 1712335) (lf 1712335)) (node (lf 2023635) (lf 909820588183601160) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305635348) (lf 1008906381149601846) (lf 8560172043696106668064) (lf 1279039888305635348)) (node (lf 7010591510958326464662) (lf 981879282807144492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843415) (lf 134703328296968) (lf 1843415) (lf 1843415)) (node (lf 3195149) (lf 7231799293808627335180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8191075026037589147668) (lf 1204363)) (node (lf 12013887651) (lf 1035944469373550603) (lf 891817192172601406) (lf 12013887651)) (node (lf 13356277955) (lf 9150593965840568942644) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1103496270666399806) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 3539315) (lf 8781343815899115896854) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 1026940568519524410) (lf 13893198019) (lf 13893198019)) (node (lf 1908965) (lf 747682203089190920) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283269) (lf 1008900883859898412) (lf 7674593216869081333786) (lf 117110136283269)) (node (lf 11879686289) (lf 981870487788011548) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 8486484175180238897236) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 127555697704968) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117288054694580748428) (lf 4832313355) (lf 891813892295540772) (lf 8117288054694580748428)) (node (lf 12953526453) (lf 8412697176895033917484) (lf 12953526453) (lf 12953526453)) (node (lf 121510733373595) (lf 1103496267310956556) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 7453205258689818394636) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 8781397857995132813332) (lf 4630683653)) (node (lf 12148121765) (lf 1117010364392734806) (lf 1044949475108126800) (lf 12148121765)) (node (lf 15369543875) (lf 954863182198407222) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 1103509466014089296) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456909) (lf 123154362793995) (lf 8191093041535610290198) (lf 11879456909)) (node (lf 97318390292645) (lf 8486313007608072929308) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960239353996) (lf 105560230395968) (lf 120960239353996) (lf 120960239353996)) (node (lf 61030076833839) (lf 891800691847462920) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 118209782210711) (lf 819754091852234763) (lf 7453376403172240179226) (lf 118209782210711)) (node (lf 12282388627) (lf 8412526040109193527340) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 1008923971389489238) (lf 14832804037) (lf 14832804037)) (node (lf 1121531563521933496) (lf 999907975236206600) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805829783) (lf 105562176553024) (lf 936849888703545382) (lf 10805829783)) (node (lf 12953559197) (lf 7896026217641687826484) (lf 12953559197) (lf 12953559197)) (node (lf 1810645) (lf 1103492969447112726) (lf 1810645) (lf 1810645)) (node (lf 3244321) (lf 7010528436916257636364) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3473755) (lf 936849887495585812) (lf 1630343)) (node (lf 10847144907794593103878) (lf 1035951068658057312) (lf 8560226109981379395658) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 8412697182392592056374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 999876089398525960) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013707411) (lf 954848892238331932) (lf 909828289865531414) (lf 12013707411)) (node (lf 3288719399) (lf 981870486714007580) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8486484164185122619456) (lf 14027448519) (lf 14027448519)) (node (lf 15973810352) (lf 765703198936973320) (lf 15973810352) (lf 15973810352))) (node (node (lf 50031738707987) (lf 1026919677798285319) (lf 8560036935707285307424) (lf 50031738707987)) (node (lf 11437512784544503578662) (lf 954857684640153644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038163) (lf 1117015860944126048) (lf 14967038163) (lf 14967038163)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))) (node (node (lf 1297089473536073758) (lf 1116998268757737483) (lf 8560199068592405823526) (lf 1297089473536073758)) (node (lf 12953575607) (lf 864790089333997620) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1103475378200330276) (lf 15101321431) (lf 15101321431)) (node (lf 3244331) (lf 7305793435686459179020) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 8559964871516177481748) (lf 548883)) (node (lf 3422855203) (lf 963886877550231636) (lf 882806693846089776) (lf 3422855203)) (node (lf 869299194305118384) (lf 8043744285419708792884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025113761) (lf 1103492971191943216) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11611021453) (lf 3162479) (lf 8191291198819703324692) (lf 11611021453)) (node (lf 15637881009) (lf 126453166194790) (lf 15637881009) (lf 15637881009)) (node (lf 57729259970569) (lf 123151745351738) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 747680004065902600) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10537312403) (lf 819749699509993516) (lf 6051252716781923729434) (lf 10537312403)) (node (lf 1369129474381430828) (lf 1116978477548503068) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712273) (lf 119853881704520) (lf 1712273) (lf 1712273)) (node (lf 1728691) (lf 882802288551657480) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397525) (lf 1035927976698888203) (lf 8191246169420499304480) (lf 88521223397525)) (node (lf 9076653869361651826838) (lf 1116987273641525292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 134705073340424) (lf 2040021) (lf 2040021)) (node (lf 3326221) (lf 8191029985643268849676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3490121) (lf 6493992585651732906004) (lf 1597587)) (node (lf 29140078338083) (lf 1117009265149542484) (lf 999906881764573252) (lf 29140078338083)) (node (lf 13624729795) (lf 1035926877456089140) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 1103503967650562116) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1695889) (lf 3424633) (lf 828750302432985110) (lf 1695889)) (node (lf 94569476931722) (lf 8486276978811053899804) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027415749) (lf 1026943867054456890) (lf 14027415749) (lf 14027415749)) (node (lf 7449960491) (lf 891797393312530440) (lf 7449960491) (lf 7449960491))) (node (node (lf 10256632915856606773254) (lf 1026915282369413164) (lf 7453250302382673575962) (lf 10256632915856606773254)) (node (lf 12953460881) (lf 1008892085552283676) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 1008922871877861460) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 909831583300042760) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615890572) (lf 123154362794042) (lf 8560226089090658467876) (lf 8117414157133615890572)) (node (lf 1581241) (lf 8412724198492798189612) (lf 1581241) (lf 1581241)) (node (lf 999920078253867210) (lf 1103478675661520916) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 828752500785184780) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 7305676346494193844244) (lf 13221601413)) (node (lf 15369412773) (lf 1008926172627337306) (lf 7453376426261984362564) (lf 15369412773)) (node (lf 15369543813) (lf 8043735279319965663286) (lf 15369543813) (lf 15369543813)) (node (lf 1099004218327990436) (lf 675616911396012040) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14027202705) (lf 774704900767711243) (lf 7674593214670058078230) (lf 14027202705)) (node (lf 95119232770189) (lf 7084369465202851627036) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8412670166292385923136) (lf 5436465227) (lf 5436465227)) (node (lf 1648378493627121710) (lf 1044923081459761160) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 12416458903) (lf 98965106786356) (lf 6125057710773940551712) (lf 12416458903)) (node (lf 169328347856916) (lf 819749694074175532) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 1117010363385987158) (lf 1761367) (lf 1761367)) (node (lf 16376365244) (lf 1044946171204288520) (lf 16376365244) (lf 16376365244))) (node (node (lf 12819095707) (lf 954868679756480523) (lf 7305793449980110340134) (lf 12819095707)) (node (lf 864795044384964764) (lf 8486322028001467220020) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690034775) (lf 1103512760656707606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 7010555458514021908492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 145140366778374) (lf 3318163) (lf 7674701299961603538964) (lf 145140366778374)) (node (lf 12282290339) (lf 123154631311456) (lf 12282290339) (lf 12282290339)) (node (lf 127007486173379) (lf 8412724203990356328502) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 693635708220506120) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14161207443) (lf 1008892087498440732) (lf 7305766419586253045782) (lf 14161207443)) (node (lf 4228243499) (lf 85769020981276) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8486511185782886891584) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 882796790993436680) (lf 974947) (lf 974947))) (node (node (lf 120407194837147) (lf 1035926877187244043) (lf 7305703374689027883040) (lf 120407194837147)) (node (lf 101717107957927) (lf 1035922479140782124) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 1117019159479009382) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 7305577262904345001996) (lf 3326211) (lf 3326211))) (node (node (lf 15100813471) (lf 116553870278667) (lf 8560289140584953397286) (lf 15100813471)) (node (lf 12819292319) (lf 8265006135112823734324) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1103490771363348516) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 8560181039900245147660) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7305604288900155785236) (lf 1138821)) (node (lf 6644097059) (lf 981901276328181844) (lf 7453367408067613327408) (lf 6644097059)) (node (lf 869298094524989600) (lf 8265123228703135580212) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1013431976714698912) (lf 134703329247300) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 8781695095570539806740) (lf 6346382602072256233604)) (node (lf 127555698213028) (lf 136348502524010) (lf 127555698213028) (lf 127555698213028)) (node (lf 12101532530700077023240) (lf 1008922871206674490) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1621353597059760200) (lf 882787994900283400) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136283283) (lf 864785695783780396) (lf 7231844337501482516506) (lf 117110136283283)) (node (lf 11879702701) (lf 8486457122796149047324) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1117018059967332424) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1044931877552914440) (lf 2007253) (lf 2007253))) (node (node (lf 86322065875085) (lf 100062672109579) (lf 828753601907441700) (lf 86322065875085)) (node (lf 12416639157) (lf 954857686116761644) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 1103464381473275916) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260687) (lf 828747003226963980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3260747) (lf 6272640663966070390804) (lf 872488965)) (node (lf 55528894275589) (lf 1008923973335646294) (lf 936857586492899398) (lf 55528894275589)) (node (lf 15235375299) (lf 1008906378532044854) (lf 15235375299) (lf 15235375299)) (node (lf 6778806341) (lf 1103496271203270726) (lf 6778806341) (lf 6778806341))) (node (node (lf 1302663) (lf 3539321) (lf 7674566193072293806102) (lf 1302663)) (node (lf 26941055131661) (lf 810733698726395932) (lf 26941055131661) (lf 26941055131661)) (node (lf 13624713357) (lf 1035953265466703930) (lf 13624713357) (lf 13624713357)) (node (lf 61030076604459) (lf 1044919782924828680) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279781031942) (lf 94565113888775) (lf 7231916395095520575514) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 1035913683316555804) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 9150611997831264501844) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 891820483057057800) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128799) (lf 126450682773515) (lf 828759099599880230) (lf 4228128799)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 1103496267847827476) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083)))) (node (node (node (lf 882795696851353733) (lf 3359063) (lf 7305703368091958116372) (lf 882795696851353733)) (node (lf 125905692565637) (lf 1035947770123173978) (lf 8781541999571487998020) (lf 125905692565637)) (node (lf 43435608825923) (lf 954863183674900534) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616103) (lf 747674506507681800) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 85770967138332) (lf 7305676347593705472022) (lf 1812111379)) (node (lf 103915460010125) (lf 8043600157037493141532) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 8043744292016778559552) (lf 5302214727) (lf 5302214727)) (node (lf 1958095) (lf 792723697592205320) (lf 1958095) (lf 1958095))) (node (node (lf 1515669) (lf 963869285364187188) (lf 7305649331493499338784) (lf 1515669)) (node (lf 9002857885867424759956) (lf 7896026213243641315372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 9150593986731289870426) (lf 65427317907527) (lf 65427317907527)) (node (lf 16510730462) (lf 1044957166320730120) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966841503) (lf 1026926274868150283) (lf 8560172046994641551398) (lf 14966841503)) (node (lf 35738356244511) (lf 954862082686664756) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690001951) (lf 1103478676466827296) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 882806691430170636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 352267) (lf 3490145) (lf 8191237155624174780436) (lf 352267)) (node (lf 15503646887) (lf 1035953267681312868) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 1026920777712959542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 101165002031112) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 1026906486276390940) (lf 7674728322658879438870) (lf 1220629)) (node (lf 7449600047) (lf 8043645193033766928412) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1026926275271098432) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 999890383049900040) (lf 811059) (lf 811059))) (node (node (lf 981871590655615114) (lf 1116991672695062580) (lf 891813892027105312) (lf 981871590655615114)) (node (lf 101717107859607) (lf 7822284272944942678060) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 134700509380616) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 8559955859918876213260) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 119852807815179) (lf 891813892698193962) (lf 15100813469)) (node (lf 175926223028272) (lf 9150449850652492824628) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967038159) (lf 134702523793446) (lf 14967038159) (lf 14967038159)) (node (lf 3506485) (lf 5682272796012252938260) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 6493929535256949604372) (lf 286725)) (node (lf 15100813457) (lf 125353654517832) (lf 7453340383171314171946) (lf 15100813457)) (node (lf 106115691421857) (lf 98963160629300) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556818512) (lf 134702523826218) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1663115) (lf 3359079) (lf 8191246162823429537812) (lf 1663115)) (node (lf 15637733541) (lf 125353654567012) (lf 15637733541) (lf 15637733541)) (node (lf 57729259987013) (lf 963875879145439290) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 936830091722391560) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46731190509573) (lf 85771235967004) (lf 7674737329858134196246) (lf 46731190509573)) (node (lf 11745452199) (lf 9150449837458353291292) (lf 11745452199) (lf 11745452199)) (node (lf 184724396580942) (lf 1008922871206674504) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 855777391849848840) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 100064618414134) (lf 7305793446681575456800) (lf 18143888236557)) (node (lf 135802505322663) (lf 864785693569187884) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711868629) (lf 134701985955848) (lf 16711868629) (lf 16711868629)) (node (lf 3293449) (lf 6124994649384040972300) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3211591) (lf 7305631310497920057364) (lf 1204359)) (node (lf 11476983971) (lf 1026937269984591883) (lf 7674755358550294872112) (lf 11476983971)) (node (lf 5570617411) (lf 8412724202890844700724) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 134705745166440) (lf 7181459523) (lf 7181459523))) (node (node (lf 647199) (lf 3424627) (lf 7305604289999667413014) (lf 647199)) (node (lf 58827026554915) (lf 774704901707366428) (lf 58827026554915) (lf 58827026554915)) (node (lf 12175328513094792527882) (lf 1008923970718318650) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908967) (lf 1044917583901540360) (lf 1908967) (lf 1908967))) (node (node (lf 14295670933) (lf 963864887586111532) (lf 828753601236353050) (lf 14295670933)) (node (lf 1450157) (lf 8265123215508996046876) (lf 1450157) (lf 1450157)) (node (lf 102157552558725185994768402) (lf 9150548947436481200212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 111063023042568) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 105557411708939) (lf 7305703376888051138596) (lf 121506840682637)) (node (lf 16711622839) (lf 963864885371519020) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 134702523580428) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 828750301761896460) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 7453232284685629177876) (lf 2483134469)) (node (lf 15369281699) (lf 1035945571099918422) (lf 1044946176573243466) (lf 15369281699)) (node (lf 11953868501719538221060) (lf 8412580088802280210486) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778560549) (lf 1103503968053215306) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695919) (lf 100064618266635) (lf 7231862349700968775702) (lf 1695919)) (node (lf 3288703013) (lf 8043591149838238384156) (lf 3288703013) (lf 3288703013)) (node (lf 14832672909) (lf 954868679756546112) (lf 14832672909) (lf 14832672909)) (node (lf 827437) (lf 101165807435784) (lf 827437) (lf 827437))) (node (node (lf 14429905047) (lf 1116987273641295883) (lf 999900282681540634) (lf 14429905047)) (node (lf 12148170915) (lf 810742495758942252) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 8486484176279750525014) (lf 186922681532436) (lf 186922681532436)) (node (lf 25233924214) (lf 1071964470836232200) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375596055) (lf 136348502523962) (lf 882806693175001126) (lf 6375596055)) (node (lf 1414162721943142426) (lf 7084369478396991160372) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 134702523662358) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 8191102043237306908684) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3359067) (lf 882806691967041556) (lf 581639)) (node (lf 56628540137507) (lf 1117012562409111563) (lf 8560226107782356140102) (lf 56628540137507)) (node (lf 56630687899719) (lf 8486466144289054965814) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 891789696731021320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5570256915) (lf 954848888546885639) (lf 7674638250666331865110) (lf 5570256915)) (node (lf 846773498580074636) (lf 864776894657544220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 9150548936441364922432) (lf 7449862223) (lf 7449862223)) (node (lf 16040730801) (lf 909817289648668680) (lf 16040730801) (lf 16040730801))) (node (node (lf 32437539397651) (lf 1008905281637974068) (lf 7231871362397781671968) (lf 32437539397651)) (node (lf 30239992635415) (lf 819749697295401004) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 8486529217773582450784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 1297071879269629980) (lf 105562445267008) (lf 8560181054193896308774) (lf 1297071879269629980)) (node (lf 11732412989545260630046) (lf 1035926877187293236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 1103503965234642976) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 7305766414088694906892) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3244351) (lf 7453160227091591118868) (lf 286731)) (node (lf 1335331) (lf 9329000520) (lf 8781541985277836836906) (lf 1335331)) (node (lf 106115557171377) (lf 8412670159695316156468) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321437) (lf 134702523875376) (lf 15101321437) (lf 15101321437))) (node (node (lf 1206988890263601156) (lf 3309929) (lf 8191264177221939052564) (lf 1206988890263601156)) (node (lf 12416589989) (lf 1117018061242564708) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 105560230330426) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 693636807732150280) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981046450943836164) (lf 810742499986800684) (lf 7674755344256643710998) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 1026906483658915868) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 1026938369496236104) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 936842186350477320) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635340) (lf 1026920777309929479) (lf 8781532972581023940640) (lf 1279039888305635340)) (node (lf 9076653869361651925158) (lf 1026915279751938092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040023) (lf 134703462531080) (lf 2040023) (lf 2040023)) (node (lf 3244301) (lf 7305586270103599759372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342663) (lf 8560009907512451268628) (lf 1335435)) (node (lf 15235113123) (lf 1035944471856726100) (lf 1044939579503476798) (lf 15235113123)) (node (lf 13624713411) (lf 8486529193584326639668) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1103509464806129726) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 3252619) (lf 6051252714582900473878) (lf 1187975)) (node (lf 783720904639398026) (lf 7895981168451274506268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698537163) (lf 1035947767908483130) (lf 14698537163) (lf 14698537163)) (node (lf 16712016101) (lf 765696601867108360) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230220957683957892) (lf 1026915279751708679) (lf 6494019610548032061466) (lf 7822230220957683957892)) (node (lf 12953460881) (lf 9150566931048665137180) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 130854232637448) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615939732) (lf 116553870163979) (lf 936849888569327652) (lf 8117414157133615939732)) (node (lf 1515701) (lf 8486484153190006341676) (lf 1515701) (lf 1515701)) (node (lf 122610245066955) (lf 1103503963892465676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7674566187574735667212) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 6494019607249497178132) (lf 4630814725)) (node (lf 11611185285) (lf 1117010363385823243) (lf 1071984267011932264) (lf 11611185285)) (node (lf 125908377182403) (lf 1026920777310076982) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 1103509466953613406) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940557) (lf 126452897726475) (lf 828753600967917590) (lf 14026940557)) (node (lf 103915728511147) (lf 810733701947621404) (lf 103915728511147) (lf 103915728511147)) (node (lf 120959836651660) (lf 7896161332227578953792) (lf 120959836651660) (lf 120959836651660)) (node (lf 1648378493627318350) (lf 909815090625380360) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7896026205551422750854) (lf 98959939239947) (lf 7674737332057157451802) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 8486313016404165951532) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295802005) (lf 8486529212276024311894) (lf 14295802005) (lf 14295802005)) (node (lf 2007261) (lf 1044943972181000200) (lf 2007261) (lf 2007261))) (node (node (lf 12819112095) (lf 105557948629003) (lf 999900283486847014) (lf 12819112095)) (node (lf 12685058221) (lf 8043600170231632674868) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1103496267982045206) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 7305676342096147333132) (lf 3277089) (lf 3277089)))) (node (node (node (lf 145136138895364) (lf 3490139) (lf 1044936278552674324) (lf 145136138895364)) (node (lf 10847144912192639614982) (lf 1035951066443415563) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 8486484158687564480566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 1044912086343319560) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 963856087935844363) (lf 936849887629803542) (lf 14161191059)) (node (lf 4228259887) (lf 1008892084880883740) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 981890278997311552) (lf 14966989007) (lf 14966989007)) (node (lf 130857454665904) (lf 792724797103849480) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 85231410240267290920763402) (lf 1026919677798285323) (lf 7305676353091263610912) (lf 85231410240267290920763402)) (node (lf 11437512784544503578646) (lf 981879282807029804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134471) (lf 1035953265735155812) (lf 14430134471) (lf 14430134471)) (node (lf 3260675) (lf 828743704692031500) (lf 3260675) (lf 3260675))) (node (node (lf 10805829789) (lf 1116998270033264704) (lf 8781559997477323096102) (lf 10805829789)) (node (lf 12953575599) (lf 7822284277342989189172) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 1103478676735262756) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 8560172032700990390284) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 8781325800401094754324) (lf 548899)) (node (lf 6644080675) (lf 963886874261880843) (lf 891813893100847152) (lf 6644080675)) (node (lf 869299194305118368) (lf 8265105214304626065460) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101305041) (lf 1103496269726875696) (lf 15101305041) (lf 15101305041))) (node (node (lf 10537246853) (lf 3211631) (lf 8560226080294565445652) (lf 10537246853)) (node (lf 101166882275492) (lf 1117019160485757030) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874249) (lf 125351037042746) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 765694402843820040) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12147925139) (lf 94561892663303) (lf 6125039693076896153626) (lf 12147925139)) (node (lf 167129056133164) (lf 8043735265026314502172) (lf 167129056133164) (lf 167129056133164)) (node (lf 15101206673) (lf 1026943867054456904) (lf 15101206673) (lf 15101206673)) (node (lf 1108019663920054450) (lf 891809487940616200) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88521223397517) (lf 1035927979182309430) (lf 8560181050895361425440) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040033) (lf 134705744510984) (lf 2040033) (lf 2040033)) (node (lf 3162383) (lf 8559964867118130970636) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3162443) (lf 7305649324896429572116) (lf 1597603)) (node (lf 55528894275619) (lf 981902375571374166) (lf 1044942878038360132) (lf 55528894275619)) (node (lf 14161600707) (lf 1116991671688314932) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1103509465208782916) (lf 1876069) (lf 1876069))) (node (node (lf 1302667) (lf 3449251) (lf 7010483406417541988374) (lf 1302667)) (node (lf 95668988559498) (lf 774704904928591900) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832771275) (lf 1035951066443415610) (lf 14832771275) (lf 14832771275)) (node (lf 7181459531) (lf 909811792090447880) (lf 7181459531) (lf 7181459531))) (node (node (lf 10256777031044682629126) (lf 1035922481355735084) (lf 7674611231267590848538) (lf 10256777031044682629126)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 9150593983432754987092) (lf 14698569923) (lf 14698569923)) (node (lf 2023639) (lf 936853181466918920) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 123154631229498) (lf 828755801064947750) (lf 1302559)) (node (lf 16711688377) (lf 1008900881645305900) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 134702523645972) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 8560054943508725055508) (lf 11074183301)) (node (lf 15369281669) (lf 1026940570868416602) (lf 7674737355146901635140) (lf 15369281669)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867796758692) (lf 693631310173929480) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 936845490254913676) (lf 774704907143184412) (lf 8191102048734865047574) (lf 936845490254913676)) (node (lf 103915460059277) (lf 819740898920677404) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 8486457142587358347328) (lf 5436465223) (lf 5436465223)) (node (lf 1648378493358686254) (lf 1071944679626637320) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1319063) (lf 98960878764043) (lf 6493992592248802672672) (lf 1319063)) (node (lf 1387137825643986964) (lf 7084369473998944649260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470535) (lf 8412724223781565628506) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577847487) (lf 1071967769371164680) (lf 16577847487) (lf 16577847487))) (node (node (lf 14966579355) (lf 954868683447631936) (lf 7453367402570055188518) (lf 14966579355)) (node (lf 1564735) (lf 819754095341912116) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 1103489671180615706) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 7231916387398939181068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3342687) (lf 7305793440084505690132) (lf 1138699)) (node (lf 15503515811) (lf 1117015861950873696) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 1008906379203444790) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 720657306387382280) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 1026906483658555399) (lf 8191210135125922136086) (lf 12013756563)) (node (lf 7449468971) (lf 864776895194464284) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1008911876761583680) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 891803990382395400) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 98963160465415) (lf 7674638256163890004000) (lf 120407060603027)) (node (lf 105015777091751) (lf 94565114003500) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 134699569741832) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454623) (lf 116557561364552) (lf 828759099868315690) (lf 123708011454623)) (node (lf 864796144030826654) (lf 8412580087702768582708) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099679) (lf 1103496268921569316) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375413) (lf 8191291194421656813580) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8191048004439824875540) (lf 1204357)) (node (lf 11208532131) (lf 1008922871206674439) (lf 7674728336952530599984) (lf 11208532131)) (node (lf 1597507) (lf 8412697181293080428596) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 134703463465030) (lf 1859683) (lf 1859683))) (node (node (lf 253963) (lf 3342703) (lf 6125012669280108625942) (lf 253963)) (node (lf 127555698294950) (lf 136347495776267) (lf 127555698294950) (lf 127555698294950)) (node (lf 1663051) (lf 1026937269984591930) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 891795194289242120) (lf 15638257893) (lf 15638257893))) (node (node (lf 12147990677) (lf 94567060275244) (lf 7305631313796454940698) (lf 12147990677)) (node (lf 1450159) (lf 954848890023739420) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 126450951569480) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 1071953475719790600) (lf 2007221) (lf 2007221))) (node (node (lf 103914386186389) (lf 100064887128118) (lf 7305658340891777351716) (lf 103914386186389)) (node (lf 12953526455) (lf 9150539918246993887276) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 1103469879031496716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 6494001592850987663380) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 1008923970718318603) (lf 999907981276201030) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1026920777309962294) (lf 1613893) (lf 1613893)) (node (lf 6778806309) (lf 1103503967784779846) (lf 6778806309) (lf 6778806309))) (node (node (lf 1433735) (lf 3187075) (lf 8191075027137100775446) (lf 1433735)) (node (lf 3288703019) (lf 7084360458003596869660) (lf 3288703019) (lf 3288703019)) (node (lf 14832722061) (lf 125351439925306) (lf 14832722061) (lf 14832722061)) (node (lf 58830516477995) (lf 738678302235164680) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12282159251) (lf 94567060553772) (lf 7305703371390492999706) (lf 12282159251)) (node (lf 3557187603) (lf 1116978477548781596) (lf 3557187603) (lf 3557187603)) (node (lf 186922681647172) (lf 1035944469642133588) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577650871) (lf 909834881834975240) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612447) (lf 126453166161978) (lf 7231916401692590342182) (lf 6375612447)) (node (lf 32439015923739) (lf 1035922479409578028) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1103509461987557396) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 7231871351402665394188) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3408215) (lf 7453277320681902964756) (lf 1105927)) (node (lf 125906229436549) (lf 1035947767908483083) (lf 8560199085085080240196) (lf 125906229436549)) (node (lf 47833655337027) (lf 9150539923744552026166) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273252903) (lf 765688905285599240) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570207763) (lf 85765799510027) (lf 7674611229068567592982) (lf 5570207763)) (node (lf 846773498580123812) (lf 8264961085922410414108) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 8265105220901695832128) (lf 6375989323) (lf 6375989323)) (node (lf 1958063) (lf 101166075904008) (lf 1958063) (lf 1958063))) (node (node (lf 1515681) (lf 963869282075574283) (lf 7674584212968361459744) (lf 1515681)) (node (lf 9002839869819446395028) (lf 8043600165833586163756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 1026940568922259546) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730430) (lf 1071984262045827080) (lf 16510730430) (lf 16510730430))) (node (node (lf 1318945) (lf 1026926277485690944) (lf 8781532975879558823974) (lf 1318945)) (node (lf 35738356211759) (lf 963869282075623476) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909938767) (lf 134702523744288) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 891813890684928012) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3514795) (lf 8560172037099036901396) (lf 614411)) (node (lf 127005875298467) (lf 1035953265466703883) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 9150611981338590085174) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 855765297221763080) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 29139004465171) (lf 1035913685262712860) (lf 8191237156723686408214) (lf 29139004465171)) (node (lf 11879702699) (lf 8265006121918684200988) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 9150611986836148224064) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 1044926379994693640) (lf 679987) (lf 679987))) (node (node (lf 981870491076804746) (lf 1116991671687872523) (lf 936849888300892192) (lf 981870491076804746)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 134700912082952) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893777) (lf 119856096297032) (lf 909828291207708714) (lf 106113677893777)) (node (lf 175926223028256) (lf 981883680853655604) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967038111) (lf 1103489671985922086) (lf 14967038111) (lf 14967038111)) (node (lf 3522869) (lf 5903633724897170210836) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 828744804740546580) (lf 548869)) (node (lf 15101075617) (lf 126452897726536) (lf 7305793452179133595690) (lf 15101075617)) (node (lf 106115691389105) (lf 1116991671688036404) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818464) (lf 1103490771766001706) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1155085) (lf 3424615) (lf 8560181044298291658772) (lf 1155085)) (node (lf 12416589991) (lf 1117018059967332359) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 981890277923356730) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 999880487445102600) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801187861) (lf 1116978478555529244) (lf 8191246163922941165590) (lf 46732801187861)) (node (lf 12819226795) (lf 954848888547246108) (lf 12819226795) (lf 12819226795)) (node (lf 1513262256791076936) (lf 1026937269984591944) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007219) (lf 882798990016725000) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 954863182198259719) (lf 7453367399271520305184) (lf 15944730714125)) (node (lf 135802505322647) (lf 954857684640268332) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761493) (lf 16443179016) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 6493929530858903093260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3227975) (lf 7453205263087864905748) (lf 1335431)) (node (lf 12013854883) (lf 1026937272601968724) (lf 8560226095687728234544) (lf 12013854883)) (node (lf 6644359235) (lf 8486511179185817124916) (lf 6644359235) (lf 6644359235)) (node (lf 7181459491) (lf 134706147819630) (lf 7181459491) (lf 7181459491))) (node (node (lf 647215) (lf 3473779) (lf 7453178242589612261398) (lf 647215)) (node (lf 58827831894059) (lf 7084324429206577840156) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328519692063694858) (lf 1026938369496236090) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16712016103) (lf 1071939182068416520) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108525670533) (lf 981879286095626284) (lf 7231871359099246788634) (lf 117108525670533)) (node (lf 106114751766673) (lf 8412697168098940895260) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 8265123246295321624660) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 114361557975048) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386137229) (lf 105562444922938) (lf 7674638258362913259556) (lf 103914386137229)) (node (lf 16711622839) (lf 9150548925446248644652) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 1103489670241091596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 7231844329804901122060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 7674593213570546450452) (lf 4630618117)) (node (lf 125905692565667) (lf 1035945568885194763) (lf 1071967774337515594) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 8486367065097252634678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134550210374361710628) (lf 1103509465611436106) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7600842271574581133446) (lf 9060286475) (lf 7305649325995941199894) (lf 7600842271574581133446)) (node (lf 3288702989) (lf 8264952078723155656732) (lf 3288702989) (lf 3288702989)) (node (lf 120960239354052) (lf 981890277923422272) (lf 120960239354052) (lf 120960239354052)) (node (lf 1957999) (lf 855771894291628040) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 1116987274916986924) (lf 1044936278955327514) (lf 118208171532435)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 9150566962934502342742) (lf 14295916741) (lf 14295916741)) (node (lf 25233924200) (lf 909835981346619400) (lf 25233924200) (lf 25233924200))) (node (node (lf 6375858207) (lf 136347495383051) (lf 891813892429758502) (lf 6375858207)) (node (lf 12953559221) (lf 819754093060210740) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 1103489670912180246) (lf 1843421) (lf 1843421)) (node (lf 3178785) (lf 8560036924712169029644) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3391835) (lf 891813891221798932) (lf 1237127)) (node (lf 56628540203047) (lf 1117012563684425818) (lf 8560289158177139441734) (lf 56628540203047)) (node (lf 56630687948871) (lf 963870382929657910) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643271) (lf 909804095508938760) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10134659219) (lf 954848891969896476) (lf 882806692101259286) (lf 10134659219)) (node (lf 1433647) (lf 85766739279900) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 8265123235300205346880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638077617) (lf 936838887815544840) (lf 15638077617) (lf 15638077617))) (node (node (lf 50031738724379) (lf 1008905279020367883) (lf 7305658338692754096160) (lf 50031738724379)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 1026943867457142880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455674396) (lf 1116998268757737479) (lf 8781541983078813581350) (lf 1297089471455674396)) (node (lf 106115691372719) (lf 98963160514612) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321435) (lf 1103509462792863776) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 7674701295563557027852) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3277119) (lf 7674521155976508391444) (lf 548875)) (node (lf 2617548835) (lf 136348502523976) (lf 8560199070791429079082) (lf 2617548835)) (node (lf 106115557171361) (lf 954862084163272756) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321425) (lf 1103489672657010736) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293082253) (lf 3391851) (lf 8560199058696801173524) (lf 95118293082253)) (node (lf 15637815461) (lf 126452897759334) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874309) (lf 1116998268757737530) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 720658405899026440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182981059645553156114) (lf 810742500255236140) (lf 8560226081394077073430) (lf 10182981059645553156114)) (node (lf 16040583343) (lf 1035913683047874588) (lf 16040583343) (lf 16040583343)) (node (lf 1843409) (lf 117654858416200) (lf 1843409) (lf 1843409)) (node (lf 1859795) (lf 101166881308680) (lf 1859795) (lf 1859795))) (node (node (lf 1279038238836817932) (lf 1026920777309929483) (lf 7453376406470775062560) (lf 1279038238836817932)) (node (lf 9076653869361651925142) (lf 1035922479140896812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 134703730999304) (lf 16711950549) (lf 16711950549)) (node (lf 3260685) (lf 7453160222693544607756) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3424585) (lf 8781370836397368541204) (lf 1597579)) (node (lf 8338730055520019054755) (lf 116557561544788) (lf 891820490707484740) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1026919678201331764) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1103490773510832196) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 3375481) (lf 6125039690877872898070) (lf 1302673)) (node (lf 783720904639398026) (lf 8043555121041219354652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698504387) (lf 119853881704506) (lf 14698504387) (lf 14698504387)) (node (lf 2040041) (lf 101165404733448) (lf 2040041) (lf 2040041))) (node (node (lf 1237015) (lf 1026915282100977708) (lf 828755800259641370) (lf 1237015)) (node (lf 1581233) (lf 8412724189696705167388) (lf 1581233) (lf 1581233)) (node (lf 14698602707) (lf 8412724220483030745172) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 882809985133166600) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414157133615939724) (lf 117653516009483) (lf 7674701308757696561188) (lf 8117414157133615939724)) (node (lf 16711622837) (lf 981879283881033772) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 1103509461450686476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8560009903114404757516) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 828755799856988180) (lf 10000375941)) (node (lf 15369347237) (lf 1008926172358901850) (lf 7305793463174249873470) (lf 15369347237)) (node (lf 15369674949) (lf 100062672257078) (lf 15369674949) (lf 15369674949)) (node (lf 1099005867797004484) (lf 1103512765488545886) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 11879587985) (lf 136348502523915) (lf 7231871356900223533078) (lf 11879587985)) (node (lf 97318390292621) (lf 9150395794262824747036) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960239304844) (lf 8043735284817523802176) (lf 120960239304844) (lf 120960239304844)) (node (lf 1648378493627318318) (lf 936836688792256520) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10805764245) (lf 864790093561856052) (lf 8191246166121964421146) (lf 10805764245)) (node (lf 1482805) (lf 810742498040643628) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1026938369899003990) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 1071965570347876360) (lf 2007229) (lf 2007229))) (node (node (lf 14966595743) (lf 954868679756480519) (lf 1044936279760633894) (lf 14966595743)) (node (lf 12685058205) (lf 8264961099116549947444) (lf 12685058205) (lf 12685058205)) (node (lf 1810589) (lf 1103503964563554326) (lf 1810589) (lf 1810589)) (node (lf 3293473) (lf 7453250294686092181516) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1188989884648439812) (lf 3539291) (lf 1071957876316946452) (lf 1188989884648439812)) (node (lf 10847144912193109417990) (lf 1035951068926492768) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 981884781439172662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 1071933684510195720) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 981870486713761803) (lf 1044936278686892054) (lf 10403111059)) (node (lf 7449485359) (lf 1026906483658801180) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9150566950839874437184) (lf 16040730831) (lf 16040730831)) (node (lf 15973613744) (lf 101166210138120) (lf 15973613744) (lf 15973613744))) (node (node (lf 85232590831888008332066826) (lf 1026919680415924276) (lf 8560054950105794822176) (lf 85232590831888008332066826)) (node (lf 11437512780695877238806) (lf 1008900880973905964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038151) (lf 9150621013826612281444) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 7010429357724455305228) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954589) (lf 116553870278663) (lf 8191291208715307974694) (lf 123705863954589)) (node (lf 12953575583) (lf 7896071253637961613364) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 134702523777060) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 7453376395475658784780) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 6493947549655459119124) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 981901276059746388) (lf 1044936280431722544) (lf 2886000675)) (node (lf 869299194305052832) (lf 8412679166894570913844) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101304993) (lf 1103503966308384816) (lf 15101304993) (lf 15101304993))) (node (node (lf 11610988677) (lf 3244399) (lf 8781587009179482718228) (lf 11610988677)) (node (lf 1044936280432230564) (lf 1117019159478976523) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12101532530700077023300) (lf 7114129466) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500755017) (lf 792716001010696200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295408787) (lf 94567060160556) (lf 6272613645666841002010) (lf 14295408787)) (node (lf 1369129474381430828) (lf 8265096193911231774748) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 123152416637000) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 909823886718533640) (lf 2040053) (lf 2040053))) (node (node (lf 103914654638235) (lf 100062672109575) (lf 7674755349754201849888) (lf 103914654638235)) (node (lf 106115288719541) (lf 8412670155297269645356) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354475983060) (lf 134706147213320) (lf 136354475983060) (lf 136354475983060)) (node (lf 3211535) (lf 8781325796003048243212) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7674584206371291693076) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 981902372551442443) (lf 1071964475802632260) (lf 29140078338053)) (node (lf 15235342531) (lf 864791188308705334) (lf 15235342531) (lf 15235342531)) (node (lf 7047258211) (lf 1103512763743715396) (lf 7047258211) (lf 7047258211))) (node (node (lf 1433739) (lf 3473785) (lf 7231844335302459260950) (lf 1433739)) (node (lf 1417261) (lf 9150359765465805717532) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 123152416636986) (lf 14027415693) (lf 14027415693)) (node (lf 7181459499) (lf 936833390257324040) (lf 7181459499) (lf 7181459499))) (node (node (lf 10256777044238822162438) (lf 1035922479140667403) (lf 8191120065332397817882) (lf 10256777044238822162438)) (node (lf 3691421747) (lf 1026906484061798428) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8486529211176512684116) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 1044939574134423560) (lf 2023607) (lf 2023607))) (node (node (lf 2214846491) (lf 125351036928011) (lf 7305676356389798494246) (lf 2214846491)) (node (lf 16711688377) (lf 8486529189186280128556) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253801626) (lf 1103489670777962516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 7674584201973245181964) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 828759098391920660) (lf 13221666949)) (node (lf 99517413499013) (lf 1026940568519524363) (lf 8191246189211708604484) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 8412670160794827784246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 720652908340805640) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 810733698323546123) (lf 828755799991205910) (lf 1204243)) (node (lf 97318390243469) (lf 7822239228152575868956) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 954868681233039424) (lf 6376005711) (lf 6376005711)) (node (lf 1958119) (lf 747687700647411720) (lf 1958119) (lf 1958119))) (node (node (lf 1515671) (lf 954862086109429812) (lf 7010501426313609642016) (lf 1515671)) (node (lf 169328347742228) (lf 819749695013699628) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641470487) (lf 8486511200076538052698) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577716415) (lf 999913472794427400) (lf 16577716415) (lf 16577716415))) (node (node (lf 12819095703) (lf 963875882702389312) (lf 7674728331454972461094) (lf 12819095703)) (node (lf 35738356244535) (lf 864790088797077556) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034719) (lf 1103490770692259866) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227941) (lf 7305703363693911605260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106507) (lf 3408225) (lf 7453367392674450538516) (lf 106507)) (node (lf 12282355879) (lf 1117015860944044043) (lf 12282355879) (lf 12282355879)) (node (lf 127008023109831) (lf 9150593966940080570422) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 747678904554258440) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 1026906486007955484) (lf 7305793441184017317910) (lf 14161240211)) (node (lf 4228243495) (lf 7822284264148849655836) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 9150593972437638709312) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 909818389160312840) (lf 974899) (lf 974899))) (node (node (lf 711654513434574986) (lf 98965107064884) (lf 8560081971703559094304) (lf 711654513434574986)) (node (lf 105015777091735) (lf 1116987273641410604) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430036119) (lf 134700106678280) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 7674512144379207122956) (lf 3514795) (lf 3514795))) (node (node (lf 10805813393) (lf 117656804573256) (lf 7010555475006696325162) (lf 10805813393)) (node (lf 1581121) (lf 8486367063997741006900) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 1103503965503078436) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 8560226075896518934540) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 6272613642368306118676) (lf 1335429)) (node (lf 11476967587) (lf 1008922873824018516) (lf 8560172052492199690288) (lf 11476967587)) (node (lf 4765294659) (lf 8486484157588052852788) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 134703731900490) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 3482023) (lf 6272586621870053474326) (lf 385035)) (node (lf 127555698294948) (lf 136348770959466) (lf 127555698294948) (lf 127555698294948)) (node (lf 50033081278531) (lf 1035944469373550650) (lf 50033081278531) (lf 50033081278531)) (node (lf 136904835916005) (lf 909809593067159560) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14295474325) (lf 94567328710700) (lf 8781370839695903424538) (lf 14295474325)) (node (lf 12953460911) (lf 8043744272225569259548) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 136347495776328) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 104465953177608) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 1116992772206690358) (lf 7010528450110397169700) (lf 103914386186381)) (node (lf 12953526455) (lf 8043744281021662281772) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 1103472078054785036) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 6051252709085342334988) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 828753600833699860) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 1026938369496236039) (lf 1044943977549987910) (lf 10773348927598900822020)) (node (lf 46734143692867) (lf 100062672142390) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047258181) (lf 1103509465343000646) (lf 7047258181) (lf 7047258181))) (node (node (lf 1695879) (lf 3219847) (lf 8560009908611962896406) (lf 1695879)) (node (lf 24741897609229) (lf 810733699665920028) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832771269) (lf 1117018059967332410) (lf 14832771269) (lf 14832771269)) (node (lf 13355938164155175485482) (lf 747685501624123400) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14429642899) (lf 94565113888779) (lf 891813891624452122) (lf 14429642899)) (node (lf 3959873587) (lf 6715425585324827770924) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647124) (lf 1117009263874359380) (lf 186922681647124) (lf 186922681647124)) (node (lf 2039929) (lf 936856480001851400) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 7114014727) (lf 7305703377987562766374) (lf 2080595991)) (node (lf 1414164371814629418) (lf 9150620983040286703660) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 1103512760522489876) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 7305658327697637818380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3424599) (lf 7674638249566820237332) (lf 73735)) (node (lf 8412526040113556504708) (lf 1035947770391609434) (lf 8560226106682844512324) (lf 8412526040113556504708)) (node (lf 56629748359235) (lf 8043744286519220420662) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 792710503452475400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812127763) (lf 85771235573788) (lf 828759098526138390) (lf 1812127763)) (node (lf 792728653582860428) (lf 8412535038512355262492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8412679173491640680512) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 855774093314916360) (lf 16040911055) (lf 16040911055))) (node (node (lf 101165808402580) (lf 981883683873701940) (lf 8560027928508030550048) (lf 101165808402580)) (node (lf 9002857884217955877012) (lf 8264961094718503436332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427317907479) (lf 9150612001129799385178) (lf 65427317907479) (lf 65427317907479)) (node (lf 16510599358) (lf 5534689831825006821388) (lf 16510599358) (lf 16510599358))) (node (node (lf 53328528793629) (lf 1035933476472012864) (lf 7453376409769309945894) (lf 53328528793629)) (node (lf 35738356211743) (lf 981883680853540916) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 1103489671583268896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 936849886958714892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155211) (lf 3539297) (lf 8781532965983954173972) (lf 1155211)) (node (lf 8486322024707295297670) (lf 1035953267949748324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442438) (lf 1035927976967716918) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941351) (lf 882786895388639240) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46731190509587) (lf 1035913683047514123) (lf 8560172038198548529174) (lf 46731190509587)) (node (lf 11879702695) (lf 8412580074508629049372) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 1035933474525855808) (lf 53331750412361) (lf 53331750412361)) (node (lf 1666396739890462770) (lf 1071947978161569800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 981871590588432522) (lf 1116991672963498036) (lf 999900283084193824) (lf 981871590588432522)) (node (lf 105015642841255) (lf 8043645201829859950636) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 134701180551176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 5682272791614206427148) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938193) (lf 123154362794056) (lf 936849888971980842) (lf 123705863938193)) (node (lf 1441187619047604256) (lf 1008905279020531764) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 1103490771497566246) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359031) (lf 6051207677487115059220) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d22982c8230ef91e5605493050f294fd618e80c6a7e7000c9f8c05f00d94f3621193cca6974d2c054532785e24c9a9f7c0d327d920de45f8836a7db020c17e80c680e3017c0548795117a1df4038800527894f4619580c6a69b017c9e8482781524d3409a479981521e543cc88bd115a1df441393d1a7a211a2258c08509614fae03482ff018d4fa62488500a7cb070403c93e4a7cf0d9c99a53e581be0d9c9c053e38cbe1e729f0c03b01194f7e32f86d48f3b02a43ce93dd90e6226c36a53db8d864d7a9ecc4db26d14f56269805f08464f529ebc05f27ab122c23553d389c219749b453d1800e01ba3cfc79f01514f3e02f8134a79b1aec25452958c064a529e5d38310894da6246805f26d14f263ca80a8a78f0adc18a53c5a65209aa451c8c111461bfa3c8c7910fc54efe02f93bea7874e0c3f84073a68201ca9e0c05f00e54efe01f806ca77b0bac99a53bb80be4d0a9cac05f27294ee61fc8318a6b7180c283533580be4d6c43987e304d200440029334a6b7017c3c287b126b54d2e9a5826e901f226440753b78f5a1ee299cc01701524ce43b3533b81064cea165c21f059520b6408882c8fb71f6c05447978f2e02a294ac0a90a0e4a543ca53a981064ea29dad3ab08010b2e04182cb05654ece9c281e4a7634e0c3c653af8a3a174c2d04805918220129d6c05f0372079409987ad0f951e464398790a75722cc40b53a9844a0c1415a476f90e61dba9d3c1550b014c8e054932300dd1dde3bb8856a74b4b0c30348679182219a978c7ad0fd5200e9788802916722d445953a38f3a02a2428c8c110a14e8619c8352a73f0c24375539d87460e323bdc3fb0ef6200a9cdd30b06a14e6628786eea72f0ce41a853958926010403853938ffa207445d9278a7230cbc209538f8ffa207445d87448f471e8c45f877ea71b0ce49c5c3c11006230c4578742a71313bc063537f86724dfa3f4c2ab01524ce43f45387917a1f9a3efc8ad0fbd4e163e59383915a1e029bbc06326ed4e0603080a9269a04ea9bfc35125d20f029bec8c310051dae3ef876b112e1b429bdc2bd05554d5698587428f174d543c553798fd24d569aa8314a6ef00f4036537586724c369868742a6c722fc3c547dd80f6018c10b936305561f749b9c8bf0fd14d2e9a587dea6e3080420d536f80c64d8a9b6c1b7030a4d1e054808b0fb71e5445e87888ee30b0c18a47658fb61f8c3b287710efa20ac9a3536b8f3202a29b4c0a90f2a1e643b2876b0efa209c9a3d34700e14d9e4568826a6cb1fcc18a5363842e09aa9b0c4230aba11c29afc0a90f2a1d949aec7ed06294d6e036800302654d66044831326af1e2c9aac8bf0fdd4d4e042935189d2031a9a7d34d01514d269a480a88f5b22b43d6534d8f5a4d2e4568798a6931e6c95881328fe71dc43f95347800e11aa3d4c8bd0f514d16030803f268701b49a0c0a926474c8c3be47bb91321eea998d3310fb54cfe0df8132a67b22f43ed47b7917e1eda99dc21f0569208e45e8822a67322fc3cb483b8f76226441d53378f8e079a0bdc08102f51ebe3d788990fc14cd6099806d26671ea4998c8bd0ef94cbe45f87a2a65b0cbc20d42b181060ac2953c085254d4cae3b887e2911f230444753298fc602a43b8879c85630c1c158417f810205fa993c21704d105fe077817ea64b0c4c05487ed264722f43ca5321810205fa400c6d70eb91de63bc8800a5d34ba4401531f844e08a438a52cd8796173c966531d8a7e4c6e42b87450eef1ddc45c5319865e1bc298bc14507214c5604884cea6271c8434b8740a623059c0c5530f90ae0ce43bb87fb06a54b6696c8802a61b0d4c985c8b10fef23043fb530991621d1297fc71d25fd1dd64598775102e0fea983c31107f54c163b288430a054c0e28c853ea6031c9c2328562a5ff0d0c1ad52fd81f60d4a97dc7170d5e1d2a97cc6fd06a5204e0f186068ef71dec40952f790a614fa97ac60710f61ddc40c83fca5e7146c2d052f18ef6204c1fe52ef87fa0db440987ff91861ffa976c60510a2230443b52eb83c60ff23fcc7f907fa1dd440b52e991861fd2973c33706a54b962e08752914b229437f52e38a261bba970c7c110a722d4429486590ca230c3de52df8e5a1d7296ec84f25b7230c43252d9918622ba96bc563109e216e461885aa5ab4b3c38a52d38f824b4645a87f8863f0ccc18f80c6a59f00c40198632a59b07f404881aea5131c0c94452cb87961d4a156c30705594b2618282aea58f172c22784c6a58b1814961c8b3116a21e2327c7190c9d4b0628c853ca57f087c16882aca57b0214278843309614aee18a87db117a1fb295cc4f703b215fc2ff52b787921d4a95ac06b08f61ce423c52b390524ac644c87aea55f11ec333c6670ce21c52956c0b9017e00da955c22104461c52954c06b09e211e2953c4f309614a9637486f106064a8e27d80c6a543171c265529f89da4a760e785fea537134c28252998b8e133a94bc0ad0176082a94ac8bd10854a4e38e82530ca94a46275928f80d610ac23d528d8b9e0f443a9528b8e0a4a261e592878b9e1d4a942c30905614a0e11282ac9103230444052818b8e1d4a93fc68124e149f63918744a4f703dc0bc52798e4a1d1293bc52b0a5a00da93ac7450dee0d42939c33f07ae0efa938c225060a09fa937c5d30a3a167a936c465092d) (ReplayFast.packedGroup 6 0x25cc08385cb14555316a6389bb298a23fc03c807b0e321d4ca618937079a4adc4b989e1067252d41e294c9a6fa1ef2a62d4c5298f29f43608a90a98b1c643a983d1126e530e3618a90a97f01e403d83d5297d530603c807b297f0f0c4dd54bd86720f12a5dc21f055d52e61908412a96f52b43e054b580f201dca59c1e3031952c63968a970e6e1c7c4c989bb00f201ec19f83c5295f201ca56c8b30e8952ae28d85a4a953018c41593672656529e9b594a5801a09aaa51c07d09be21f2a50c07f0192031aa4fc5cf259a0f2c063807f035d52763a884c6a93717042dc5499885611e2420c66311122102a4bc4b1085a4a62a26c0d128995256211848d291549ee27b81c90af249ec2d781ff0bfd4ff60e780d127f9524e3d48788a9230624044548f8b9206caa46c041090e522e2359489a60a01ba2f8c5f1290f14bc2d9548583a203bc0bb527b8b5e49eaa41c6e305351f2604487c903cd520607a8176a8ff0fe40dd806ca8fb070c1b38132a8f7011c046547982ee05ec07b85b2a6cb4d943d854778ede09aaa3ac1a30ea519f633b867d0e2951ce3198714a8e317343a9546f886e10d438a546d879e0d62a35d33104d551a61b380d9264e1ebc099441188221d4aa33c4eb08f551962f694638db61d6aa30c20f277e4cc4134545f8e121d2aa2ec34306b1491e26c84d5248e48e4336847aa8b7135c43e545980ce075c063440d881a1d4aa2bc7350bd61d7aa2ac03b0922514e03793b10115514620383f4a66f1ea499b476b8ed64dbaa27c03b27e15136309820aa897172c3a954498602076c9ff52a383b64a8a9b0c21105564d8411e5447883e11a29d9c1d700ce4ecaa22c1e72887022c3e4d3630f9151062178456870f0e1c1c08714a87f0bac32d86d0a5470c3c951543d89ee15fc23f543b8f4a1e32a1cd38503cd50de27b8478a86b0ce41df543389d611e2a18c7a10f8e042c0f283510fee20541fd542f85b61d4aa16c56f08f150ae2ae813aa853060409653b7826a4edc0b75419a8320fd2a13c42b090150961b183f4a8474aac12f5421a70601baa0fc4f9251d5076326829ca8371dcc3fa5419861e1d6aa0bc87d2815505639a875aa8270c3ca08c4f9018d503e99387af267d503618783f4a813193422b486390c62132a00c7a9267d4fee06f81b70f1a1e3c3d687cd026607941b193e587ee0fd29f0c08927b34f4c3c653d7a7064f029e9d38327e14f3e2158456a79b4ccc9f853c98b8e082a217c431085e1c529e2c2b701354ef69f89333267d4ee626c8502a71b1cd42f5875aa6f30ba415c821126f20aaa9b0c7d70fd54d6602282c326b10e4e2bb847887170e2c3868392a6b301dc9ac535b80ee4fea9a5c06327894d16031934aa55f1c949c648c380d64aba460c07d27b122fe17593d28ecb01943b248bd83724d1245ac4d726b522b617693b8915701f49e648a985ee4f92453c4dd26c122960dc9408914301aca00489f83724f3a44ec1b92779226e26a93d6913301dc9f047dd85e21f72037c05f00dd05b603c816c84d3018c134408d80ee0232155c07b055505be03c816e82e301e40b8446d80ca11b2235c06508d5022603b8088894b01f4252446980ca11a2238c06508e111be032846e84db018c136427180c609c2137c06304dd04ee030813a826b018409a413780c204da09cc061027104ce0308132894701f425144a780fa129a045c077011512a603e84a8912722d44524887916a221a42fc8b510bd20be45a882e8f7f23043df4769915a1da2445c8ad11151f5e45687d68f4b22b43d2487d917a4f223b1c8bd0ec520d645e8892903b22f441a481b903a206a405c81d10151ff640e87fc8f8b20743e2487b90fa21ea436c87d10d9218e43e886290af21f442b483390fa20ca3e1c87d0f85224644f88909113227c4444831913e20c2441c89f11051dce461877289cf230c273488591862212408c811113921d6408887490972044425487390e6226a446c8731119149644c85248f9b22643e64767917e1d9a410c8bf10411f5645f87d48dff22ac37f484d91521bfa420c8a70dfd1dce45086fe8a4b213429244e79082139a00bc773002d1db63b680168ed31da400b47678ece005a3b1c763002d01b602f806ca64f018c993533f81be018499f4781836e1e02964c08325910ab604182aca57f020c95f46518e3219421aec71d06b90d7e38e835ea4ff01a493f427f80d209fa15ac08305690abe04182aea507020c94142b381060aca23dc06b08f50536033814c813701fc04d46558e321952329c7190ca5154638d855086b71c741ad43618e3a0d821acc71d06b11d2e38b874aa4f7020493d4179810205e20bbc08102ed05f6040817c88fb01ac23e447f80d611fa23cc06b08f14aa621992a8a4e301a493853b3861e4e223f3c21700f20bac3f3937680db4ecc036478180f2036c0c1816c83571e0445687f1063106a60d5875103514dee176937aa53f184c94f537b87f20c5a3f3c77d117a1f9c9bd540b90861412240c06b09014ca63a88412907f204441f47b5917a1ed23f1d32904e11dbe00b876f0fc5502606c8132a80f1a943755405827a03e2942c0832509500e15c935e84d7018c135479b89da1bba054c79b0151500606984eb018d4ffe06993fd89da031a9fdc7db01191e9e44c87a6a7f301ec9c053f786ce)) (q (ReplayFast.packedGroup 6 0x527a164c2c911aa1b14042807f0d862a1451785cb089e1332164c8d507660b2436186c515090b2649188570a72060403f802b0036243c1a78107025a14fc37a87451eda0b24458490f8d561c64487832f078e4a4c3a984bf0de1248e45c92792ae123561d9891311aa248a493c2530ca1248e491833f0e4a249a8fec5bd2b21249e04280830e8a22c449388a312821ad435b91fc924f021404085170a36526c49348d591aa244a492c8b10fee4e8246ac5cb00fe020449288d50796047c0d84925ab06249c0b392791162219c2c8858712564ebc492559da71e0d4aacdc24f05bd566636189c2a7274e4c1a9559789be1e72acac2bf05723f4a8d1c8b10fee4e5a7dacfb50576468aac9c08500fe143c2655591810a02042f385b6ab1f146c29f5583810a02042df95829ff73fec7af81851ff956363fd88572605562e29f958986a6561e3fe8858ab0b01fc04182e0ab0714a42dc5577879a55daabcc3c92af1525626d9494ab031b0c482557980fe020cabc557f8d86249aabec085010216ee29785f30b75243e48786c312f155ee54986c3127155e619082e0aaef092c171557587aa1d7aab9c72506da1d143bc88baa7a31c749e855718d862672ab7c085010214bc2dc556d807601bcab5d3b1113155a603f808102a205540d454f3879253caab3c183030a3dbaab2c7350ebd558e99981328df31bcc37c856285931fdc1648356aac308ac1168714aabf174caaec86710ee181aaadc07b05d24e8aaacc063041e1d8aaabc4df0846197c238555581be209aaa9c4b12aa31704a75554f80fa137443e554d85ee071c9b5554b83a605daaa4c0cf2a8f07340635545819e550e0e780c6aa8313e423f553fa2f6485491581cd060254f620583f4a4eb0ff440a88170fee22cc93a553ba98249e2a9cd48908d154de27c875aaa6b03440648f76aa674424885865b21a154c626a848b291211ba33bc2eb05de412a21bc56f086e1d6c33b847aaa5f1aec9bc552d8076022aa95c59d094554a6340827e82db06fc06f816caa4f0c041fa552580de548e9e58502aa4300eca2681810115547e8ee84df104d547635d86d2aa37020c18380c6aa3303d42f99320aa2f036406f8f60aa2b1d9c3bf5513902a0ff2a88c03d27e1209e0308826aa1f016401b550d864e0f2404982e0aa17108420f9222aa130ba410882b90555541e271865908d55416161878b8f160232a81c1d101de0532a80c56f29ff13dc23f54e389e2538a808d0110ade402a9a7c1b9269e04e2a7ec343079e0d6aa7dc1d3060e0fd2a7cc60510ee21e442888b30a8a14fc24286f50e8153de9688816a9eb173c04c81b2a9e70c8420d54f184960d62a77c12507560d6aa76c7310d521d2aa75c52f0b6953a60748176a9cf10f429e54e58e2e1d4aa71c43308f5538604c82e4a9bf1c4432954dd90a214f2a6dc5290aa1536612c835ea9af0eac1b054d5889e1542a69c145297f1cf42c054b1865e1baa9e8c3c70ea54bde1a1835ca55f0f1c1ad4a97889e194a548c80725a24e8253ec73d028a0e3a536c5d10b6929763168036948f01e403e94ab0a364bdc4344a2b90ee21e442888b30a7e1bd43a249e192e60d4a4ddc1270aa1264e316862b006d25ce37b8744912314fc29e80fb087a06cc26781dd09fa182a435c7190ea5169e43594b114da22442f58a470bda17bc28786e90b4e1bba49bc31b27a1169e46680750b4e21a44598973152e1aa496f8a7d06021b14063832b126d25ce34888ff8e461d0a448c89110d721ac54848918b4e21a445989930eb521ae2d3886b112221bc405807900fa01ec36386bf0df60f144dd45a7a96229b42d388ff0e161d6c36d86dd0ebe52fc46680750a1e186c0e68205018d23fea588a6d0b4e52fc466807500f201f44f08a2b255e23fca558a5d0b6a25cc0b981ff0ec125ce1ea92af11fe52c453685a7297e233403a807900f616d40b989bb03fe1d6c3808973078507fe36e86db018e07fca68c5150c354abea588a6d0a1e4abaa5bc6dd018d4abea588a6d297e169c03c80770c3607740c692af0f821d7c45989938e6e1cb44c99279152d4abe1ea807900ee01ec0c687bd13764df41e149e1a96229b42d394bf0e364abc3af83d50ea652dc30d81dd080a160c2c789e1148e2a5ca67c72329871d14a60d3ab07f952dea588a6d0b4e4abc3ad86db0dba1d7ca5f88cd00ea145406381d30b6a530c52e41ff83fe07bc06352afa96229b4a5f85a70e6e264c3968a97255e23fc38f807900ee143c30d81dd296e0632957c71b255e53043a954cd82520d7aa60c3cb298227841eb89baa55f201c459927892e71cb454b94b114da52fc3a983cf12e6201440a8737132601e41ea8755255e1a443a986eb07960c441fd89e08b4f01e403e85d10bce17ac52e8a470a3a169aa62c107031d530ea588a6d00f201f4a5585a5145614742c18a46a97f01e403e85bd0b8a52faa58d4c52962202443694cd11fe01dc3e18079031a0774a5a89e10ea2530c49b83290766106aa66c07900fa17342e194bea9635314a5885cf11fd52fe52e94ab145552c6a5f89e1296a1f0c40c87bd25b6078ca5894c787aa0ff2a58d4c5296201e403e875f0ba25332a5fd4c5296201e403e94bf0ebe1744a6387bd25b653362d185c114b9532e1948416a98f1d4403c8077031e06340ee84150756) (q (ReplayFast.packedGroup 6 0x414c15b963700d61df43bf87a90faa04d4001801101b208f481a505380d6414c3be9637a77e544481a505380d6017401387a9026a04e400580d906ce21f483882f1055a414aa8cc15d017601ac0df81b9223a464c2b8856b2a321c52b1ac5270b965352b19c69d0e7257f2b02c36705ee4d3a369c40f00d63d2cb0280691dea019c74e84ff2bfe02fc05d805d02b605747408ecb01b206e4b1a85530b2e17fc2cc85290b7e1544b19934926d61e5c3cf836506ce20dc4088f310eb23d3c36986d50c460994431851f0ed2128c0218f4709763992b19c06900d658cc77a563580d6019c74e81b901b201a477a88272c670be417b8f4f2c571d64798560580d601f403c8f471d664f8e2d889a29eb702642674ebb841e57ca207c48b091213fc27e95ff00d2103c7ad8f2b2c3e3bf49f185532c0a1ba44d187591d7622a479b56058912122c0ad8e892c3e3d6cb02815d2c3958160dc859901b2573409a8ebb0f5616c441b96311ea54f8e244806909163bf4b0f84fd0b2e056c0ae8e892c3a03640dc8ec127c63cdc3ac86e8a7c701741b382f7269258ac23288cc9d831cccb0246b18d62576275cca8f0d8624d2207c483091613fcaff80bf017600942078f211e823ae4b1985ff0aa63b040338e9b00d23bcc02e8079037e22a479787591e8a0be49f156338a5216fc0ad85509d73120c033848b1d36165c0ae815b0aa63b24b0881b901b204d43d588371d721664ae68eb10b623cf4b18c42309453ae60338e9b037201a477980bb004a3ae4760d3211d613ae603c88a92aaa3cbc17c87591e8927160df9554934702ec01293208f03146c29e884f25b64df42d081830f0207944bdc3d9077d253e01480190fb5250e2e080bb004a526c265890d833e05da207c0290032103c3edc6ab08ad103e2a587db09161c6c34884ff2bfe02f40138753081e0f44157829305221aac4868943058a0b047804943925e1b0449e4917928625ec11c8a88921b3b6c01383d1017a0abc76c890d11621d1c4e2894305462a6a486c02707a202f41578ed9079e1fdc15e890d272e245a468c7f706a1103e348854d0a96103c38d875311a2113c481c8f70d82240a468c0bb015a082c2a3854d2bfe01a4033805d004a234415b83cd02ee253cb1782d905aa12eca4d89a31d7e3a3c7608ea91d8601ec17881bf26bd268e05f80bb03063ae42c385fe929f39d40f189e9129e268c492c9250e8d234605d80ad004a006404d81772c61103e38d8753017602b40128019081e0f241e5809b02ee2344b18d62f1cea39440c28e72ac5f58bc72b81871d5158be0c481831ca92346468844f0d8a23da3edc48309161c6c27f80bb015a01a4033805d004a00647778e991e4215342a58e7b2c5a58bcb13875307920f2c04d81771cc23abc0218187011606fc3ed562f80ce3a6473d80d90e3614e40af9297030251d473080432877022ca1d810cac5b01dc03e8e6109763c92b15c8270b0e2322b14c0671d3206fc0dc8eaf1d8a065c94b562785f20bac79686e31e1d5896b078f22ac4701ac79184891e5558860358e8909123a02a45c015000a522ab0fc06b00ce3a942448e9cac3b01ac76984891d95586e1dc960cac3307740af5617808201bc22388210efd585628c9300ac2727c408388e2ac2301acb08848b092241d2b08c06b1d02120c73f560f8916124491752678efa208c2344f5b80d63d6c93384951e955836396874a9eb7122c2448f5aac174efc3be826710f9523620f948cac1309c43d7813aa9eb0f44a7a56078fee0d4ab02c06b00d21b5c34647a3821a1e8c9f85287879e4a1a4c1c3f906ce260ab01c5c30ea54bb6976853cac0301a40338343072157fe1dc8a72abfb01ac03495fb8c521a2a431c72710c64c02afcc06900ce0fac1c5534d8f0620a4245934cabef4ccc09c55f585d652a2af9c2eb26951d963b2826aa5df06fc0e092ee845f1c3c389822eabe3083caf7c2f904d557b628095eba8422112af4d2ad08f5579e27c847aabcb459c2459168abc7033c20586110415578606d818702dd577e39b875cabbb1da43f582aaabb70bbc9b555d9894a1b44439883cabaf03240ca809aabab14c4ae9c43b0e29574617f82cf250515ee079857b0299573e0e1813a8be3170425685f0ab9b06fc06f8183276d572e32f86bb0ed55726a608746a9d30674a7454d184125342a47c3d1035e523cae3c0e9264118e63fa87fd0ee622ec31c8740ab8b1684ae1c8650319570636b95bf8e661d6aadec7210e8156ee39e8714ab73051439e95b2ab171bd437b958aab6f172430d54fd873653f2adac73707d61d7aad9c52f0b66538c2c055b1839a546aad7c3b50e9556b61a3811b06bd56ae1e8809905c156a691b8f2d090e4902ad3ceef238a121c8e355a5a36a472435d91d0ab471cbc3a5559fab3e008aad0c07f01060964171559f80fe020c190824b05bd56661258360a8d751ac0375593a4023f8c15d92168047008cacc89188acb216c2b2559185462a7aac0c6c3128d008e01189232ae3527c4a348018e662002a4fc6c3153d4bee3628a8c94e71cb497d49238e5a0ecc97d48d58b8e564a426c2070835008e46a86c3004629ccac988d50046171c3618a728593213442b853c80472354164958100460774042807f124621ec30584fd121f173c2654023817202dc05a80230102) (ReplayFast.packedGroup 6 0x40860ad8f26951301e49b6456b85ee4f9a163c2c702b615aa417d4a515290b1e2b5837100d220bc1638487091a4254824907d096613048478f7b00fa136c211803b1512426c17c865f0d612a26033901300d241244f4c6e520c20bac4f4815d205927a602e81b92685277e3fb8356858f20bc2b583712bfe01ac8419085210e124c83a84b3098242047b9803b0d1a4224372905b13be3b0416349df80d61a5c0ae83b3204a27a43ac83f920e10b1e0348a9505321a6453d824f058e24d2346c07d00d6421c033900b00d2410c02e86c705f2196c26f8689296205744ef902503c606e49a346898d1a1c24344482f8ad60dc4aff9021205e1a44a5286ab1512181443c882f0c8a125a81dc4b71ee540be0359256a04315ac1b884870fde1e448109027852240da810d003202a424a80bd3d30fe14056034904705d6083c033900f02ba40a40dc93bf27ce1df4839933d0eb209ac32f9096a0070a4c82f47ef8052006438d871908ae36da3c8c6e1200601a4820907f0cbe0be427180bd004e1e4483b84232bb21aec15a90508f2301a482086e720b241fc17c80bd004e12d425b87531ee201dc3f782af20a20aec9b787911131400e37384b3098212fc3a99015202e3dd4848807709c6400a80bc07d09b6400e3f7815d20051fbe05d80ad00ba009415b83d1079205dc10587ef20423dac831901700760be49b647ef80ce0174175935f062a1fbc9b188991ec606e47af5015817602b4034806700ba009481e9001208a3d9c33b84db0076405415b83d107924d6c0bb820b037e407e0dc9114a02b01a48259045017a009c157903b05761aec49e500380ce0174801901520c640bc8488f7d05d606e403e84db201b00ec9a1500380ce01742719003204e403482e8f75037201dc01d904ea007197c17c84e3017a019c02e802700fa108caec86bb055e400c7b4904d203e00ec0dc904fa7e24e0caed456b86e202f40358069004e15ac8359067207e121c246906520da12cc370906920de136c21182f90cbe576435d82b5209d15ae0ac856b246d52969628746a46f57fc03585970a9a48dca04d4090926121c91f5409a45e123491a523780d60dc475c86e12b521b9c034806700ba3ecc91791c521ce45e4271865f05f206e436a889710221f7ca52879e9f6701ac034806700ba121c02091c721d245ec90a82f903724fc43be877f0f0a528c9b187f324720c6425b81e301163f7275cd23b1207121c918456b86e201a40338029004a006401385530b0e3fc4243848d1d72388492491cb21da45f4918924b0ae215ac0dc845723c618d432491ad12061c5275cc48d090e3ecc75c51e380520064a044eb9891a121c2a98069005200648f184572c661aac14d91cf053a093c372924d0cbe3ae28f1c06900ce01748e2923521ce45e437086e7037248dc90993f109c60be432f938326d646a6afa8fdb801e11c27d9c0ad003200ec01f8fb31c363f6c8d484c3285e1d4c8a7c1a701353ece014801908ae13047f1864d1f653fc62a9806b00ce48ec874917b1fe244fc06f889f25621e0c9f8803b00823f74260922e9fe31b4c4d1806b1c3a4b92369c0bb29d10dc6aff806b00d2019c01480250032009c20783711c3a3c8c8e390e9247a1254b07923f0da6419c2a6859702b2115c2a985710ad645ec31a86490c9a06e438a91ab120700fc9df820f0efa1dfc3d487d5027208fc1b1834f06991b4e1b8806b081e3c8cb07923d00ce43a403491c709fe57fc05d80fb007a0364369877d0efe1e143d49363265e1fcca3e922b12063f747f8815f2bc606540c0913f021a06fc29c81350aa6165a7f8c06700d643a407d8069238e02b402e8019242a0bac18a82b7013612ec91c807d10fa06fc0af8195227d240e0358f23007a02ec013808b113206040c482b722f60ab4af191fb05764852369c06b2a223c8a1b8c40f00d6019c0ad83712016240c883437186e257fc20786d302b6165c0ae849509fe02fc05d806b1fe258448429087204a151c2ff8599229e478c009800301be406c2d89081094650ee9e98838a3c701ac81291e3277e495e1489034a3c716640dc806900d6410c02e877d0f521ed4a3e816f20e2406c3ac85b12112420417c94a2a32700ec9ec808aa29f02ec03580250302453c7b9818502ee406a8a7c0bb004a12ec0bb949a9fe30dc4aff840f0da6165c29c815d092202ec0358025007a0364481919324ae151c2a5911d1fe2478c0c08183229e12ec2d98178a3c701a403591e3007a04343d3878326ed44760c4943a92070dc4aff840f02b6165c38d815d09fa02fc05d85ff0b7e240c3a9494382ee3e72481c5290b7e15442279637120612ec4a1490380d6132c2d889031f3b3e7488e81871f513e760c481831f3958de4a185b1097606a2829c7a902650dc62a986d30922103c27f806b00ce00a400c815b0b0e0dc422b905286e30dc42a9849100d6019c829d61121ee057401e80d920a646121b8c553092a01ac03383712212421c0ae803d01b2414c8ca43718aa601ac034806702ba0dc486891672086546601e80d920a74f3444f50118b82268a1b8c15d0c9a192438c863500d6019c012802720a6404485c9107218e00f42b8856b041e4efc38a877f0f0a1f543f9823f069e54648798371069954660358067115a0a4c87150538e3218d42a9806b2a32)))) (q (q (ReplayFast.packedGroup 6 0x253e3928369a6aa4b9a19ac02900321c6c38c8456858f253c19a82c706d2183c50f4369858e0cd41b48a1f82b63ca21b4c335129e0b1c1b48a1f00d2019c308860d14e2120c0ad85911dde3a647958d871e423b148f187530da63abc06f8e7d05f20bac79694831e1d39f62418f212c5a01a47778f2b23c63b7410780671d3206e426a882708ca4d2a538c335058e408250fc48920410da653882c7929e0cd41638487092210f403583690c1e287a1b4c06b02b63ae2163c94f066a0b1c035806900ce0174014801906d2183c308860d1cfa056c2c8901508ae1c643a986d3047e48ec87691432396123403c80df2496478c8d6803f041e4efc3be87a90ec6117444f423f8052006422b863500d601a4033802509161254874923f238e06e48f191ab007e083c9df877f0f061f543e6823f03ce0d3ca145015ac1e48c27f0d38f274139f6035815b22fa122c8bd4a45a30a122c8c4436986d2056c0ac917e86d301ac1b48a1f82b648f21b4c48b143e18542c8836902b648ca1b4c0290032115c38c84c10ea6056c369914506d23f8250fc15b2491253e16395ff14ea253c5228a6b08ca1a5c3908a3b0e8222c44288e7d090e161c50f4e7d858e291453595ff14ea1a5c19a8e7d02b63caa73ec33502b60b1caff8a75148a29ac34b87210e8222c4428894f066a01a4777865f1e5a1b8479384831e42153450fc545143d291619a82c7129e1a9473e95ff148a056c7f8cf2b090a3c82522ca7502b615347958a450b2d39f6aff806b00520064352815b281215342cb963308ad259603580690cee1b5c347494f866a253c4b28e7c9d0f1aac5344e7dabfe01ac2cb815902b63c8cb078ff092cb253c19a806b14e22594348815b281125965388335129e0b1caff8a7500d601a4033815b02b2161c092960f1d7250248e390e922f628ec4b286e70e4648543a08521113924a61e8892894e30cd4035904e948b1a5c522494f866a253c2a680290032115c035815b1e461254355923e929f57fc19a806b129e056c2cb81591fe23c8a4a7c54d0669148645887f725cd0cd6163833500d63a045389083092a421c83387491cfa29d446584912c2201a4821805d129e161c2278a3b0a4229a24a7c06b1d021254843894f2c2139f619a806b1d0229c48418495210e58446dc908500ce402c0349043058e00a400c86110c1a40940dc859123c6115c73e90348a431c8c3a088b1115e220442d86f90ac6191c28f8521007e083ca8a93be94e301ac19a90850c1e0b1c19a8a710d2213f435586a514d229acaff8a750e421d0445b88af1062216c24b843d0886287c2e585510a2e149c9808a3a94e301ac84290870c1e57fc53a89e98d2e3b045354335858e01a403383350916121c2468a71212a41f483690492026426430788cb096613048478f7b09b63b0401d8a6b0cbe27a484d4a71866a121c24582c714e240547439092a02b1fbc03486e10f2241bc81f865f0d4a29aa743c48b20d6409c149901520bd29c619a84870fde122c163806900ce00a400c8a710c1e403c82390790c22183481481b90b22478c22b90371cfb1d4c31a803f041e4efc3bf87830faa1f3411f823d03ce07ac1a782b703020fdc1e94a71a12641ec30c8615205612cc538908d203a136c21189a30b3216cc25185471072478c9c193bf207129c62608f7906d306148c94335abfe0cd40348e77058e162c53a83691d121974522c69914d658cc5344369858e3a1c19a858b14ea232c2a980691cee019c7388e7b00ba1a445228e8509aa057473a81b92c0a0da473e87591d1529162a990650a81109e0348e7705d60a4c73c4425843608643b943698cbe0be49b5936708e2004c213842527020da41b287e38e821dcc45743359cf60cd42a0c15d1ce90cd60348e771d0e019c738806b0052006419a860f0b2a164474296112c42122424184570c921f8c745865f0a8220be399868e8fc7019c3078e852c221644b1080290032115c241848909aa165473887e308ca1a842a047e380d239dc0338e7100ba2324b0287591cf9150654a8a29148a15642b085410ae31ddc3a0433580ce39c40dc80691cee3a1c6bb82c7017e02ec035805d2bfe232c51d85ff14ea165c23285590ac2118429485bf14d6154439985711d0a58842448741116219dc38a868f066a1d644518e7d04360bdc1b387e28cef192453486c114e115c60338e71037201a473b805d0dae12cc7458e8305f2565a163c0bf017601ac034806700ba18041b882c72bfe20bc7428e811cf639c4743815d1cea06e42b885970bfe172c2cc85290aa212cc2278e8300fa136c211905109461b9c370883f1cf219dc3cf457180d239dc743806b1d023a14aff80290032154c2c3857120ca3a24242865d1cfe115cafe904aa0cb019c73881b900d239dc0358e8100ba1b9c3708e791d1619dc271865f20c611c40078013104d418e414936725624dac0058134a0a301a473b806b1d023a24760865d14f62a52417c601058e01ac417904f82b63c8a7aec4851e7d3d167ae84851e8941361488ee6905f57fc1b882c700d2056c7938eef209a3cac370882f1e594136163837100d23bbcaff80290032121432e8f210a9a165c22b963320972a54a7c8a28a08b18a43284a7b8d2e1a6453d502f846201a414a502d8e3a4a1a417c65f0d4a20ba419c8331171) (ReplayFast.packedGroup 6 0x398426184b70ea63c9473e95cb05aa3c0a73cc427047e01ac73c8f231e42120c7934e79847e109c73c4fb380d63b2476784831d953d760358f5d1e763d242478f4c9ebb39fc7a184831eb13ae62418ef89d173c4c2418f189d130a4c7614e8580ee0bac3cf4e8182b63a0273bc2eb1ced39e60ad8e789d07019c74d84831d4139fe2448f5c9cf358447424e7785e23c0252ac15b1d111fbe0ad8e7e884f01ac03484270fde471c0ad90428fdf1fbc0208493084e0b1c05d806b1cee39e430086150c323a0c0de8a5520ce38743a98e8b1d720f34a748e7d14e244fc0c28fdc9d73009400c8591025929560358a551d713a2e0c08a7094ab185405e80bb00d6019c0ad8db9201629543a98e8b1b721034201905b1ce641c2745c29320b622749f3836307ea41c2741c06b204a056c8bd4e79884e39e47458e829d73056c8434e8b80d605740ad90249d07109c035906702b245ea73cce770fde01042498427047e0b1c035805d03ba06f473c94090dc21b9c9f892411f661df427282f9119621f273cc1bd00d601740ad908714aa1b8484484e527e21df4aa7887d210201dc81d4e778fde1244213806b2476056c8414e7386ce2272538d43927e1293e3be93f0942f0b0c04647ef80d608fc213922f02b641d2346c2eb26d9109e2458487058e138411f806b00d2017421381c50aba1a3475c9409238a1b8437395a92426197c8d490508d1b0b1c11f848709161234213806902b6410483e868d0b160a4c83490588f230a4c90e468d8fde41e43c8907c884f019c873815b201108fe11f815b084d150603381bd038a3a3a213c68d084e150450b8a4f091a143c84a4a17884e150450b8a4f8a1e3a1250bc23f058e1a342138541142e15740e284e100d20a4c5278a71098212ec823905f1cee422a538c06900ba3ddc7b38f6b09663dd403e9050949f138450b81c505261574034805d00ee293c25982911ce640f48198a71277e582cafb4e73807601dc034805d20a24fc4818877f05864d8c0464a7180ba417481988a7260a4efa527ca4f20bd285e0338e71201e1234260861920263d7c7fe81bd142e0a4c8024a1780ce39c401d848d202601a4800805d14e20a447ff4541884e1a3411f8335087a0b1c03385410aba39c4807848d0f22404a2a0c427058e1a34270823f066a10f403480670a82123450b8791201e411c0e28e731eee12ec845829320be39de03e805d20a139ce19a843d0f22400c527c03b00d2411c02e8a71204d285e2a084e100d2019c02e90952092404c25984c1038a423c7bd807d142e555c84d86e520a2418250bc07d00d2412405e805d004e20949b3936326d6226417882b7055e41522a0c4e100d2019c02e8e851ce239dc2a084b3038a3a0c2118a171d1219744538825106e128c2cc859d134639ca50bc0691cee017437086e71d1639e4aab93672bb5150603b807d1ca212ec74144278d1a122c11f8489058e13842a08e89084e019c73881c500ba1414421954f10fa3a0c03b84bb1ca1150611f868d09160b1c30185408d1b08fc163806b0d1a285c8418a4f0c0605748124a4f80d63a0424a908714aa019c80581c509ae017452794169dbb212c2824a63841e09a252ac06900d6410c175829320b5293e035807700fa3dcc25d9080942f056c11f47db854649ca369c7770e8d1a3628782c70ba208fc035806702b6402c0e284b32102137434684bf0a8e16cc2c9844f09fa10f43698a5514c61a643a38833092d1b4e035859d1346406a346c06b02b613047b984b3210200a400c8457077201ac740803b00ee019c8058069208601742cb85532c66414482d86e70dca421c844865b0d1a29aa11fc335087a0b1c03580290032293c11f900708ae12cc3ed90670da601ac91c85d100d244fc2db859d142e1aac14d823104a615144af88590ffa0d5a3edc23f200e293c16387db1cf612cc792833520ae3cac8f186e7205e3b7282bc42300ce3a640348eef09c2017432e88a7104a20dc251859d1d5e1b4e36987528fb70b1c270823f096601a4033805d091a1f6c92290ef239e01f40e2855d20ae414490b505780d2473c03390ef0966491402e86e5249a0be483195568fb700a400c87db200f08fc163806b00d2019c2a68e7b20ce401c81f848d20da1b9c2c3906920ad08fe035823f0a9a39ec833848b20d508fe163806900ce017411f84e120e641ac79390ed239612340e2855d2496478c0ac91ad22fa00fc9f8877d10461ea409c889f0016004cb058470a0e70b1c11f8a4f091639ec0ac8ec50c06019c74c855d038a138419a87530da63abc06f81350f6621d42f0423f858e01ac833923b02b245ec301806b1e4608fc8bd4a4f858e01ac2e384bf0b8212e44d1907720e6419c91d9239227e16740ac8a4f0c0645ea83bc5c1134612e425f85c71e4e39ec7928eaf0b3a056452786031d8941ce00c854b0b82268c25c85cf097e1d4416385d100d6019c012848b091a41ac87692432286492c096855d0b3a478c1ac8a3520df1c4c3868580a0d3138402e81c50aba2324828c2eb10fa209c3be93f2a09f0ee453a504b8cbe57c281cc217269540de178936ea06b01ac034919d1f7e40ae01f902985864f6444c502182ee3aca80ec2c326bd40561488ee294e30bac10782c314e139f60568019229d29c69ad808d08c61e3450fc7df04d5)) (q (ReplayFast.packedGroup 6 0x1aec7609533151d260e16681b900ce01ac0db90a500ce01ac6e487efa0221d4a166c427047e00f405d806b004a260c16687ef152a375c3a985cb0b9e170425f81791f3a239c73c8493088623dc73d878d14aa1aac7f94e7b807a4f4a73cc0bd017601ac0338feb21ee452452a80d927f61e3492787ad28f939d652a93b126ed375e07d806b00ce1c643a683351b9238bc6d481b301b2062488e844311ed2a56035806700ba130425b84c30ea61c6c38b8dc91c5e38e4249807d1c7e165c37386e10aa6384472084df20a11fbe213806b047e01a46ff87ef1f7e267e26187528fdf019c035806921a2036401e8a55223a1e3429c87ad113e154c1ded5ff0b2d0b36213823f00d601a41de82cd0dce1f9c8e391bf052240d23f3c6e7007a02f405d806b00ce01749f8877d0efe1e143d493630fe629547c68fd7114a22b4175831906c64f947f242cd877a109c11f803d00d60b3424984291fe50b361de8427047e00f40358069059a3efc214d3d914a90b361de8427047e00f403593f10efe4d8c52a82cd1fd612cc21442cd817a01a401382af257e0b3414c4429807a01ac033805d27e21df43bf87a9267a4d8c52a8f8d1fde3f3406c889f114a0bc4467936f06ca553c28f842910c50ef60568427047e00f403580bd00d2019c02e8019004e130425b87ef27e21df43bf87830f0a1ea43da933d265e1f343f981e50fce0b6c04d83cf033e0abc12f86ab2812193c146861d133e43dc8e991492432494c90380d9113e0bac0b683bd2a9e4dbc086851910c5267e01e806b00d2019c02e849323ca4424931920b01b22a523f3c06b017a017401387e7064a1b9437382af1bae267c73a94a324a6124c9314e75a4b6124c934499f85f20bc490647e78f6a1fbc01e806b00d2017414c86e1133e1f9c8ef91e705de528a3f3c0bd015a006401382eb062a0adc04d819f055e1f9a4cfc06b244601f44cf47e787ee01ac03383f905d60c5473a9121218e46843f3816c9ceb0bac05e80bb00d60ae4a3094252405375e035806900ce43448ef91b7233a479c03e82f509be22f23f3c2a30fcd267e035806900ce46fc8719219234a0364a8595589307109c11f803d133e260a54dc6150ea5267e9e987ca93071804213823f017601ac01281e70302250c0c18181017600942e384c1096e1fbc4c18179096e171c94087050c1e16ca4c1c06b1bae1d4a3f7c0ad0302006404d8183007a02ec035806900ce017401282d505b605dc8a591212262452489490a508424efc06c88cf0efd109e035823f1e46057476584270c0201ac6c687ef2501109e03580671d3a08fc791842702ba3b2c0dc80d9026a1eb43e587b10fe61eac4cf8f4914d2079c0c0818913063992534c60306e1260e03580671d3a06e406c81350f621fcc4c18a691e11260e03580671d3a06e406c81350f5a1f2c0348ef50176009403d82f1104e13fc4c181e6933f01ac765899f1536010c0258e6509823cea54dd36300d6019c74e80d900d23bd402e8a551cca130479d84b714d23d1c7848a958842233a534c0ad0032026c15b806900d63bd41678f1505d60c5252ac189011527a6056801905a6026a4cfd36300d6019c74e80d900d23bd407d80bd00ba009c0c094f50936399426084b71e763d1c0258421119e0abc78448cf80f6085c3b3449b8086022a24cc0bb004a065c0bb4427847e01ac7918427093216440ae849a8fdf01ac0338e9d037203640348ef5017a02ec02e899f03ce1f2c3d688a528fa0d8c3f7449b80d63b2c0338e9d037218042e3861b09361ba446787ad0f96267c0f348cf80d6019c74e80d900d23bd4a3e962a893701ac0338e9d03723d2430080d900d23bd402e849b1e76267c467820f2029267e05d806b004a06044c1c1832041233e02581e70f961f443d2884b021a141421f80a10ed1126e03580671d3a06e48f18ee30092126c73288338312511224dc06b00ce3a740dc80691dea017425d82931e8e3c5403e84d305d6505a24cc50f084f154c0358f231b1a109c27e84990d221d2424d85971062172c45b87530e8e0e8c034806b1dea019c74e80bd0176267c1b387ef9e62100c1fa449980d608fc791855300d23bd407d8f4d0772165c2e58ec109323d3c32d8a9514f6113c2afc64f0aaf1c3c2a8449980d63c8c0338e9d02ba3b2c21384991e9a0ee41d183b31d8201a477a86e51e2a155c7a5875913063cc22abc2eb037201742ec8557119a4f6c547455785d6017434b88cf27b62a6a24cc427047e01ac79180fb093229a42ab8f4d0d32413a2abc42709fa01ac79186910e92126c53a88310e4622dc3a04499817e154c05d83b90b2e172c22785510e161c3c294864f0bfe1106370875a884f01ac79183b900d63d2411f8f2300ce3a740ae8ecb0932180c26b85570abe03640348ef514ea109c21e804b091e3d743a088af084a232c02e8e87088214144258016893301ac2a9823f01f602fc05d8f4b2bfe0dc42ff859714ea14a42df87230aa210f4213c2c70d2227a2163c7411066126211fc06b058e08fc2138e791cf63a0452a87ee9ce3197417594a908e2003c00a95f294ab39c42428a549ce3019c0ae815b1ce239d42ae90649cf739e4213823f058e01ac034806700ba361c73d8f231dde3a6479084e11fe207142ae841f0dc21b9cb1395a91e1e197c238882d1d0a) (q (ReplayFast.packedGroup 6 0x103c33b898b07161d643ab8f2d0722197c388868f14d519de79480671d3201a4777806b06ce3c7c3ac87571e5a197c53586770d1d0d3e088834f13b21ec443982cd1fe201a4777806b0dc2589cad484e327bd2766166806b069e04447f889430c321b84ad484e3015a01a4777962700ce3a6411f80d928fa3c7c790804b1b0e02ec02e89e91cc201dc4ec84b50ea61014b14820b10fa0604742c789011527a626186190ea6068c202929693b30b340888f2509b601f411f834f1e42012c20f8ff100ce3a6406c80691dde361c02e808713b213343a896270fde3abc0df8796869f08fc03381111d3203640348eef1b0e0b3402e84c11cc2010c25984bf1e4a136c211854b1d8a27643d5834f037e3abc24c875293b301a477780bd00ba009c9b188cf1e060abc15b808c869f044402e823f00d23bbc0338e991b0e130473082cd09663c9426d84230a963b141a780d9026a154c2ae8f292bfe4a7c2cb852929361264972454b808601dc06c81b914aa1e343c487ad0ed221f4131813288171eb409a434f8c32250a088c23f007a4fc4166848d091608fc01e80bd00d601a4033805d004e1dfc9b181112812473c877924b01b212cc26092451fc6108c04688cf056e0abc90041118efe102c088834f047e0b342459363007a02ec01284bb1fbe022c0c0818702ee450a1a7c23f059a122c03390ed01b201a48e5877f265e1df401e805d248601f42119559119e46b48ff91e30a72152c086818113d2132a088c40b12861dfc9b1877d106a08fc01e82cd017a01a40338027098204448668f890dc212cc37390f1011a43ac86f84e30cbe0bbc36886bb056e0abc86b4111866a1dfc997877d0f5208fc01e82cd01b2186425984bf0dce1d4c0888135026e027405281bf069e12648a0434f8efa2074411877f00d2017421184a308e21d9c2cc826513464492088c23f01b200f40348019004e154caff85970a72113c086811103020d3c94b83c904be0a524a1c23f01f62316033815e8f470714213c55d0269102e166848700d2471424592310f0a1fcc3be933d017a01ac01386e10dce56a4909865f05de0c549b782b7055e47e2166c23f017602b40358069084e00f41668e851c3a471c205960f281248ec30c86e10dce490490a82ef26ee1dfc3c293630fe60c641fb820b128606043a9808b03463f72205c427047e01ac742803d01760094205923f092a48ec2608fdd27e21dfc9b1808b0302061c0bb913e881708fc213803d149e3a14213823f00ce01ac87480d9007a0b34765923b0816184491e81c509ae23141ea81dd0f5204cc1b1953f00d601a48e3805d004e0c4417587a28817109c742806b047e00f4166806721d23b2c91d80d900d2471c02e802713b248f40e284d7118a102c90a82eb26ee1df43d1c87d00f601dc8fd8fdd052a0b4c156440b9d0a109c11f806700d643a406c803d059a3b2c91d89d9247a071426b88c5017602b4205820b03023bd409a85531e1e14e43d14f0f8052006422b86ad0b2d3bd62138e8500d608fc01e806721d203643d592b1265e1e0c08693bf0a72478c8d548c580ce01ac8748069238e01741c5922b05ee0d9c462934893b33a140358427047e00f4166806721d23b2c91d869100d2471c2e895ff06e229d477a89d907aa0d9c1c5898a93b301ac90a81dd2456102c4ec83ff27561d1a77ac427047e019c0358e8521d200f41668ecb247617441b895ff14ea036403491c703ba0c4417593770efa1dfc3c282950f524cbc3f9823123c651f429c811124ea0c62765c06700d643a405d805d09821b847ee84b30dce490403b923927e2485417784df0efa1dfc3c2887d26c61fcc0e28319247a0fdca9040898586022274ec1c502653a160ae82cc9baf375c248849324c9375e92a849524b1250e05d80ad0b9e4f22166c427047e01ac166917b128645cc6eb806b1d0a0a4c8ca4dd780d600f47d48dd71cf61e340454dd780d606046eb8f9c9d0f070c2b54dd7804a02ec0bb4943847e01ac166917b084e02ec0128dd70302250c11f8427059a01ac8bd8dd7030201a48b393770f0a1fcc17580ad00324f1c04d4e85892a124c8c884c12309375e035806721720364034916726ee1df43bf87d5265e4d8c01e810d0a72375c8c88e85230a124c21f919501163ea4148915b2ab201f425b918e9d0b01ac260808b1f51375e034806b22ce02f40148019004e13f42488495148a46548f1845722b618d4107823d056e0ae4157916c859b08fc213806b00d2019c1668dd71d0a02940dc90d1220a29a49bb8edd0f0d3a16213823f007a01ac03480671d0e48ec8f0910501b23a149bb4e87884e08fc01e8a7114d318045344e8594e21df43bf86010f524cbc44f810d0aa614e41dc85969d0306e406c803d0efa1dfc3c187a9265e1f3444f810d03ce154c29c86010779375e166823f017601ac01281810306375c0bb914c9baf00940c080bb047e109c248849502ee375a73ec5c1099539e601e805d2685375e0c1806b00d2019c02e8f9d225244fc852914922a206e425d914b052601f4269913d152b4ddc1759340951f0bc445e498394d223ca486c0bd01760fd23f3c0bb004a2432166c427047e02f405d806b00d2019c0128027059a06e40db81bb037a434485290f3220e260c4d185b102ee440c3ac83d1033e442c15790db0fce) (ReplayFast.packedGroup 6 0x5747d9823f062e0d3c17580bd004e1f3c03d82b51e191f3e79f804b083e06e41a78f5d01b201742308767041e4132230c7ab08c21e5a18bc2cd04260d3c1528e8b05d604440ae8fb3037208fc06c8025090629a418b83f707f23cbc48b81e70302060caa58eb0862f0bac0dc805d004e07ac3e587cf0b361eb43f9807b28fa0c5c7838f2f056e0ab248bc1b901b201743e5859b0f5a01ec03c88a51e0e3ac43c8c36329f51dbe01281810306552c75b467781b2209c43e85530f421e422cdc7cb0f8e1eb443e846188c204d2152c21302220b3411f82a505263d721a7c0691d723bca152c2930dca3d14034806b0d120ee406c806900ba0c9414683ad0caa0a9477e8f431dd2197c20f804b041e23343b795f0854b121453d89171dc1084e088815d059a08fc243848d0cee084c15284c123160d3c1499170869f01a426091651bbe01749bb82eb0efa1b8426184b70ea646348c387e7294606fc88d42a584260b34246823f007a04440ae8069054a45ac7d0829122a60a4c8149160854b084c166823f007a044406c82a5091a057402e82931f5e262c146915e854b084c33b8111059a08fc15284b302ba0d3c246803d01b201747d1917713160a448aa434f891a00f406c937705d61df43c287f3062a0d3c7d78fab052201f421195591f3d0d3e15b80d926ee1df43d4947d0efe4d8c246803d00ba0094013898b01160aec0c08187069e0a448c182ad22dd0d3e8ab954b22250a9610982cd091a121c11f803d0222057406c805d23163e9c4c5829122b1084e33b82cd091a121c11f803d00ba06e410984bf09862914547859b069e3f52109c677059a1234243823f007a044405e805d004e084c54782a5098212dc4ec86e70dca38d492e92610ea6136c211865f05f2576416c86bb055e48224ecc4b7098206e411f80d9059a017490f8e0f24361b843a9807d09b6108c91087e705f244ec9a4879710fa060c1b383650ece083ca1842a580ba2a3c2468487054a166c4f48fd48b371b9c7f6834f8312464a152c03d279a0cd402e8a8f091a0364452889f28fa0d8c22e84610a961d4c152834f1fa50a96373840d121a3fa2109c677059a1234243823f007a03640888069054a183c2c8858b0b2a084c9e687a309824762109c60f0c0206e411f80d9059a01a41098fbd23b2062499b87a28427183c30081b9047e0364166806900ba12cc73089d923c620cc7e08fc51f62136c211855d0f46292c3d587b30e8e20dc3b3882d1162128c10a8213114e166c39088a293b303647e391f314aa524c3d142a5837200f406c806900ba276452284b31cc228a47e391eb14aa447426d84230f1a1e243c787ad0ed21ed440e887d0f9a1e8c4528341094a128c1528780945312cc0dc803d01b201a43a486e10dce3a046fe8a291f7137f60348e611bfa39e2740c4e309b647b2730c07700fa3f026fec0bd00d2009c17782e9056a46e2522c06900ba476c7de86e10dce01dc52a91dd237a1e2427182ef10f927660dc803d01b201a402e84c1096e476c6fe91d50e921b84149875300fa136c8ee91bd0fce0bbc893951f0f2e060c2a9932f0f23284c0864677859a08fc01e811102ba19dc4ec8a450f224fc4245848700d2475c06c80bf01761df43d4881d0f46227c8f7855308ba118425d85ff23d216642514791890e122c01e805d151e398474093f10f223a0402e8a8f091600f406c877d0f52227c22e84bb052648948d3807d2ab13a06246848b090e00f406c805d24be46cc9f8820f0efa1dfc3d484bb113e49ac22e807d0ecd398602e8a8f09161234148828d244d2a3e0dc80d926ee0bac3be93830f524cf444f846508c2529a522c48b091a29144f482911fed27a601e89e8948b1234245803d01b201a402e8a8f148a47c44c591b2951f122c0348fc31f6e4efc3be87a9267a1e8c44f947d1fea11947f395f10eb23fe2522c749007a0364514c18927e21df43bf87a9265e227c0868553142714e42cb49e9a7e20624740498b80ee262a4ecc4870916123401e80d900d601a402e8a4522d246644ec8fad00ee0a448ae898b841e262c9df845d2a2927664ec829122b927660349169007a017410784bb232e01f4211951526ed262e1078077277e1df43d4933d2ab204d422f80a304d519de2e385910c02121c245848d02ba19dc4c589d90526497a4ecc48b091a02b40348019052647c48cc89d9030206247fb84bb01360a3493582cf236601f426d8a8f242127660dc803d14e125c650984651451256e4ad846512e1262e01e80ad00d200a400c9175244e48748e081b908ae478c31a91a7277e083c538877f030206243ea8fd9278a08f233bc3b3091a122c01e815d01b201a49f8877d0f5219dc8f8919928fa2274928894386c6243233bc15d052200f49f8877d267a1ea406c80690cee0cd44a146778916121c8eb918923620bac33b494381b200f49f8877d0f521dfc9b1933d0c02122c0358069128657940dc8a7114aa060c7e187530fce44aa4a1c48b05d651f44a1890d06c62274a30915c9287122c8c091af0cef227c107846504d5103e25b8e62869f100c48641118cee044411f80671d3203641a78f27059a135420781c50aba588c0348eef2c4e209a33bc111059a0d3c79384832c5a3c82207c94302220b341a78f2709063c84b1180691dde01ac0338f290c22))))) (q (q (q (ReplayFast.packedGroup 6 0x10342a580d9017e02ec02e84c11cce395c03e84db084610940dc8e5f05d61854230855d106e39ac24dc49b0945152e0348ef90982396a206c0190052115c29c80d900d2010c206911d1d7d1036021805d0a963b3c76684db081a19dc0e281bf03863b447548ec70f9e1d6444a93df1da9103617582f91d861b9476a410b82ba01a402e840d02163be42a58ece8217103419a843d02ba017425f844f02160a4c37287530f02152c7668ed31daa136c211865d05f21ac23c0c06900d61a240218ebf1dee3bf47408eff03122954211865911fa1e241e8881d126a1b0c252410b808601dc06c806900ba1fbc75f8eed1dee06e40c48a5509b6108c88e878d0f121e3c3d287ad0ed21ed440e887d0f9a042c3d1833b09460ba43c047ef808601742a58ec31d9a0bac26d84230cee07140df81c31da23aa4763860f2bfe165c2a987cf104a11c4aab865d11ed1f3e01293630e93022c0c0954a8cef01742a58043010e01dc06c8025269211841b393631d8e022c0c0954b2c5d152e021807701b206e42a58a54881b057406c80bf017601a402e840d0982399c72b8e5b00fa136c21181b9084a397c175861508c2154c2ae88371cd6128c307849b8b3217fa212c42309b601a42608e5b017a009c1498e6d0dca197473782f92bb21aec15a8e5c881b05747678e69084a3c64262815d1d9e06e40348ef9066a02f405d80270ea6103416c83a3055e0fd478694691e6910960dc8f5109b601f40348ef901b2017417586150b364d242a9855d06c60d9c7ab8f35084a18040f583f7121910962628335017e02ec2ff95ff0b2e151c2dc840f8fce1d4a18bc2a50966084c088815d047e0364166806900ba12ec18b8425081e19dc77c8ecf0372062424d854b8f1a4d8c3d68461026a029c22e854a8cef08fc021821302220574149961d037229a4419440f8426044420782cc884b01dc207ce6909120a4c7364317854a12ec259821302220574166802900320c5c03b8e691cae12245348e6d119616442c584571192119435088cc862f0a9425d84b3042604440ae82cd047e0c5c7678ec31cae1354b0e840f038a06fc76893e31d51103e02180691d7e0bac02e935b05861fba18bc2a5097612cc109811102ba08fc06c82cd017601a402e802503720c5c7348e5b1cbe135453482eb0c2a166c2ae81e71cd60604b1783798b6205e218bc1b9042608fc06c82cd00d201740218189093620cc9b18a6908c23be41758f18854b084c088815d047e0364166806900ba0a9418b8917084a103c1bc81b90e9212dc33b8ef31e26398c175818909364d8c2304677896e06e406c805d083e012c24295ff0cee029c271846126c6295473686e11cdd19de25b81b901b201a402e86771cb6397c6ba82eb0f9e4d2420189428cef06e4034805d0312152c33b8efd1dda0bbc46747678b02165a3a4c15d122e0de406c86010c1e1d2420f804b037212dc3b384e1106639aa3b3c06900ba1d9c776854b1cbd1d9e0dc80d900d220cc72d89d91cd51d260dc80691de63c4c7a082eb0e910de620780d900d23afc7648ec305d6012c24283790c1e3b440e2874989c214ee2ae882686f335f476987cf08061b8425b8ed509c628a44d1890d0b620de43ad440f81b20174207841f090a1d2405380a509c6166c3b388e70a7623de76986e11da9239e78d86e11e39233e3708efe8ecf3cdc3708f388a7702ec01283f903ca06040c4818302ee12dc72a440f81b201a402e8ef31d923c4c79782eb03720fe42cd81e50312103a212c2cd04260c5c48b82a50222057411f80d900d20174212853b09b6108c3a48ef31d923c4c79782eb03724fda3a4c0d900d2017402584850e923afc7698ec728fa1eac3b3820f0fdf0a4475e4749890a012c06c806900ba1d247888eed1e3651f43d58767041e0a4476d47498372121402580d901f602fc05d806900ba1fbc77e8ef10e920fe417686150b36154c2ae81eb03ca3bec30081890b2e17fc72d84c329b51fbe0dc80d900ba0bac9b593490ed20d9c1078f3705223b7a29dc06900ba3b3477b8f3d1e2e3ccc0dc848505d60d9c7a9934909c61b847aa4425859a084c18b8917054a04440ae823f01b202f4034805d004e10947668ef71e7a3c5c0dc841f00960bac23093630ece233c1078f0b1dca0abc15b82d32922399a212c1110a76109230ac1b9104d14ee20183a312191096166842309b604441098317122e0a940ae823f0fde1854266898b0b9e17042e5804b090a268cb1788e70a76110c47b8a292bfe06e4109823f01b201a402e8597120e154cb198747026a23f445787ab0e424d8c3b38a55084a396a514d62f00d2017475f8ec31da63aa41758749037e19da30ac6150999262e034805d1de63b242a58e628fdf136c06c806913161fbc3078a9b1b2636046c289d9838a157417588268fdf130c3f781b913b201a43a98d8105d636124f4c0691e360bac77e47ef9afa1fba4ecc4db104e154caff85970e361fba4c5c98b00d2183c54d8d931b0236146bd81c50aba0bacaaa498b80d2130c3a9871b0e2e35f46c08d851af6165c0dc82eb0aa6555248bc917069e01f426184b71b1e1d4a48bc34f00fa01dc6ba8e670f9f12d43a9434f80f201dc03d80bd01760094013834f1caa397415783d102ed0d3e03c807d0fce12dc75a4317859a084c1528e8b0222) (ReplayFast.packedGroup 6 0x3ec05e805d004e068c4c18ea103d212fc2e084b51d36268c74f84851d1a136c752936d05260ad473b41e980ce35e43a941a38b9e06ca085c01700ce35e404482cd02160dc426287528217019c6bc899e8113005c08882cd047e01a4033805d02ba022421e8487009612147418e931d1e084c75282930dc23a5c75382eb09c6197c08587e7096e3a3474f81b72b2d042e03380691d260a4c74b82eb1d1e084c3a8805d1ca613340c4936d08ba3a342a089a30b623a8a044c111017e05740338017059a08fc05e806900ba009c0448e931d1e084c74d810b1d4213042598e531d3e010c26d842314aa1e2440e84a30b32268c746936d05e20ad474a410b802e019c0348e9302220b3411f84d52c3e29a41488e910092083c1498e9705d6042c72987e703463a341e8818311e5042e534823f03120b0c494898281130574033803d09161234085910f0522432485d93bf0efa1dfc9b1840f267a019c03490d3041e0bac135845f01123e443f390a900f2036caac408983120222085c48d007a019c034815d03d2130410d90af217e3e0414982912162042c856421b80ce1304246803d043610a47ca421b89820a44370821b007a01a403393f10efa1dfc99e936314aa3e148258f96843700f403480671f0639d486141e980ce02f403490cf21fe0a4c37090e122020bac9bb865f0efa4cf49b795f121b24afc86240bf802e0444166823f017e07a4243821b15360cd603383351b8d086e246860f0c3202f405d806900ce086c051834f037606f488890f521aa0a4420183f50682432a1a7c0a300ce02f405d8069215e42fc85e8291038e42b485a840307ea0d061b1946084371234243803d0c1e1864033806900ba086c85b90af217e42f4260829309c23e04858807705d64d0a10dc48d090e183c034806700ba086c1a090fd219e43fc7c584e105261f9c87090a305d64ddc03c93408683019c034805d098212cc7ca8f851f263e3c14984e100fa2a547c3421b807a18040c48a7083d302fc307861900ce005c166823f1af23a3c75185411536086c1a781e91ca5086e270806709821f9c74d84b71d1a107c74f80db03061674251883b02dd07a60338017017e0b3408886190c1e3a8c2a084e11d1e180411f804303121174752801700ce01a474982cd0cba13840f48e91041e3aec9a58e9705f21b9475341e9802e019c0348e93059a1974270811100ba0a3474b8e7105d657cc2ad855501524d141a0821b0dfe1f343bc81e907f20db222ec06700d23a4c02e82931d2e0bac3cb936301120a4474840bf80ce005c22e8ea102220b341b880bf047d11863c687d70479068e10980ad00ce017400c87e701363a3425d81a301b63a7c7478423036e4ce2109c0bd00ce009c03d80771d2a084c72940bfac3e180403385910b16478c74880bf05263a5a05fc06700d23a4c107804909aa0baca05933d017e017499e826b0cae11944b888c90ec60eb4080895a88bb0b3400b837100ce044411f80bd00d200a400c8027007a122c246910f21a6164422b91e30c6a432410793bf0efe1f5411e82b70526439415c82af21b9103e14990e486e3019c7418487091643ea18bc5cb0aa10a9638287010b01098e28d853c84270b54157410b85d6541205fc45f04d5027e3c484232ab1005e166823f0222084c1528317017e122426a815d00d2005c75f8ef71dfa29a403e809f05263bb204fc06902ba3afc0dc80d9004a027c09a88270f5a0bb43e58ef103ce06040c1954b1d55027e034815d1d7e157477d809f05da0bbc77887591dfd027e0dc80d900d201742cd934903d60d8c1fb83f9121a3bc200bc23f059a044410982a5062e02fc0ae80d900ba042c2c880171d9a58741b8807d0846478c14984651d7a3b0c024820f05d651da00bc2a5021608fc166811104260c5c05f84fd0b8e132c3008335002e027c03e8079081e3ad204fc1b909aa0174a0b4017859a08fc06c811104260a9418b80bf09aa1224085858b0b2a1644230845d0372180402e809f09361ecc3e888a503ce098c00b810502060eb44ab449b859a180426a8edc88c306e4300805d1192292c230813482170b3411f811104260a9418b80bf091213540ae80d900ba042c2a985870b1a0dc40dc8a69026a232c53a84618f5a581441387cb05d607ac206c7750e8d0dc626a80d900ba3b34b0e807d0846478c1498ebd1d86012410782eb002e209c41681c50386555c7688ec70eb23b52085c2cd047e044410982a5062e02fc26a815d01b2042c766961d00fa10341b881c50aba209c1758e88881b0a94088815d042608fc1668317017e587451d846514d61ccc4b2410b847e0b340888213054a0c5c05f8a69147611942b082cd047e044410982a5062e02fc2448a692bfe29d43a088bb103622c44028a6b119606e426a805d0216505c17582f913d23c743358964821708fc166811104260a9418b80bf14d2232c0dc84d501b20174188810b081a10960f38edd0fa1103617882f703060f0c4d9410b837213542cd934903d60d9c1fd40bf82ba00a400c810b08ae14e42c88587081a152c2128f511d9e06e421184db00fa036405f8f1905260a347ac8ee70cba0124107955926961e8417b810d0ede3cd205fc1b90846136c03e80bf01760174175861508c2157441b849b1ead10960ae810b0052006422b85910b0e)) (q (ReplayFast.packedGroup 6 0x3f56a3784809fa715042ff87608a6314c438a4b45968a1b0c6024fcda5b616827e3c5c329c93f1635695ae9f8710f432a4fc189fa17443024fbf87464c5a40fc763103e111a7dec5a11f7317443af4fb78d8e1bba7d9c7251f653ed62e895c09f674c6c1314fb1a58a1d127d7c6ab04aa19527d6c44b0ca53eae392872118b13ea62e78021012a114c74c4f379e6e358a7d3c3370e4a0daa7a3cf471a7d3e8e6ad851b1a693e8650580170d8624727cfc51309953e7627984f51dbd3e5e08f85509f2b0a440af4f93816617fa7c8c08100fe06c27c7c7250e46310a74cce99099913a627484b09f1b0bf41574f8b8e7609ec31486a10d0d3e1628b86fd1f093e2634586871f0f13e423c4f85a5fa15427c1c7210e4a31fa7c0ce9b06ad3d76027809a9eb71b145c24a7183c629c27abd3a50e893d5631682450ca12a3e3a28231151d37f63148dfc9ea71b1c7a8c6231e513d3e2c38d50866b1cec19a47758eea1d0a7a5c43b09613d1e3618b9c9de70c447794f459d7e2bfa6a3c5191a8d3d062e793149e7f110c29e4f3d80b2115a79cc33711464c2279bc6c317613cd6064809a9e671c0438186849e5f15747bc4f2dab121512794c4650d2e3ca278ec6911e393ca67948744910b22144574f29916e22243304f0d8d823c32792c3370e521dca78fc6c5169d3c7619886f09e371b0c5bd4a5d8caa19442298a5c9e330f549834b97972e3c643628d389e331b0c5cbcb970d822e6a78bc6ab0de12aa655486c316213c5661a86c316a13c4e39d83909e23187411886509cab146472a92e69d7b18a439d8ebc95632ac455ac6c115692ac65588b369e1f1b145e0423984723aa67549278956b1b1455a4f0d8d862e02785c6c115631b0c5584f07810e064277fc32f0ddd3bf6287861a9df71b0c5dd4ef99d7e3bde7708ef5969e1b146174ef383ba1002776c50f0dd13ba619893f49dcf1cc43578ee5874a1d2a770c6c10d862d2a76fc72d0eb52d1e5a386c3181d3b7634894b09dab08e4769c33706a110e621c95d29da31aa43744ecf84622762766c3111d9713f43784ec98d5e1bc275cc3371d713b1e18882dc9d871a4cade4ebf820e395a75ec27b0d15395eac58e569d77041cac58ea09d7308c41a8443b887610b475bc6ab0c9d276631489d89d6b1cdc3af4eb1a5f2150a755c51b0fc53aa619b939a9d4f5314a6486769d4b1b044b64a47820e291a751c7350e293a8654787449d3f046401b4e9ba6161d1a74cc4b10a16133a74bc60725861d0274ac03309613a4e0f1955c9377172c22889ba9d23078c747c3d72a75283e00b8a0e9397005c4e54a0b802e282a746c16129793a2e28d8e8981320f44448c8910e8d39fe73f8d3e9d07537440a4e81a76a1d1273fc6c11a7539e63608d5e9cef0c9417241ed83da031a379c6f30e8139d621d84b09123173c45888b910a221ec44847e38c461c843f14e6d89ea0c247364e718ebe1cdc5ea4e6f845a087c3284e6d856a00d42584e6b866e506c9734e6983060ff2733c1d101de05e2731c2310ca5395e3a288ab91621fdc42888aa9cab561c29f4e53a7361d1a6fec6a10c9d35eeaea84b0952b1ab44ab4a8f93be22c253dc5330e2929d6a7b840094e310049d5874293d314644f44a6b8d82334a534c6c119e129563808752936714644d94a4ba6361512522c027017a0ad251dd4bd25d24e5a514c3390c461dca50bc443258127a608389b293b31a8432849b38e464c72290c52124f1268e229825b0ca5267e0e480c693170ca437749838d2e35924b8c061269d25961cf838a92b7005c4a94957849e19524a1c24f0ca124d600b88e29253005c4f8491783c6062a486c6c119ad241e05880af056a00c40bb48fd8e5a1d7a47bc0e9025923ce355865091cf072410548cf86460b92466cd2f0d8234ca465cc250d8230a2464c6ab0ca922ae97c853e914f30c43608c34914b1b045fa48958b92523a21bc575086d20eeaca8fb49067018caa644298e4610a2207c4fd081d20960228a168fdf123473f47e7860255223ebc04329211f5626d88aa8f9f0194453421b89a6086a3d2c1d506f102fe06580be8f1f010c52a47818b9e3d6a3bcc3c729dd1dde18695288edf073ca26476580c2229237fc3cd2b411ac608e94fc8d4f19dc4db468d8cbe12e233bc07900f652f2335c4fb0612031a318c4f70ade52622cdc77724f91586353960c8ab70facaef454b8f32000400795388a831cd43ae44c58e260e42261c2b926f512e6a458764893717cca75445d80aa04b2214c5190acd103e2458dd687633004683810716190dc601d93e0869f083c17b8268868314a42da43358e2a10bc166c631006d08fe21594328437108425142138cda579a0f4c225259104461d8874a8217087413f40bf859e027e029809a8113187c34987e280bb197caf7401780ce005c08882cd0112017404f815d1d1d027e243833509161d4c033809f02ba42ea04fc06702ba12fc85b405d8112005c08882cd047e02fc01e84870916123419a810b0ea6019c034805d0b82268c04f84bf096a433c87f8f8b214643e4149807709b61a34870409f8b9601a4033837121a6443c7c890a90972478c03b8a5501b6443404f90c88217042c26284c306e1042e24383350ea502fe11f801700ce042c7298189008601dc0348e9303ba022405f8111059a) (q (ReplayFast.packedGroup 6 0xa84763518d8e360f44a38518b8ade4aa28c4c0fb124942c61e483eb297140ce8198036a1231b5c34e90b10dd13b9627d90908e631cc477251878e6a17f43af4335a05e0cd28c2c33b06a5460e1fc82ed26b145ae8b593bea2ef44f41f595df0832080c84b50df8e36437a7cdd2c10a324b5a230d17708c23e6a8c0c5cd0aa145fe1cc945ca2fb020c1848f82a2ef06247cd468d89c61a328bac309056945ce275847e8ef749cc1eb877a9f4b423c3af4f9b9f4a060c7cd4461830e4462022c045058611844125171807e01ba231c06508c621f28b7c0df026945b6ab082aea2d74f0c18951698846136c2355167867e0f028b2c1d502ed3e6603d80791f314586325914aa2bf18a434f8650a2bb13c42198480a2b752a42359159801e00549a546d18d861b421b7c06100c60dba8abc3c906420b728aac7ad0ed2147c825515387920ecc9c84361824a0d822cdc59b2581454636b8684a29f07e41e58ff6a29b134c281514b80b2097a1dcc3b90d2258328a4c3af04a6517c3284431875a10c28a2d031006e04541ad443184a63d54949865106ba10c402b8115006d450e43b840122833b34305513f854250d289ec1f107d2106289dc32f0d561baa11bc237272d0e5e1cb92fea2630f24a65512b80b24132894c59d2249449e17584b8a243072404080d126a106960d29474a23b017c991511b8cea4a3a88ac03d01b6060c0b7907300dd444e0418305018d444626d842308d1443e06d81b702dd10162028752a21b0714a1550fba1f620521a0c5bf0681442e7dc8606a2130f2c38d9470a20f56349d0510587aa3ee2881c5d10c0d44069d2927ca1ff1c8c7f050fd87460e2a87dc80521e543e60b393aea1ef041c97350f58b864b2a879c3390781158e28c8562a1e307949c2806ea1db121c92f50eb86420a52874c73500d6019c29790e893ff005c4ff50e98be61602872c2311f01438e034806707231c443848390a1c30ce43b950df8b7e1d4a86ec33f07ae0daa86dc3290dd5155e2ab8652a1b3143ca4b50d786124356ab082b4a1a713549a650d185de0c62807c099201d40561e790148c730f1c31c50098b864022867c0612691432e0db92eea193134c92350c78372412a862c4912187010403750bf8fc21e0c9f8800504d542f69a6848b2562227c00980032a71271603c89c494eb29d49d0508d8b7a423285dc72d0eb60c3c47e50b9879a53c285bc23105420b7a85ac6e50ec142c6ae086d710021a74a2486eaa15b3fbc40049998a1e2662852c107274142661e6875293332664852938d18ce426430d85e70b2216546378c5b1902147439190ad26114266852938d18ce16f4637851d0b8a316c62790ad11621654306909919014296852859519014296852945718ce164462d8c4f0a3242b445886d7262631fa856c99910a2219c2e3861b0ba2179c63782630b3e10f424e84c6a15317bc30d50a593321d642e3861aa1334c4cae08c7e9f0703449c44ec9a5a64e824ccc611213207744ce89990eb61d7ca3195c1061e0f540e687e72146031c62480d11f063b246404f839f06530a851c209211d426684c872d1902081c624871f03ba3a0418890a30ec2184c37750a3933a26640f98205212d42663968c81040e31243998c7f03ba0f5484c509ba9821d0a84cd4c12626313a84bc6db296d425636e8760a12712b42d9509186065512847c3ef07da031a846c5e70c35249e3148926a1170f4404c824f1ced422603f80850999421e04080850b714216a719467098d420e1c78283072940ce8179032a1031c2c38680f8a0ff114c7d7507d8e7609ec7c4507b8c5611343275079854650d283bc4551f5d41d63888709071d41ce3db877ea0e319fc38a506d8e761a2a835cea9130941a631682470ca1419e9d490670d0d39be73782b4a0cf1b6415a506583924c82831c13f01f114c639e8530a0c30b8c172831b0569417e27e926ca0bb0ae41fd505b889a14ac2a84a7b8e7229ea41dc83b23ee3f2c161919ea09b02148265059879e04740fb81b2a01305d480450578a5e56ea82ac0470115414610f82b2a09f074c990504d885a00da825c0d902691fe63fc8350a093146c164504789ee11ea821c55d138941061a195ba9a8f519caf386ec9a4b34946a38d2ca07b05cc2da503b81e61c5281ac489092a3c8a819c73d14f540c61a28347006d40be1a4834b006d40a60319050a04f56b41af8345006d409639e853306961c52810c73d262d243e04c890ea03705141c55015823a0d82809d4d30b2d152e032854a8297052ca5f501181d603b438a41ed83ee07b20d7c1af02b206c2807c5cf0999402e19c83371875402629b85b4895712ac9505007899612aea4b84ab254d0dc61618370a00b10ac23e463987524cb2310c6210c71400e7fc8358a00317b43b041ff8b9207fc3ad4d258a36147469245118a2214240634fff863e106a166c62f059918e639286389ffb11242a845658aca22ba7fcc24304a200da7fbc3b326593efe39e8fbe9feb146c3118f389fe71b0c67d4ff197761b0c6b84fef8dae570437594490dd13fb640e87889fd71b143608bc08c730cdc3b982c90c7222bc1a886430e813ce63928f389f9b3f343fa4fe9866e1cac4494fe78886098a7f2c4f30bfd3f7e27a843909613f7603594109fb30ebcb064fd78ba6181a741c5191d05) (ReplayFast.packedGroup 6 0x204436786bb1eea054c95e46cf8cb60bac36741ed85d6018c9a5935f041a085c15b82ad1ed1054e0da815309fa3974a9a8f63036e06f40f64e5d89e201ac32d951b1ed240dc99e877d09663dc49ca8e5082a7196c05281b51eee1b447b9806b09e24af47758f6f02a6546c7b490371cba1f92775c1c7038207b67bc85b11ec1054e7bb86d11ee613c403583110d2209840f68f61036e06fc7b18f5f02a60a720f6c5b11ef207140de8f5f1ec603bcaa580b1017207b2771cf770cae0bac76d80b9062201c426a84d909ae3dcc7be8f7900d63b5c7b180d525463dbc7398f5f0afe4aa276dc001001a51aa76bc65700d61a043368f671ef60bac05c86d927fa3ddc72884951d663af68c58f749d6701f426980709cfb1df49e04897836a1d647b781c103863d847af85b102fd222e72c8f5e8da30bbc73e83150cb2135444588970da1222e1778e7d062a1964244888b0d8a1a6a73ec65905de13543f688350da9397e7b582ef09161a347b38e5f1ccb0a0c7b64e5f891613547b2803f2a49397642585029cb70a2c7b64e5982ae3db26ebc65f083e138c2384a99952243ca549c3d10559023e1e8808f03651e6e06390970f36518a537c331053d299e19291be8afb15d42b687148af315e42be931e94c33364582810717f529662e1903c9467173c2634a2dabd64532508c905145e041c4bc47d982ae361a3d3c7a70fb12836272887c9413013c0964a0580ae04b23bdc77b05c52806029919493fb46b424489f5892a36324f6c42d08ad278e17a951c937b004c23449b98916120c7a1491f806a115a1dcc1e3262102e61dc89a101721a4448f86972af61a2e31486d72b821ccc3458684923f247c3618a0c92731b043628940921704a44de43b981720ee434c86c114190ee61dc807f010624e44b789e3064a561416f83d1046223ec4dc816726fe0f54400890a927324e44f1c9330d862a124dec3cf0b9a3e42485c0b91216281434b8a7e877326f404080850b8216dc2e8949b0a5e145cac180b900fe00bc34888d51cfa50cc4f689e30d2e27d41dc8a0093db1c3c385915093c728b41dc8a6e937b02e434889bd14b229844fe869714be18a44a1957e937b02e434c89fc93430c948ee4995a4f24b64939497f872e567a49cc07f010655da493c5cb089e42223bdc01b005a1dea485c0b90d321a4c504477b864a097a1d7c08500fe132a05cc77b075e02e401795c108f51dee3bd83af005e006c016802b2bd11dee1d791d90d1718c46fe43b9810a01fc265908909fa10f497643af87720ebc7738399068642e4ab843af87721a2c1d680b707720ebc016827f0d220a6c129824b12151a2e3488fd8875f0ee4348868b075e568a345c65707721a2c03f80830d2227243bd89a10dae1a2441d89270046251c8ed89ed07ae2a7c1518fcb007602140419205292a480a493c07f0106092c85c828705bd20ee38687110d091dee1cc83432172249c48543b98ef60ee4348883b064a4774546893915321a54508493984f60e8c14e483b877220ec4a3490ba5f6251a41dc3b9293d1dee1dc91b313da20ec4e489a1064a251cac883110ef520ee1dc91b30d2224e4378875112fe26844f680b7016a021403f802b0036020c04089c907ea0f5c41d82df07a208c4485937f02ce299cac185b7146604b43b781072ace408a41dc3d712fe251c41d82311da62a7c3fa82a326fa49ca49cc3b9236627b44d0897f016e02d4ac2894713920fd41eb883b04623b4c3fa8a9f26fa41e248dc691091a375a345c91b1dce47644de91dd1272246c0418a9f1532251c34589c905460e8c4ca468ba3b226f48ee8947153e27241518e5905061a2a4dec91b1dce0c94ab84995a36a19748fd4939923647643488ebc923747643488ef1123627641408e5c92373bc405b807f010600b413f8e5f2366476c732828d1272396c4ca89bd057e244c48c8eb3123526f6771865d1dad2656784865d1dd524e68ed8083137a26544f18a9312720a8c1eb8f049ccb02dc016827f0d22583454c8eef0cba3c8a72fc3251de1396e732865d1cb5397639995fa9cb301fc0418e5d1db6396415c8e5e9db70aec15f8eda9de3477c8ec4eb39d660f5c32e8ef09d67020c0408f091e623aca14cc299208a09fa8efc6912c36477a41dc07f010620ea8efca9f2b02477603f80832b35476e05b80b500460fd2781cf650c863dc2780c18503cd3b662a684568d17020c781438d8e7609ec34587110719397672e8ed905863c02798c3bb1e6147661dc8a9f0d822a328ebd4e328ce132a1a6c03500660d328eac27b064a1a941d18296a3a7092c80a51c18b96113c2ab4a45948a4fb229ac0330a6a4596a4d91650b65179625685e50b65091e3168247152d46fe1e6824b05b946f62f99414867b0cf407e8352a35b36548d68e4aa373122c6f951b7810601fc1708022a36755e401151b18e2e1c6c8d7c2070b2d46b62458e3e91a303640e281349103220446886fb0c8d46ae2d8929c8433083c10c835084db083c13651a98e4a4d5476951a7a60a44428d2c20f05d609aa682cd05020e2c2a8d0c2911b0d467e9b1808a9fef081c7fb519da12e4e3284dc725213546662fd9462a32f1d3438c871b003600bc03f956f08ae3a628cac7190e364f3a8c9c6dd0dd5464618e82770539463e19c82a307893b1e1eb927307f6)))) (q (q (ReplayFast.packedGroup 6 0x6d472e8f730cba12348ad82f71ede109c910d333278139769108f7500fa0c4c7b3921f1ef217740da8e5d1efa488c9ca93bf27e23dc47b280052522195c9a595f305e23dac912c2cb1ed1488e1898f6700c606d43be954f05d61b947b5522188660c4c7b380c301823664a7192a9256a195c2598f710082124c037877d267a40dc7b492bd0a5e43522eed21f1ef213747ba85dd09263bc22eed21f1ef213847b985dd0efa13747ba806f00823bc290fc3131ece06d40ec81db1ebe1a6e2b58f6e8bbb4cf405383131ece177432b903704d63da410680c1056917763d483131ece06d434d8f6f0bba3de40ec856b1ebd1a6e0e681d703a6076c7b18f5f2a2e3de444f84dd0aa645747ba45dd89ba1206a718f74862748340608f6d050639447b2922b0f0a1fcc2408f6f06263d7c0e58f6309864dec7b482b725050c4e7b684811ede0bb4728922b0f0a1fcc9118f792706017c91282831eca48dc3da87a90d36487c7be8f6303921774a8b83130f460ae47b9927f1ed1120691b87a9244a06d40eb81d3084e3d7ca8b8f730d3604d47be84810eed17760da81cb039207349108f5f1ec2545c7b783dd07ae04d403c81710bba4daa213c1b503ae074c0ed8f5f2a2e109c7bc52378efa3944915d22b1ef648c6142921ca457489406180c1272a4f049df8f71091a3d947b9810b0d0252647be85770d363d7a912ce65244a3d92910c1cb03924882912ce51007e0d8c9f8877d0f52489c7b6837b1ebe4ef4912522783ae074c910d2211ebd488e0ed81cf24453af627184e509be3dcc75e8f789e071574237469b8d363c0a912cf610392488e90f8f629e0739447b782fb243e3d8c0e481cf1ec23de42728f02a41b485c7b5488d9cb63dea34dc1db1ef213940e98f6100f206d40618e51111a0bbc34d920ca4434cfc7b0516b9ca23dbc1fc82ed1cca3d948b582b705724a0c7b4521f9ca23dbc90b8f6b115a1fc47329383243b4efc7b25217850e3db2781c079036a485c9dd488da08648747b9469b818602bc06080bb1ca20bd417d82ef1ed23dbc7b582252b62075c0e981db1ec63d7c7b095171ef20a047b2803f27e24ef43be878506c61ea4446827f113e1e8c32b85531ee652647b88f0309261a6a90ec079138a4eec2a980411e5f52647b84e5d80be0be432d8a4fa6960e4e43e8005149d054e03580b9018e546c173830b06023da47b38f6b00f6085c1c9826b2be61f940a98811092a50fc7bb86bb1cba3dd22bcc2f909a21b52240c2251ed208747b2802d004e120434085791e5e3dca240c553006a12048fb8f72890313e4240422785ea3df41748f6b0af2089a90cc48d014e0b9c03480b90846486432b927104fe042c7b480311eca0ba401f8f6b00de1df441184690aa6486c7af855d044e4a8c7bc521b83ae053290cd495242f00fc8f6521585da0bec7b58f7d01a613bc9f55213826606e40ae8f62a4230e8c7b6520d9ef6482e1448f6aa4133dac903c2931ed94816249920388f610ac7b843938172197432d8f7328263df2138cf7d09b2195c17380c50aa60e4c7af8061038600447b383051ed24f74aad4011838601841b3920326d64e043ef801104e1480e005800d2c1111d61858f091ecd0e4e23a8392a3ff01ec10b95f2a3f715bc7bc51f9837206ec33fcf5f07063dba2bcce510d023dcc3378f7b007e1234037877d0f0a15e43f98f6b0afb0ba41c7457981a63ddc2bc84d509b23dcc3408f7c8af3033c7b180d31eee02bc01f865700f636642bc8f732a62154c2be82f305ea3dbc7be86790cfe15fc7af91f78aba40ee3ac8f789fab18040f5457f87060534078903a8afb017c45e887d1ebe06dc0dd8f611ede0e0ca814579819e3d8c0698f77016600fc02f807b0d0219d47be8f7b05ea125445e887d00de3d7c0de857f0cae08c43be8785267a22341c28f670cea3dec24a869b29323c0a1c2c21105e209aa114d33100dd089e728803f019e3d8c0698f77016206e48fb8f67044e134c26a85791eea3dcc13f915d06c6154cafb93f0844f39440698f77019e3d8c8fb8f67037200fc03d80b3016236641148f73044e09fc1b193f1117a1df417987a91ede04e41bf83850aa63f52114c0cf1ec639440dc807b00be034c7bb848b217a15748b88f790efa4e0c43e91e505ea47cc7b742279ca2034c7bb80cf1ec647dc7b38227045200d40598d990afa12022bccd9909a6135426b8f751ee63de42bc915ca3ef01ec0dc82f1117a15ac26b84d91ede3de48f9c7591ef947c617482b927ca45aa81ec5530aba40f28dfc1bd1ec646fc728457f8afe3de28f7c4d7252947b67b682831ec947ae008826aa3d306040bb51e783760bb443e51e580f60bcc9b551e3814a135426984d709b23dcc7ba8f791efa02148ae8ee51dae3daa8f0c2eb05e23dac9f78f68885f10bca8751df80d236649df93f11eca00e410e8041006e10bc7b851dd9eda0dec7af51d987063d9a8dfd039007e01bc3be88231cbe3df427d84f51ef23dd4888855d232b05547af5151aa6a394481c9170a0f300fca4a503d829a3d7a797d2a31e5d40e62458e50871f0ae418a414182820e3a811c3751ed93f2e9548f729f2301ec81c4f439ed23cc6a7d8f609e4709bc9a2933d0002293a784ce511e0b0be4245868c9de312cc7b84eeb8dc23dea367c5b12579054e32d90370fca) (ReplayFast.packedGroup 6 0x184342879f10ea07b47b3866f1eda0d9c7b783630a660e4c7be87591ef204ec7b98e591ebe15740df80711b32178c2f0859d1eea0fd420484031ec61d4c30184b51eed1a1672c8f5f03da3d9c33783671ede0e4c7be813b10763dca337cf6b0a6607b47b3813b1ee639647af8025005601c433784d109aa031ca9a8e51113a3d8a337cf6b0cde3dbc1c98f7d1cb23d7c0df807902763dcc07980d723ee4e02337c53303da3d9c342813b1ee639647af8025005601c426884d5018e54d47288e731ec514ce1c98f7d03da3d9c72c8f5f037e04ec7b980f301ae00cc062830f06123dbc7b4836707761ee4342817109b616642588f74872704ec7b984e303da3d9c72c8f5f037e01e403080f327464cac02e83931ca107b60f685331cb23d7c0df807902763dcc079866f1efa3db41458f7b1ca219649b4473989da183c2ff466f80f239647af81bf01e601840f6853301524ac406b8031061a09fc1b181328a6704ec7b98e591ebe0094015803100e2134427184e109aa3df47bc8f77061a3e0c9ff827f018e485472841ed82c2396409d85331cb607b2299c5331cb23d7c0df807902763dcc03080f30cde3dec39c877d10fa20ee270903a8f3b3c0c81d45338a662232342ce591ebe01e40df80d701e6433a299c16102763dcc72c8025005601c434881ed061a14cc26884d5018e3ddca9a80d31ec645ac7b545338cae39647af81bf00f204ec7b980f326d239420f6d08110761a1438780f8827739647af8061244e3664299813b1ece07b47b081bf01e601e43408f7d0cae1e720f6c0f501ee19ea09dce591ebe00cc09d81c51ef213dca16413b9cb23d7c09d83671ede03cc2998657244e48ac1b180711eda07b4a288f6a83db03cc91385330cae3e447b48e591ebe04ec1b38f6f06c607b450f807907ee3cc250fc1ed0632003450f87f0a4570c1c7c88f68a44f394405284d10a66195c72c8f5f01e6035c01984790aa604d495890bf1ece1a0475e8f7ca4430d9c90fc7591edd14ce019853308f547be07992711ed201ec88e45339cb23d7c07980d709a213dc2788f791eea071403e88270066154c23e413b827613dc7bc8e591ebe13440e280d701e613c47ba807d219d04ee728803308f214cc2a9847b1cb23d7c06b856f1ef2071409d92b10cae39647af80f31b3242fc7b3867b0d0203d47be8f6109ca271288dd11b1ef5456e037800504d1435e90b8f668f731ee43ef821720f30d9c13446839ec206dc0aa8f628cf719ec3418714a0e30a147b247399ca212349e043899ee609fc140865705123d9472890791ef503ce39c80f31efa0bbc9064331871204ea079c73905ce035c018833109de13e427d84f51eee3dcc7bc8f7520e209fc1b1903901e63d7c2ae910d07134acc88840f380621ce4173907104fe3664079838907063dbc86b915aa0e31b7c198c2e7004a00ac0188071018e0ad47b482e906623daa33cc67920e147862a994991ee51ce67b382f11ed20b9c01882b48af70be47be807109de47822bcc1bd23dd0e1632d82f904d61f94408857884eb195c01880711b3209d47af814d0af61ce4ab092ab263e3da47b28f671ca2489c1c242758cae487c13a8f66a43f487c10682f9244201ec7b4821f1eca39441359227a67a488e3be93bea4430be426c820d2695487e0168027038a06e40e18f791ec63dbc27b87e6a3b3018403191d91ebd487626c84e309be3ddc7b98f75010a228290acf6303720d8c0558f6b00e203547b683751ede48541fc83e3101a4e0c141921c80db06e406b80032a2e47a4036515b85e63da272ec1c300c21df4005887d05ee0bb49068f66941b195c340889b1ee522d601f85dd85023d92213c4d905f64daa189c8b51ef1075e1819388839f01eca0140719ca201c42138f77039e3dcc1898f670186124424a8f711ef64a3ca4c86310cae19b42a985771ef23df47af85dd05f200444e28f6f03a63d82038c4271eee01c426b8f79243e3942038ce5100e23d8c2138f77243e3de40e4d3c10f0e212c45a407183ae0c4c7b381b5039207347288f611ede01e417b807083af394432b81cf1ee606d40618a0d08f6538c2158f751ee201f40eb4a0d86263d9c17b82671ede488491341d7808244720e7c4271eee073c7af81cb1ec607447b08079036a0c4c7b3806303ae3dbc17b81d91ef2394424591ee9153120ca2341cf884e3ddc26a83131ece06d40e7855d1ef2076c0ea8f6f1ec2545c17b836700f2433a0e7c4271eee073c7b184d5217a39420e7c4271eee13541898f670392073c0e68f611ef23dbc2ae88a8884f109c72845dd89c239747b9442786263d9c03181b5084e3dec5068f6f039a075c0e981db1ec63d7c7b095171ef201e48ad8f731cba1774958889f1eda154c149823f1ed63dc4175920980824d0a2eec4271ef628347b781db1ef2074c8ad8f731cba3d8403c83131ece018c0da8783277e3d942ee80a89cbb139426e8f7d1cba3dd22eec3131ece0bac2ee515b941a3dbc0e98f6100f2076c7bc81d71ebe545c2138f7b06263d9c0da84e10aba1e8c81492b11ed61e0c9df915a941b109c7bd8a0d241139762198212941b39747af81cb1ec607447b0807903b23de42138f7b06263d9c17b8063036a1b844568f7d141a1fb28adc28f1ec939761898f67036a15aa2eec28f1ed5109e2ee83131ece)) (q (ReplayFast.packedGroup 6 0x3da4165820f1ec912e624684b8826302e4728807102620c0c7bb80c709f213d47b98f7527aa20ac9959495007e3d941408f67206e4892234cf731ece0bac03284d101ae01c47848f7d09ea13ec7ba8f7900fa108c81c8673274621f49b5932b0efa4d9c234903d06c61a12339c1bd038a46547b1466f837a3d8a0e7c3111efa13ec7bc806509a208741128f651ed20ba48df81ce8cd33dac27c84f11efa3dd4334821d044a3d94a978f688cd313c47ba84f71ef213e47be827f0afe39441bdc49506f515fe0e281c70cfd0dee02f807d05de13443ca406d8c6201b42b78f7122ba01045168f7480db12547bd86752a0101768fc81dd06c63dac06b807120463dbc1fc805d1eda0dec1be83731ebe477c036956280bb3dbc7b480811ec20eec4d383a30831005699e882300ba0054a83454b89fa0bac02f86571d663b6c7ba887d1dc613647bd866d1ef914ce215821288d7481c7bd44099ec6100e0ae8f6c87134e1c20183891ed1100e26f920b044a020c03e80d70622100c1429271070647647af887d037e3d84aa582ad15260b92201c30b00d2208c03e80711b32195c33a86690ce63dcc032842308e221f423585530afe3d7c3e781b91ef23d8c81c93fd1eed0e2635d920b2a1241c20f6c07100d2444c7b4877d106a02e4063830d1efa075e26f89e2827706f4aa7413181a6075a079ce5101e6487c052806901ef15ac7b340f381ee01c4079830327fd03de06b802d003600bc04280b91eea3dec26d8f730cda57a2079cf631ca23dac07b8f670eb23944079916a81ef39cc90f40f3861a0c3c7b38e731edd035e019813b1ee607b47b080d709a2138426d854b1ef1035e72c8f5f01e6035c012802b00e210247bc8131071203dc7be853309f6031c20195350c2a3d8a201c13b1ee640e4728840308eb20b43c393c0880704ec7b9903901ee3df42048f791ca239647af80f300c204c41c485330f32444444b8f7481ef04ec7b980f71ece197c2048f79071204c472c8f5f01e60094015839303723d8c9fe8e511e0a3dda1c4c13101ee3d9c09d8f731cb23d7c07983891efa197c0088f6f060e3da423a90371eee1f9441695571bae19ba1c4c13101ee3d9c72c8f5f01e6035c18783091ede3da40e1836727f104c609d8f731cb23d7c2a980f71ece10247bc81ed1ec2035c012802b071206e40e181311ec63dbc30887591ca220ec7be8f750cbe108c20193fd1eee226c41492b124263db2201c6110162031494e83ed02ea239a1c4c4031cb23d7c1c483630cf23dbc09d8f7300c203cc9b593830f7203dc7b381ed1ec239647af806101e600c47c8934b1ed2083c15694fb1eca0b2c15b83f7264a3daa3dcc465278239421c4ce591ebe03cc06b83890a66433a33cc13b1ee639647af80f71ece01840798367071214cc9b593830fbe19e42328685a2b6394233cc0f301ee4d147b3440388123de40f68f61006601f47ba84f308050e262048f7903da3d8401980c5071201f42a5cf75080716c4258438981ee3d9c72c8f5f00c203cc9b587df07123df418493271ed10e2609d8f7301e6197c13740f788123de407b83051ed20c347be807b01e60bfc7b58e591ebe01841858f6f03861e7c41f840310fa1f1c06280d700e20e247b183f9104e070c2a98fd50bfd100e0f68f6102763dcc2cc85b10faa3dd21c4c0f7060a3da403d80f31cb23d7c030830b1ede070c3cf883f061a3df406284091ef207b47b0813b1ee60e242a9861110764a747ba85990fa90e2607b8e591ebe0c2c7b781c3060a3da403d840281ef10247bc81ed1ec203dc07a8e591ebe03cc06b80311b320e242a58f7d0cf214cc13f83632702070c90f454b8a96394409d8f73242e397a1c4ce5102763dcc72c8f5f0aa6152c2048f7903da3d8407980d700621ee434281b903863d8c7b7861110763dd43ac84091ef207b47b080f701ea00c46cc87570e2a0e24908827e87133df409d8f730a9600c43348f7b20461b441c48f6a907713cc8d547b982763dcc24584091ef207b47b0807100fa00047ba806f09e616c43c385ff10961804280468580c2433c3cf93bb06c620b4003827f0cae226a2a5c4091ef207b47b0813b1ee639647af806101e6009401580711eee4ff42768f63037239442a585530c1e17fc2cc85b11eea01f42118797106e128a2a5c13b1ee639647af80f301ae209c2a5807d090e19be7788f74881307b47b085d10cde1a141b1803108123d9c185827f1b3203dc07a86792b7d1a162048f671cb23d7c0e2813b1ee6157407980d7270201ec9d48f688cdf3dbc09d8f7301ae39647af866f221a1eb42048f67038a157403080f3270247947b483050a6519be2048f671cb23d7c0e2813b1ee6157407983631eda0a0c3378e511eca00fc037878723de447441686571fb519be1458f7b091a3942299c03100f60ad47b4440381e6100a25ac65f0725102672c8f5f038a04ec7b9855d01e600c41c9865f1efa102403d91751ed1102672c8f5f01e6071409d8f730aba100e06b8826872752a48ac847083db100c1c98f7d03da3d9c72c8f5f037e01e409d8f7301e6035c012802b00e20c0c20480c701a63ddc26a9043219e48847bc440987263df472c8f5f037e01e409d8f7300c203cc26884f509f613bc3cf8f751ef23ddc41684230aba40e423444039cb23d7c0df80f300f2) (q (ReplayFast.packedGroup 6 0x6660038f73085606647b4808300223ddc0038f7300d6005403881cf08f6546c06384791ede0c2413841cf800e3dcc2788f7500fa073c23e865703d9073e00a80b71ece0bac728805f00e6001c7b984f11eea01f49af82b7018a06647b48d990ada15d48b6419980223ddc03980071ee6005405b8f6705d6394402f807b1f22556c9b5865710e64e0c8628f710856538caf38f752a3a3df2008c073000e3dcc0358015016e3d9c1758e5100be01c427580111dd602e406383091ed201ec0cc936b1f224e0c32b939525223dc20ccc011000e3dcc03584eb00e23bac05c80c7061e073c7b74011800e3dcc728826d0cae4a447b880412876001c7b984eb04da195c23d841d00223dd47be807100d608a40cc951b1ed21aec03984a484eb06e47b1426d80223dd47be80071ee613ac038806b04520664a8d8f690d7602dc7b38073002a0bac3b5422980223dd403e81ed002a02dc7b382eb00223dd403e8e5100be01cc0038f730cae4a449048f7083db01cc00a80b71ece0bac728805f149d06667b781c3038e3d7c7bc8801287900460038f7329c6195c05b80071ee600540cc8f6f00e63d9c17592a90aa600442bb8f5e8333001c7b9843309d601cc0358015016e3d9c038951b1ed250cca71865723fe15dc8c58f5f038a3de2039c0071ee601ac0388ebd1efa01cc7bc84d709ba3ddc7ba93530db2538a039cebd1efa39647af80a5000e3dcc00a86310ade3dc40398f7701e63b5caa040739ca2010405280071ee6005405b8f6709a612440378f750efa152c8ae4007800e029472c8198800f035c038800700e60d8c0f68f5f029a15cc0aa866f1ef107b600381b9081101ce05b8f6700e63ddc0f68e51002a0bac13787e5102212e477586d51ef9001e05b8f6700e63ddc0f6801505d6394406b80710332001c2a9814d06c63c8a0f6c65f03d9001e0cc80670452136c0038f74845301cc7bb8015016e3d9c1758393096a07b632e8eeb1ef9001e0398f771ca201c49a98007090e3bc2003c0731eee005405b8f6705d639443468f7d1dd60c2432e8f69206e1f9499e882d0efa11b4003806e833301cc7bb8015016e3d9c1758e511ebe3db40cc865703da3df477584b909c23de40ae80f283db066432b8e51002a02dc7b38f5f00e63ddc17580710d1a138c25a80171f2215747b48f7909da546c4004199802a02dc7b382eb1ca2017c0cc8f7d0cbe138c2d38a4e83333d7c0398f77002a02dc7b382eb1ca201c4775865d091a169c89388c1117e3dd47bc80f303323da481b933d0efa07b20ccca0722f901ce22c8015016e3d9c1758e5100e23c14234848b09aa3df41148f6901060c2406380671ebe066446380728333070c0cc8f6e845302dc7b38e51002a3c147be845908d208a47b7830f04da06647af945901021a0a0ccc30f01ae01c46cc81bf038a06e47b08f791ec6020406384990ea606642d4817884db02dc7b3807b09aa3944245801505d601ce02f8072845302dc7b3807b09aa3944245801505d6017c03981cf8386222a05bc015062239440e7830d1efa08a47bb80b71cbe3dca05bce5b039e00541148f77060a3da47288f7b092a09b413c8f6529c602da136c03f00de1e143f9857c8453073c1828f69061a3df400a8e511cb63dec7328f6526f215f435d87f11eea4e0c0f6c4b3272a3dc205bc21d1ca2073c1828f69061a3df406280b700d2035c7ba86bb03da4e547b88059006e10ac7b9848d0cb209e468e41cf80d201c40e78f7726a63dd413682291ee509b60e78f7700d201c427580c7005e02e47bd867528cd08a60e78f7700d2005403882291ef213b488980c71ed202e47758f7d0d7602e47bd8f6926f241c2114c1cf1eee00547288229091a3dec7758f7d0ce60bbc728805f29461df4918422989b601f40e78f7700d2005472882291ef63bac7be82ef04da447401f907084db39440e38f6f071239f2114c0151ca201c405c80c709de3df432c82ef0ce623020e7c069002a0c4472880711cb63dec05c8495018e08a43348f730da23df40e784fb09ea09fc7bc8f7506c615fc8ee855d06624444001882d0f0e083a114ce511ef6005406b807104da3dcc34084f709e211dc7be8f791eea09ec0a6822906f509b632b8e51092a00543688f7d09ea3dd423a93d4845307147af4015802a3daa107c48b00dd005600a846a826312445164015a1ae005405c80710cb619747be8f7306063f7200ace510262019c034806b1ebe3d9c7b9848d04ea08a44c883671ede3db41468f65041e00fc037877d10464cf400a826b1efa029c3ce4229826239440358f73091a01a47b3836304523d941468f6c845309b401f822884eb04c413a806b00d21a4434487592b8109d672880691ece019c7af8e871edd04c60988f7d01721a447288071070a09d47b3868905964fb40638f69060201ec81b8f6f0fbe4cf43be93c11ca2124c7b886311d7a20cc7bc4275870a04c47be80b900e24fac13a8f73050211bc7b2427589a20bfc05c80d700e222842398f770cf200e4956827d04e919e672882ff017201c44508f77092a54921c2c38521ad11be728848d007e134406b8071292a01bc7ba877d09e6208c7bc846f1e06477481e438582623df4728807105f20b2c9f68f69206e4cf43be83851ee6138c25c43859ca24814728806f0082480a165c385042e) (ReplayFast.packedGroup 6 0x4ce3a88414826307547f240f783aa4c82079c6ab0861035e2e18735093617cc8de875f02e656e4a0640b7820e4c3c2a240a7889a11542a7902681471704039c71d213101c61e794cc80db1b0465b405d8b9a3e5a01cc231152d005612b812b06bd0046066809a801f093c4ec400d89ae071c43e400b861e551a003c3c7072d0016029904c8007000c0058f67000a3dbc176920c800b002c7b39217001a0d8c0058f671ca2100c00180a7000e3dac06a82ef05d200147be8f691ee63bac93892190cae3dd4a468ef0801b002c7b38e591ebe39442018003000e035c038800f1ed6035417782e905da00147be8f691ede3dcc7758225091a4f04006877d28023d82007c00b1ece000c72c8f5f000e003c7b482270bb9003e0078f6f00163d9c72c8f5f1ca2100c00380d700e208940068f61116a4ef2007c00b1ece39647af8e510006029c05188b527e21df472e9052801b552c15693210b86023a005cf6d00060bdc7b782f91efa001c056857b1eee0bac7b58e5108063d8c0058f65277e1e1c42582931ef612543ac83128017000c175828d1ed5001600182ed1ede0ba47b482ef1efa0bac7b3902324fd000e00380ad000a00347b980032a6a478c26b91fa80070014008800701aa002c7ba8f63001a3dcc72c8f5f1ca200547b380030efa1ea499e92a929c6154c32b91eb113d002e72c8f5f09be137400540039ec600547b38e591ebe3944008800701aa00140068f7327e2003c0018f71252208fc32b8553217e4ac444f4015a3da39440088f6b002a001c0588071277e1e143f980391ed2130c8f88f6e80731e143f98011016e3daa008c005014a39647af80070162394403880d3243a3ddc7be84d700223de47b387590d35005600280a51cb23d7c7288363002a4cd47b34015800e39440088f772a6a034c7b193a900b900460068f731ca2135c26c8f791efa1a04036400d9cb23d7c00384d509c613847bb953500173df40798f78800b39647af801504ea005472c8f5f038a3de400680051ece002c008803906fe01cc7b980072a6a394472f91f280e7001ca9a8e591ebe07147bc81bf1ec239446cc806d24f619ea01cc007002a39647af81bf1ec200340028f67001600447b580b11ca2035c03880391ed247c48f64039aa9607f4a7d4015801a00147b3800b1cb23d7c728805f268600e40018041007e433c7b88f6506c601ca005ce591ebe001c0588e5101ae01c46cc807b00fa01e404e800100163da47ba8f6127e20894aa5877d055a4c843d485ab0266023c2029424800b00547b580f707ee06ac72893f10262000400240f7801a39647af80071ca203dc00281c503723de47b1953502621e1c42581991ee63c148f94199800e39647af81b91ec654d428180071cb23d7c0dc8f632a6a07147bc8e51092218c47b84131800e39647af81b91ec654d40e28f791ca243149e08f71207218c47b94005802a3dac72c8f5f000e02cc728805f10fa4dac9a190290efa1f7c0028553278209ac232865708fe3dca07bce591ebe394403d8079013a3da47b08791266900560068e591ebe001c72880cf1ec606e499a8f6d06c6101c008807b00f23d0a008ce591ebe001c0678f630372034c7bb80b31ca2017c43e93430efa000c02093c1104e3dc424591e0801b39647af8e511ede070c07b920d1ca239647af8f6f038603dc0088e591ebe3dbc0e18e5100be003443e877d001e3dc400a8039007e3d94039c21d000e02c405680ab1ca2035c13f8657006e41342158f75050a3dcc4608f7a802b39647af8f6f0386394402f800d2685003e7288041002900367b78e591ebe0004006800f1eca00543be933d20f239947b34015a7e23942007c07d1eea002c72c8f5f1ede001c00a8f63001e3d9c1b3834f0fc24cf4958877d2b9e45442a98fca801f001c7b78011002a3d8ca9a80d11ca201ec7b4800f00020c449388f6d05163dec24a806f0efa208c50686ec802b394403c8f610002035c03891e928fd004672c8f5f1ede070c00380ad1ca2035c1b180111ece005403d807d00163da47ba822500e63dc489581311ec9054e308883a826304cc99993be80e70054005800106c639647af81c3000e39440398f6b01a63ddc248956300dd01ce00a80791ec201ec7b4800b06c639647af80071ca2035c03880732a6a3d8c1fc91e9275901ce03987850fe602de18a82b703d101ce8628e50802b0d8c72c8f5f0386394402f887d26d61df43e387ad00e600548628f7080e739647af81c3000e035c0388f772a6a034c7b18f6b267e0fe47b091e903c9005672c8f5f0386394402f800710fa1df405980ad0156035c6cc84fd242e03547b6837306fa00547b2803f22a244747b984952235005610e842e802339647af8f6f038615ac7284007800e3dcc0cc801109ee19cc7bc4011800e3dcc7288015016e3d9c0cc80111ebe070c7b7807300e206fc7b0808100d607147bc92a31efa054c7bd951b1ed20bac0f687850fe60e3c7b682911ec900460e780111eee001c7b98015016e3d9c1758e5101ae01c40a6836303da1df499e826904de001432b915d284e3dd40988f7083db073c0088f77000e3dcc72890c51e5d073e0cc80071ee6073c7af81c523f5073e00385771ee506660088f7700e6001c7b98015016e3d9c1758e5103323dc40208491223a3b6c03e86570901)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3206bc1470d22035caff8c35059630a40b18bf906623064391927d117221ec8a08e80866357fc61a82cb1852051c34880d712ee25e419885d10c0e21e445987450e4219ea198c2cb18521cd40b18bf92bfe30d40a3869101ae57043af8c3307aa1c843a288b9117621ec40d860b1d9a0ffa0a3d5ff186a051c60c8723059630a406b816317f23a5c2e88be72b92058c5fc83d507ae39c20a3d5ff186a051c1ea80d702c619ba0a3c73501ae57fc61a82cb185220043af8c330ba21c8474b40d7980a0b2c6148147181e035c617816317f2078c56695ff186a0cc406b8ef48663110c34c81dd07a253d404c80fb064a1514172885510ae08c444188b90de6191a0a3c0d7185e058c5fc82cb1852078c566918d1e3d035e1658c2902c62fe40a38c0f03c62b3408f8c0501ae30644bb8979212230cc19888af10b61a5422791808d2b0b2c61485170a524c042e98c20828f035c16595ff1425035e34a886710a2058c5fc82cb1852078c566897712f2161c607869b18660cc445c887b0e6a035c610851b04c610f47d486d10ba21d6c35581468da318142cf84fd093a28ca34dc97712f2424234ac97712f222c4198909118650cc6aff8c350e421d120a3c5cf10d6193c38787110d2a0cc44c98091033e03e40a390968d2b173c0d3819d09360cc220bc44f20f6193c387862d230226ec74f431d8d52586a132c8b1100a459a0b1c163185e44ec4bc897702c630bc8488c3304ca3064602954108ca248c61a86970d560ecc91f42658db625e44bb840902c630bc19985131e2d058e4918c3504ca57046198ec31162187cada8bd502c630643918f1f063a11b45f3426592ee25e43628b4f065209940ee913107da0fbc3ac87570d2a1e6a132c5d1059630a44918c3502c6440460c41639e3e1cd48cc897712f209942fe831f0792058c0ee8417211e1d6434ac5131315099639a9199124630d44bb89792b6a57043af8fa517aa30cc5f383d51d861b1419f88b1169e20141df82a12a19058e4918c350d2a2f543928735059630a415b816321b61d6c34885d11d2d058e4918c350d2a2f543928735059630a48a78acd12ea1b1c36b8c330c3e1a4c76188b1116e22e4402888910f6198c330860704ce099427085d10ebe2f9c1ea9167067e058c23b83be8d2b0b2c6148923186a56d42ad85d10dae181c619887911663b0a24cd0db093209ba18ec51906391a3636b855a863b303c28e831d18411a1610f91748d0717dca31467f8e5e411414195fa8cf742b461945658aca1d0233cd2a9098d19d613d89648ce707ecadb466fab922fe2306c3d51d6917ae1eb9167030654ea208c4ef00150b2e20882cb12ee25e42eec58f0a1e07cc10290970eb61d8437787372a4d10464bc89770596171c287858f29a207d48ce909723621044377458f8b8e3bf2165c60f05961ba437786ab064a3bd2165c2cb186a17444bb89790bce17ac2f786d7212e308460c8c330a3a3c742ee88af10b64c046024589889e37f2165c58912ee25e41658c190b1e303c28c8c050c1e1744619872708ca4c0442e886110a222243068ed1142e30ba306cc33180a1834307897712f21b1c3348c2f0d521bc42f385ef212e032c80346698c3e1a5433045f5812612aa2eec5eb11fe30622d5c3c9297115fe02c891f04bd15ee083818a8ad7115c02992a08a9f01dc2a5c05f2019149e3608f5a898751e42db44b98bea296225ad17505bd126627783c927224cb4068800a89031aac4a1447780f61fa223ac0571db111ce19c835488df1b045c8440388061d7a234c20308d111b619f88a288d717cc2e095b888d30cb420d444d89aa42f2209c1b903cd10268479187212d101e39985ed0dbe1d6a201c41508263b943ae43bb8e4e1be433241cf89e6073a1cdd46f08f10e5e018803514ba115a1c9c4e10aba11c21c4d4190ebd0e1626e952a86ff083c26a926686fb5224888437b815602d4105437384e640821a7c3a304ee0f9c80d43318c9e18ac74c431d8792437a189c99304b2194a182d46f08f9029e12c8751014e537c1af43038bd2296217fc03505650b2e35190ac851b0eb480a427d83b6200213cc24d1ced09d6293852b20f909c618e919284df0ca4378426d879a40c41af426b88a20c5a12bc3c729ad06661a1839b02420d720bfc17f0e42355c400817f0e42355c0cc872518d23e2c6aa872502fe31a41f983f114a61c8c6a089ff03321c7c3628ba9233224dc971879a82ff1c8c0cc938d02fe304c3928c5f0e42351410e8f8b1a861b145cf417f83324e34391872518be1c7c3ae87211a8a3e2c6a1875b0bde28e451a85ed07e2031c10283a304ae03ec0af817f0c1a164469081070d8a2c7c5cf83d10359095e392872303324e3462f83a30e3e1d741f58cdb0e42351413d83d50dee0d4c3fb881507f60c44352829c84530d0c1cd9020844f48b490083bb228d08961e694d8843b0f34125917e83db0b7c17287511cda132a0ccc6d70331079626784cb039f10b425841ab87d6515a0ccc1990e42355c390872518da1c8c6a285eb2b6a33ac656945707e60f542c18d2b14b6297c37b871f0dea07fc5948747116222ec402885110360f04734853e83331c8c39087250d2202e436b86dd0db631b46ab8a5b1a8a3584a2b83f3018e14543618bad06561bc20a5c5fd029505ce04284f32a85) (ReplayFast.packedGroup 6 0x22ec11887bf100a206ca5983c50802021c4d343098b0e09942c5843707a20c241c78d2702ce2c5a1c7c58b0b0e0f44682843704ca0ce40838b250a360e3c3a388b110a2098c729843d046219145978653166618a43f18b30871f1a6434b8b2f001e2cc2184c58b0b0e0f44682843704ca043c2a985e107aa0c240838add164a1cf428d875f0ba2168443492d111664e5c3a3931304621a441c788de861309942a984370b1603ec2c383d11a0a17841ec83d5021e2c5c62a810301fa1cf4aef830903ba05141d1815e8bc30adc9bf90f314d2201c40488b30f8621b43a387452626190437a817f0b4216940de84dd0bc221c443a93630fa21f5c0f394c51a62003c6974309856e10dc2c583d11a4e28745108b1702ce1d7c2e88acd067206340438309080220543fb880510ce2a4a184c3110ebe17441e8858b162e10dc69381670e9e2b44a5e8a3b101208c443682df0b420c2428b90d495a30c4415082df04624e5c3fa92db0b461ae46994acd86721f043de92d125b64df4549d3970b42168c1e285230d720844aee4a6d8d724d820e7c3110ba20f4458384371a06059c19c8087039e182443b87f7100a4e5c85b83c4839f021c3a884fd099e073c2654a1383c6205440c87bf10ce21eca5985a314261822534d0fb07f9237e46f869910022c3a46fc8011669128639e875e871f411459842658b0e0f241e683d104ca10dc2c5810f145a1cf41c78be115762f7c5ed81e30a36128421e853d10b2214440d88db90ee204c2e888c1a98e1d7a250c3cd07a21cfc25083cd07a20e3c5ed843717be146c55d858b17c20f241328bd91e7e215c42888b910ee4c4c4098fb517c90e3e1c7843707a2041c575851b11be236c1e6873f15ce230442b88b90e8e4c4c34c8af1212220fa460c3d1079a14f479f843d0943226c41f438f87a22ba41e483cd04ca162c64d81e3021e28b40a2873f19220e3c34b8699193e003c41f438f87a20e8c39f83cd2b920f5446090750d82120441f410f89420f241e683d1021e09942c58a69020e0e3c5f04a698a7210dc1e8873f079a2bac55d8fb30a363aa421e86451e7208c441f89e38c3a194a250c3d1021e12842c38ae889430f241e683d1021e09942c5858719360e3e0f1836324f254ec45c83d510f6461c39a88130ba20e22132cae517ae041c2c38c82821f10dc1e483d1021e1c941e68265071e2bec55e851b1d523ce43a282310c7a18744588aff10a2539c329438f820e2fc40b3851b067e1c943a288b1100a11b41e286b701ad09962c5843707920f4408787250ea21d14458886704ca11b42c38ccf15ee059c2d286b519ad099628b82650b0e335a132c0fb0e4a1d1445c887b1162201436084a104ca0e3c0b38ccf2c6a33a21c7d16707aa161c66889e30c0d099607d87250d8212843a288b110ce201419f826503060f541c744a195ee535457f438f878a1ae42c38ccf0e6a0dae3af85d10b450996392836b0e8a060c132436b8b0e2bda087c33f0e4a154c15b83d714d249e4a9d9573116222bc45d80d9218e201443387ff10361eac3d8927322ce0dac1fd9373265e1fcc03d81832b9a0bc410b8615055612842cf851b071e3aa40874a698aa60f5c19f92792a7655cc45888bb037a0364863880510361eb4939916707f61f2c03d82e90306573430a85d503cd297e9b2826694b7093c19286550dd612d68348f17098212d252cc3d72135269e15089a694a708c482241498e221c3c0a480f8949f33243608cca947324dc3784a358d82035a4abc167020e255a519c1671f9a4e82516cbc315a2041c61c4a0d820e283250fc241049a00da509c4d326b527861fe8815102e1fdc45989e092e7563c0b3884f10ae4df445c897307812836987958e93c71744ab249b99cae320a4d3c31105bd264640283c493170f5c8b34979a9024b540bb49778d660aaa44ed12d222e448c84f889d1d5925d63608d0a92cb110c05b48bf984a2b240f18bf48b67143c3784437917e0f4429787510e9e17cc8de849b111a16cc27a9485086e52fa45fc3c90ea217cc45f849a92af3b242bd494394d233d248fc43d113523fe06b88c195e6041c65048bf8e6a1d7c0e98388916b0c9414a48a985124ea416f42f785ee0bcc8da48a185d24d8244dc6ab12ad225e21e80b6911b14bc2f9849b0e6a1d7c751888b83a65202430c8612b65220e57f810719a521862b9948529d521760b08a6c907f2f8c64e8aef1d7e32fa41dc70d0e0e1c4c86a48358bf654da419c0f1243520ae388870d0e265584833482981ea05f2408ce791ac51fa62c3847909ee570423e47e5822e048c01b47e19aaa1b046ac4335827a0cd23efc1b71e01104606884108fab06dc88a468b8d3a1a2a3e7c489137114d625785348c8f191c40047c789b658c23dcc49522e1051e38181468f3b13544544015879a00523ccc5cb1ff917962de85e48f230eb48e9476b873a42c2111c22322c11be601d806e8de7060c88746df873e44f236ac73523311a6e03b8f988d2b1ab48a4467b8e463ca2044c721011119be26890c88c8f3b047f744c58e3a41021ffc42b086a15421c9d2a9047e132a098c5b10261099e0df916e80c7018c198839304ce4d0a198c82d0f0e4fc2182c1f108310b3603081c327450ab610f82ac85971c2c2624163ac4a48ea0a3c7090e220c12093c1270232)) (q (ReplayFast.packedGroup 6 0x6448c2804483db078c18887471f0222c445c82310f7e21ec0c8860b010e13f40f686ee84cb036c2c58437079a0f2413283e317c22f5c5ef843f0b0e2f6a21fc1e32b1e28ac40988590ba2206c39a88c087c7162c21b83cd01b60f8c60d8587181610fc427958e887f1d441e683d1086e162c06d83c904ca0f8c5f98587087e306c605851b02ce4b6ca5585a1093a174422988b10f7e063c04384cc88a72ffc98995c1184d10fe60d8c0b0a36059c4b38553087a150c427885910ae4b6c3e288b9295616840c5818f09ba021c229845b02fa059c80c81dd02ae49e44b9843f1ff5116e4b489ff003a00cc3a284570e424244613445382ce154c50280e701d2056c93c8973214210fe1ec897087c7161c1328437079a0f241f18bf103c6258c4af80db181228ac30586070e6a178427e85d10d221d7c1ea86d5147254ec1f98bcc87c709941e683c901b6059c1f181e3087e161c5f6958f25ba4bca21fc1e30ba21cd43af83d512e610fa1f1d3110f821ef43e287c31166214c96d887f1032563c1f1843f8b0e2fb21f1c16707fa10041ea83d7087e17441f1443f8b0e12845e443e38622168430486f509fa1d0c34886f0871f1744409436b8d72035a184c42d2aa509961e883cd15760f2455e8553056e099455c83d7067e49e4ab988b11176201440d927322ce0fec1748a5e84cb0f441e6858b158e0f2455e873d04ca2afc2f083d1079a1a6434b8ac9001e2b2a132c3cd07a22afc1e883cd04ca161c560426587a20f342c583c9086e2b1406d958f10ae22e49898acb001e28d445f41cf8d4a191a0a4ce9325e504de0e69186821f078c2f040db829205142c583cd01b61cf421b83d104ca043c2a983c907460aa418481dd039e0dac1c78167026d0e3e5fe86990d2e30740078c1e86d704dc0b38bf10bc2306a09bd0a11d5e036409b803d2799073e06d83cd12b6162c0a4873d07a2043c1e48abd157e2b1c0e785e0861305241d1814501f6057a154c82902f6074c53e414981b6043c1e68bc7021e0f3406d8437179a0f242c583d115722f145e781e30b0e2f2439a814917a2178434b800f17a5052628d814881b7161c06d41dfa1e60f141ea876506d5036e1e480db071e335c13280db0b1610dc1e483d1071e33446678af7061210fc29186f5021e310439e94af02ce03f408189cf13a60ce487983c507aa0bcc1548fb90ed2168c406886710ee181c0ef83e2887f1bd41e483d115ee059c19c8cd7295e1ae41e243098792036c1e8838f021e31040a2873d04ca10dc6678af702ce162c668830906721d3c2299025087e05f42cf88770da6201c404886d0b4a335c4ea89d10d6a224c848845a8ecb1ae466b46d382ce273c4e9833921e60f141ea82f31f72181430381df03120f8c406880f0f5a02a43b284d31efe12ec853459f900a219c8798481a20a1682229c61d19ae114c314845b8e423352229c893100e21a41e286b90b4910fe329864f04621a4421f438f879210dc1e880db020e2bec28d830904ca0ce41c7823108a61a443a388b110a2098c21e86530c522c0c3f18b0088a719548228651087a2c0430e872105910e3e1e4843707a2036c0838afb0a36099419c93970ffa22ec1c787468613036c21b83d107920c2429c810711062bec28d814915e910fe8d187468613161c1e480db042b243466941498d321b4c79f40db87a2036c0838935061210dc07d82650672043c10a8adb1612073c7298231087e0524593814b8d822caa0a4c43707a2161c595843707a22ca43a388b910f623c439a89350e7e1d3c3f185170daa116c225845308f640bc0a5871502f605244c9445b886e162c3a8874f0caa194c388862b1cea230c2638fc1202510fe1e888f116561b048488b26842b0f4406d8107126a042408080fb0b0e099419c810f0a360e3c3a38e53116208c4402885110ce19dc131843d0c8a116c21f82150902139c314865289cf0f4459b88012b820f542e883bf0d72167a10ac747046222c41e882b70e42228c30e82150ca623d43b1849f8fa608f2240c43707a21d445708901166a194c387862b0c5a421474c814b012e05ec0a4803688b70f441e683b10ca62c4431487e3161d0e3e1e889350b0e043c1e686910172073c3238b0f0e421a4c3a283b11162120430e88a2839f1a6434b80b90d220f443238ae1166a051424083a3049e0c9483a8a6f0dd60fcc84b40db8b0e0f4449481cf11d62c1c06d86990d2e2c648488b1a81b70c243a388bb103622e443d88b1100a099419c8e53009208c4457843707a2161c08781cf15ae1cf44748b0711ca2c5449482b70bc207841c783d521e60efc1fd80db04220ba408687a1270e1d8c43e8977093e175427f845b09cd0e3e39e83d111d610dc3af91872bbe17442fd8605126e425c27e809303d9073e18484370b0e043c0f181cf18a6340c39e838f0bc31d1cae488b907aa21ec885438f94361a4434b86471a55073e132830903c603f40818587021e0adc0b38a6907aa0f641ed838f0bc2312c4f989ef0e7a1d7c2e88a13159a10040e794b28bc31a440f1816714d20f6434c85e1272e1fec3fb87c3102a52cc3c584008bc3078c0b38a6907b20ce42f087450dea1f5c40a91428faf201443383c514da16922f0c1e3067222c445d87bf100a206ca5983c508020844022438f83c60ce43a38e531162) (q (ReplayFast.packedGroup 6 0x272c4ad808914e6283c05d89ff118a005c0358067023e161c49a89f703c64404859855d22f502ee46280fb002e160c4fb90ff135102265398a0f1396077400b8089015b01a4033838b21c60f5400b806b00d20ff4ae488170d2222cc83687450e42281a044c367130900a64e58a7300520224033806907160f5416580ad125207744e5801701764a5c2c583fd1d0627da05dc1dd00d607ec4ff90130ba24bd2056c9cb14e600a404481dd00ce01a41c583d5141e005c2c394cf13ed022650788c5011224a42c8854d023e27fc8bc81e31269022607d80891cae256a044c7372c0100a600b8029140629cc50789850e4a02ec0568745117221ec04481dd02b211d42c8858713fe082c4fb8fd70b9a27e429494d488eb29cc5078017130a1c943a288b110a224a413189f921d24b044fb408994e6283c00b89850e4a1d1445887f7118a03ec973895b011204944944089918a03ec5398a0f002e26143928a4a8053005c4c28a73141e272c03380290c6a022423a961906cf005c74789a8811318d42ea8929002e02242c389f6811329cc5078017130a1c9403491c500ce439c1b392290e8a22bc1b2806b245e15742ac92330ee602243ac87570c3a1a3c50345d594e6283c00b89850e4a00a400c853908ae019c873806b245e14e450780170e8a22c4428826313f243a42cb89f70bce157491942398b420ecc03485932bf2005c4ad8a0f130a280c7548239046243ac48e45a187661de412b85a107820d1c2ea8ff90bae24bc3618a828baf1b04362893c8bab1de438987988b47423c2014469876611a2207c40f1eb243b493245a1878e04944bf459f9a321b0c5c64585860e20ea207c40f0f9e3d322afc44f0b96157a2bdc3f3230d1026204908f0a81150e19c87f7272e3c4445145318102267a291c74f0835139e8228456896b49dc2a844a18a6240ca24ec4d90a0d1176076845c89031174502865288ef1ab439842f18a2a1bba10bc21705e20aaa239c6f320e6544222dc45b036e06fc857445ba03e427221bc437218206dc8554437837e06e488f43c1879a56621b5c0830cd50c8e8d1874086131c6ca2542a9a90220a405d85c10a6a40c2132c07b05d24daa04fc5c70a1e1bc426580cb013d07b638687110d0d027e265809f098d077e7f58ff082ff0f440bf41c18a3a174c431413786965012004c58d07a2002409b817f85e605fa09bc58b001210dc2c6826506d604dc65c81c11ab6059c29c8107214a07b43fa87fb18ee4b6c9be87c30e7a077a09bc1370012163421b8d630d820bcc6af4137855205841b58137020e09940f187510646216442887c510ee064404386070c16174427e84cb099e1b541844323826e0dac083958e85530dac09b810704ca078c00484370b1a15ec3e092d110a6563c8528cb0826f09940f18009086e16342c38d2d1946059c1e88437001216341e4826519460f041d182a9028a0d8c1b5858b0aa60adc534911921420f6c1ec8137041604e419187a926ba44e21e0c18b18b909961b580090b1610dc1e883c90ea209946448ce715fa33dc0b3858519a24294083851b0fea1fec96d87c310ae52aca628543093a021c21e84cc84cb10dc1e483d106d600241328cef15f6321c2c28ccf078233a44b28cc68783099421b83c907a200246778585199e321c57d836b112e2a52179c3250d560f0437542658b1a00241e482650b0e3362132c36b00120f441e683c9056e09942c68c8f02ce2c12132c58d0a3614e464789e714c20994ac790f3297a213c42c82f325b61ff42d094ab08e617542eb86b9042211da229d5872b1d10fe0b3898a86d7163421b83cd07a200245678c2317d2059c1b5843f10ce4bcc2c38c10887f00241e683c907a2162c1b58bfb159e30ac43b881283cb1d440f2436b879a0f242c585d1001210dc6118c2b0e6a1d7c1ea83d1159e2fec0f1836b2a250f0612786ab096a226a1b5c3cd17d20f445678167100a219c1e083c30dfa0dac2d243e383aa05ea132c80710a6563a0f6d2e725d2262a0efd0f3122e0f546ad8fa31f7907062c38d3483170f5c401898a82ff2ce43608b3c801300240e040db81721a44323400f8e6a10ac41a847a801310dc06d82650012003c0c593a10fea4df496d83391fc21bd438f817f02ce12041e0418ba7421ff445d87fb10f6078c3a38a750c161a44766400f84ca036c00493a10ffa22ec3fa937d25b6062c19c843707a2161c72b8fe10e8e4c4c58a86f50d322c6c00784e68317161c13280db001207049d087fb0f86062c21b8e5703be0ee468141df81b609941e88e57160d070621b83c907a2099400480db0b0e395c9d087f526fa4b6c19c8ccf15ee07040b3873d03bd07069d087fb10ae0ce4ac793931881062e13280090672036c21b818b03da059c0e041ed8b160f44585418b8316099406d8009067210dc0e0c17f2b39062e13280db00124e843fa937d06720f041ea94bd25b6162c39a875f0ba2168c35c8d16808b20949ab87708013161c2c580db04ca002472b8c9a801310dc13280db0b0e01141e88e5700122ba2022c58704ca036c1e489b88013078c00484011d02205437b96068013078c18881ed0d2200241ab87fb10f63b2c305400983c62784176864107c61d1437b83530ff61f0c43d818b032252d4409860b0382135c80e800900890f8e45887bf0fee) (ReplayFast.packedGroup 6 0x243605c86910de21bd420c44b98a5e12e2480c035055d23968b280e90b71238e38d85290e29175e1f880c68257175c374411b8256046a46fc42b1f0d231e28a80c6916716cc06584aa83db07b445948c58a2a1bc20f6c27b0d223efc36b81ec91871b0458e48b384f61cec34888978dae5704344c6870d1218bca1b452799be1b0467142518a4e094227dd5b509f6156a08dc11b006d0cb6104839d065a106208cc119002d09467f98b80833309440cc48959a6e30b475f8b349127143c05d890f0f0201644f6484d87662132105c51b0415009e10380269107041c98642e3a8de230a031d5ff00c505de19992e280c705dc03182e28b3f0ecc24c41778b3e018e031817710ef0f2418448718e6e56d41cf86830bf20c7c3b8417782ee04b60968d1a8bdb13dc1cd4177949e018c0bb887705c61b0464b85ed061200246878d1724fa078c45d8e8f2202206c62785d10c1a4baa2f6d18d0d822c421c5c5ed071505de2cf8063231a21dc0bb858700c505de5868d1503c63254031871b1a1a21c411c8e8f0ba2344462695c102ee0d0243bc59100c521c668a91011a1905de39b81770ebd21b6ae185a490c31cd42f9875e88d311a42d145a1824a16822eac5f30ba9215e2fd80c690770fac8ed8756906b17bc3af482984621f9a40bc1c726bd203676992e70462200e07d87e7a9ea3bcc05d41f987a207e213ac70f04e91f9619987e488131b5420447e5863e1ae480042cb859630023ebc231096b0c9405d4017802e12d21b5c01706d514c600b85308b47005c2d144a1802e12823e7c017143d1e8600b87e4866b005c19a4127802e049a208c0170821100e00b84028bbb005c2ee4417802e105a24cc01709311e6e00b8ee8814f005c053426d802e09b2189c017062503ce00b80f282e7005c0b94397802e0e5a204c0170811001600b8004885f005c217400b802e002a3c5c0170f351de600b89928ee3005c8bb4769802e3e923b2c01721211d5e00b908e8def005c85146f5802e3e0a379c017224110c600b84308da7005c8a246b9802e425a34ac0171dc907fe00b81fe8d1f005c8184511802e1442339c017205d19ae00b8ffe8c83005c7fc463f802e297231dc0172a8918de00b87e68c43005c49b4609802e52822fac01727f9178600b92a28baf005ca24431f802e0c7a29bc0172549031e00b80c6806f005c01b43b1802e49da195c3d50a8108e67eb88790e4652b2031d5ff00c505de0e981770a6e25e2031c23900c617042eb832b0be657042ea432b80c6175c1d882e301460caa1d8c0630bae0ec4051859e8baf0ed41b343038796170c18187528763346c68683b11365175639a88608ab3005c39b875f07e607fa181c01723fa179c3828701060607fa23ac3cb1f8d11be3918519067e11bc31b863f059111be39185190e8222c4428846d0c764b021c5c01711aa143c2f789370dde17d484b42578d5e3f62031d5ff00c505265c986c31a3d018e1b3823900c60ed412b838b029234421c5c46f16260e2c5068c0688df11bc28d838b08ea1b0475f80d688eb1dac23a438b87560e2a23acb11157e188456a446f9a362c341c583ab1d7e30021c5c0172af20ca42d594f307de080c84790970a161bba031c063047325d4683406386ce08e412b838b00c60cac1dad28d0e020c9405d95ab043e0c1e15a9175060e1d72031c38b00c605263608d1280c740b43608d171622347c66581e302ce05242e885d32b82343c68e873500c63b0a1c5cd111a36332468a838b18023afc72b8b0d01f6173c1e8809900320c940d882e1046205841508a3a871740b4586816703c605242e885d31a1a1cd43af83d52a760874626423984720d9e2cf82e38d8a11ba11cc5c700e60b8c11c832b8d82035c5888ebf1a3d08e6287823885c7171c039850f1a36300411c82cb8762395a12bcc950d82325a11cc09903f619cc2f78894841711b431d826283f3026417141698ade1a22096c6c11a3d01ae00b87372bbe51243ad406982d205ac99c40678bce1d6a014c0172005009e1d984188033005c04c80bb06360cac2e794f5036214c4285890f095a41840189064802f00a400c83b500520064033858d004e005c2c9895b125227dc4d4910701f6584c0fc815e804f082c34a8018804b107c222401980520cbc01483b3141e009c00c802900d2005c14a806b04620092035c02904ae094c11c4027941e00640148069002e0a541188125004b254cafc906a8033009c0358019005205641e3841a8033009c0148025003204b41e581f9083501ae507802900d2019c16589ff02be165c0ee81f9002e27c4471829d0d220d9c4c287250e823a5c45885d10fee01ac95790f712a50d9eafc80288597283c01480690596005c4f888e3052a0d9c1188ebb12a50d9e01483c710990b2e1e5937080e304a40388713230101ae035806720dd0a662df94da817b0f5c82e9272805300a4013c3a3017a009c10586ab1f42093c19282988417005c50186c1141502ee1e894e0815b4414a9d408987ae0ff2031c8bb10362302014ca73139600a404488c50176049446280fb141e005c463806b00d2019c494820b13fe28ac08e893503c6204c859917b22c63b1405684e1038a107c02080631309082e4948a0f118a03ec00b858b136627da05dc089118a03ec5398a0f12b602ec72b89288177)))) (q (q (ReplayFast.packedGroup 6 0x38c8aa467f8d3e19fa1bfc48b06fd1a4e01f947e872f007c1cb4641837a516a20bc927082d029e37f80a686271bfc1894627817a32f2312cc7b0d8a2d922d0c6a114a63aa2234c3d310d50d861d483610b4109e604b827882f711a41e686a502f517d604988ce88d311a41a1873b073209ec3529021112d14b6352959f065e18e41d683c70bea4e421aec7130a5a14ac320835c8beb1b5cae083ed0bea1bb22fdc34118dd11a640086a523b6191a094c5fb025100a61d6868f0da600c401441298e6a11a2038c12900e2460412e895a88e71d1474088b106221efc78382e482130cfc1e241018e4a1d14458885111f223d458c8b2108e61464960810902023ce43138625103d19460b0818c8abf03ec14c432187920c84426447396324c0c590443198ae2f4475f8ade885f1c8c3928c6288231c943908c78871332ac2e98ca6868f1674239430d897217cc1c442cb9a723afc59b429f95623be45cb42978e420d1a085c3b3065e0a7c14e810b061a1baa13fcea917e501b60368cb281f303e45b086c116c903e636186c518f5036e07c827f00c6036c07c82cb00aa1a44125ca6704960c9493883ad052d0d1e391872518c90b2e16580f904ff02e4348907f1eaa20d41a3843081f303e406d869104fe300c3498c0114b603e45a2827f8d2209fc52d80f900c509fe208827f0e4210ba208c0f906cd09fe07c80db125d03e606d80f90d321a5c616869114b61a5c37440f984fe036c07c84110d2e1a6402a85cd07a221ac63c87250e8a22c43fb86970d32015463c83251d7202ea07cc4110ca2036c07c869114b503e615b86970b4e1a6402a8a7918f22cd4487891b01f1104616580db08221c94217c27f0d22113c2af80fb126d104634b841085971a5c34c80db0de909fe217827f0596422c03142cb84fe10bc06d8691059634243498a5b1a0d0b2e13f842f01b6247434982f30595194634883250b6510be13f86970d32036c217890d0ca2422c616490d8d2e1a648458d368ca3422c1e886970d32036c02a8c790e4a1d1445887f71cae3b4c07d8231003103e607c890c885f09fc06d82f312bd104602a896484ff09fc5a2827f085e25c4754823100c61a4432a8651087a187479c896708222e1c6488d0b06b23312208c7250e8a22c44288ea90462018c1318519082225cc5c58b890be640224b9c6c30582325c4ca8cca92e301544b1cc4f0d862d5a217c27f12c614845548107085d258e02a8c4b1d7e2b5213fc69701b609fc4b186e90d22015406d869712ca3aa411889670e4a1d1445d881b116220144b48971177a20ac5b949718d8602f4660496999fe1b0c5c14967a51219424b2cc7f0d862d8a4b1c6970d321bd213fc69701b609fc374c0d70d862d3213fc0db12be1a5c02a869112c609fc37487250a423aa43a28107116222ec5598af11602201440d80bc8dd3036c69e8cd50dd20d6464f427f9eaa0cbc754823107660a5c138827e92c7316475f8ae092bf1a5c34c889492b709241d8428d84a60a321b0c25306c1246e93c88bb103622e443d872525d6078c1ee83df1d02182c27f935e905749e445d881b115e1ffc39283d7132a43741fd82a7257640da3f7c5cb1f3d19ae48d87ef1e76123c7a4459fa06a3c9c246923a89331b0c06b442f9a161b0c5c34359854626520bdc71d04960eb4533882b06b103e605c86910b3d01ae101866a80ab015424c87370e3202e4348907700d641ec7aa8673085e0ec43d0813d0e2a420c07c864b07e60a6402e817a918b17d420c46e9970e1a5c5cc4499893207b439b80b90d220fc4a3288c5018d0e5639f859680d701ac36d83f107461cdc05c86910ca229bc38880c702830fcc0a0406b81721a44374806b0dd507660ec839492a7142c37843f187e21b74aef493d8be6521a49bca8f0ca924d6129917e8c5b09541228036823718ac316811a925f34743618b8e925305d407c491d961e342475f8c028a8f151c38a483581721a4431f442f8e3202e43488779085e193a31fc0370ef216ae225864e882302e43488655089618fa137d0db04de10442d546dfa0f6113c2af864f0c5a1e82285c5130a16031a0f6c73707e620d202ac0550e6e51940f680b90d22018c34c86970dbe2cd42ac85ef0f3616ca36fc0630d3207b434b80550dbe164469b46df83da018c34c86971ada24746a689e9185a087436f48c58f36231248ec58b00a9243e34c8982918f1464870405580aa07b403186990d2e35b424c918d0dbf1b0c5db44998e7e1b7c2cb4055893207b402a88c71ac9015624c81ed00aa231c59a43838d8e577a02ac49900aa018c39b81ed0d2e1b7c6a6927d117222ec43d881b0705015602a849903da243667c88c78d2e018a37acbb70d8635b236fc69104e202e4291c57b0daa1e6c06385130de1126634c806287d34b3c81243e78d8a1b045de438390264414975434f96e21b0c65e405580aa0d3c1f383e9065e02e434886f1296213bc463434f80aa0cbc01340559dba02e4348839f00aa16841a783e707d2126419786f101721a442778411018e29bc14e838304e6057c091825e80ab0154003c00708bb056431c434f869e3b7202ac73f00aa165a1a7c32f0dbe0e7c348919112190156348839f065e1b7c76e873d028a0d3c378914f065e02e4348849909de1bd4063852314de057c02a845d2845) (ReplayFast.packedGroup 6 0x1e541b28bb687131c9406d8743117221ec45886c1079e0e246538b211d2235221c4c51904ba2bbc659881300e617041c4425d8e4a09721e7cc9d119a3a4458c4369a05a027a12ec99504931adc23642118e1a45d42c2875c81fb164404f812501fa046c49385cb089e092412e801682030f3c43540fd813e01c407e82c706cd027e1b4810104222354179809e86d3084408081fb11aa0da20b8c171296508461088394821b04345b542118b220844080807101b60d642278dfd082e16ac60a81e31d1e2f722d5c44f1bfa1c943a188b910f622c42d585b3184e306c311851d08da2f822d9c81303c6174c7478bde8b57113c4938299022e048c3bc8eb68ac7204c42e8916882f2b0c5658623157e19ec359899515750d663558416853f0d049ad86508433188c0e042118a6e0402086d1a90e4a1d0c45887f725ce012419b88af0ffe20141ac83d7131626541b680df042208f43d3810c820308640808563053e23541c54563820208642b18ee1064a224a080c21900e21cfc2d581010d8222fc747883e820316ac10c872500e2036c3a188bb103622bc42d88b711121b042d98ebf11f62c840808365039e22522d9c73f1a5e2c6497583d7107d16ae360821901b6158c6128c17181a14647448ee08ac71b0410c872500e2036c3a188bb103622c43fb83370d8620345cb8ba30a322dc43f1882a8433164407e807104320d9e36086c31e160d9c4988bb3125a246a10cc2b701fa01c436082191642352451f8a411236343210cc6c101b6018c10c88bf1d1e2f8a10cc7250e8622bc3ff88b1100a1fdc3df833725ce0dbc3608219165e17ac65942198d820adc2aa88fb039e08622aad4b5123508663608b3515de188c33d86b3132903f603880db0e4a46343a188b1100a018c36086c30dd22dc44ca882b0d661adc33d407181fa0864038822591aa03ca038c21900e21c9406d874311621fdc179822503e71b0c2aa409f8d5616ac04f8eed0b6613d43cd84b103e617a42c7455596862a9c87b8b7a88ab1c741e6928084331b0466f822519a6036c39287411162214498180fb08aa08641284455844a01c406d83c087170e2c2ee43c18e4a1d0c45887f70d822fd457f90f719a508962c880fc81e703cc129871111e503f607e872501b61d0445b88af1112216c1e08857044a1cec3618b7b16f2166c1b2843d1bfa25a2125c1150a8a10f41894225878203f412c89d90495029e2278298802b029c37f8259002a089482d84550d1d0f0637a83c101b61c943a088af10b622dc44488b110a21b044a18cc919a64b041b28cf91f6a158c2418fb0878303f412882c7824a08661d683c081fb01c406d82c70aaa1c943a088af10b622dc44488b110a203f45f78beb17da4b041b2843d1bfa2fda07ec6350e4a1d04457885b116e222445887f725ce3b4c11880490d86276436490f701fa331466689d319aa188c23282191e491b2657a8af915ee0d945804555858e14dc361844f11362d0a29bc0db0e4a127e3a088b10fee4b9c3718ed28433199428f95590432127a163c537114a036c392874111621fdc97385cb0d82337c57f8cc901fa1b241634497917221ec45b88310c0a155424b46c993ba073a163c9db0e4a1d0445887f71da64b9c02488b7111222bc67c86c90c461194792843d0cca147c1639559244514de45286c11e8a334a1b4c6ab0b1e143c2f385ef04ff22cc29b41ad8c5a2762038c07103f606b446a858f0a1e179c2f784ab01221aac29b41ad835a036c03881fb04fe1c943a094f50e761464457885b0b1e23542e880630d824c040e78cf884ff03ec08e872501b61d0c45887f7119d06b603885c903f61c9406d827f0da20f3c0d6816106d216443a08c83106622c419f89908da3036c038872504fe0da43a088b10fee16443ed436983f653d213fc72501f6047c08e836917d901c6038872501b61d0445887f70da209fc6688cdd0a323224236862319e620d41468bf284ff1b4406d807104fe1b0c44883b516f922462e786c30e4a1d04457885b116e222445888510a324b0421e90891d122de43b28365170509fe06d87250e8222c4428827f0fee22441468bec91233b4c11880191e351b464a180db0e4a01c43a088b10da223d41e786c119a6337c28c8f0d0132224247ac0db0e4a1d0445887f70d822fd47698f0d04620062368c85104ff03ec08e852117da4c0c5f7407191ea047c368844f238201c4118827e8da3036c3928741117221ec4588867023e113c8e0805d00e20a6411885171d522fc45f785d30da123d68c68f0c919f1b049738bf4903f0cdc40f48978b9e21aa371c23101f64702195c3110dc60cac1fd437f883e0dfa42bc253023520d67678ed29067320c1518b7a903f0cfc5eb47db99a62dec76a8bec8bfb17f442b4799890e3caa125c6ab04950d9628c872506c91dc623284288e8b094c46443658c461f8c232866506ca10a2364cbf50d9233e2374cba30fb6329a364c6230dd1189e3138bb888cf188c36484670cc11cee3618b7c8deb1b0466f46ed889e2322374c8b10fee22bc7c28f2482372a5c493811b238100561e695ad0626194c38880148c57119491f439f873e1dc200cc3d100310e2e2f3838a801f003c8024397805a0e5a1b0c3c706c101c648580708a6b170429a45ab8c5616aa1c0c38110651b4e29587988d43)) (q (ReplayFast.packedGroup 6 0x396051802901122794079408d81120a3405140898052028c31a872501b6035c3a18337261a22c407d87f71da608c404480e5021a470447f40898052005406b872501b61d0c45887f71da608c44288805066e4c3407d80a30c6a059408689c32382328483f88f3011a022438787110ef232bc654813f12510436392874311621fdc76988bb1036201405e810c82cb3b4c118833713ca2e1464682c123820f1466b816120fe23cc04487790e1e1c448318ce281cb2c0c75f91c119ad028e00a80290e4a036c0518743116222ec402881b02ca005401480e502e2028c39280db0e8622ec40d88b1100a1b145588b750a1e0f5c4c583fd02ce07748468bae82e31c9405180db0e8622ec40d8015005203940b88b371ace078c1fe83d7197905c606d86c515622ed45ba81e314b1059665e8bb9020b0f5c93982bd07f503968168029002a028c06b80db23521c943a188bb103622c440286270e4a036c3a188b1100a22bc3ff8337261a46a4024836f0d8a08d449f8b7507ae262c93990dd0eea0db486582e905561f743f5861f0d424382051c251002b00a439280db01ca0f340518259002a09b407d811502420c4c21e81050e8622c445d880510a2206c76385451941041600a80db19ae15c412540a381ca115407283b5056e00a405182c7020a1c9406d87431176206c45787ff1162214440281711a6632dc19f83d7131649cc86e836d07fa432c0b2821703061fac981840a82e31c9406d8743117221ec45888510f7e078ca5a909b07aa0f7c1ee83d7194226fc3058f57001a174426b878901521eec0b89565195105c60f1859b26063f5ca3d80ff02e1041639280db0e8622bc3ff88b1100a2cdc58e8af3067e0f5c4c5927321ba11bc1b690cb01be085c9788134814700a4072872501b633ec64682c719ae1d044588105014633b2082c851041503961da82b700521c9406d80d7066e039431a8537020a4c3447f810d8e4a1d0c45d881b116220148d48337261a01241eb927311420fea082c02901ae0ed40728537066e1c9406d81051605039601480d7066e0ed439280db01ca4c340f98a110716035c19b872501b603943a188bb10364c3408681071a664bac1eb8ca0821b1c9406d80e50e8622ec40d88b1100a043406b41f381ae07cc2c880d7066e1c9406d8743115e1ffc1b788b1100a1efc98682b700c617ac2aa8cb683e71c9406d8743116222ec40d8805021b46a457983d724e64de41fd40e581ae0cdc39280db160633ec07281059106335a072c59113ca1c9406d8cf50e8622c43fb85871da6332c67186450c7a0c9479c849709fa073c3778cff0d8e3ca2044c51901124b02056c25b002d023628d8fb301133ce421e89e280e3041404640298e4a00a406d87431176206c03881f30b0e0974086858b0d86022412485530e6a02b449580f2815b1c943a188b910f622bc3ff88b1015a0394552424980521c9406d87431176206c03881f30b0e0974086858b0d86022445c887b11621fdc1e987350d1621ac2e0824881132aac5ca8b6b03c60222086c25d00e207cc01480db0aa60604146810d061a1a2c3928743115e1ffc45886c301ca2d0419b835e81cb20141eb898b1d1e06dc072435f96e63aac5b6410d84ba01c40f985870052036c0c086350d8604345a3425d85e607ca072c8050e4a0cfc4c5825d06da039428d93b68493092487b80ad169109265598aa11fea2aba0f9c02900e207cc124858b06cd092681680710b0e00a40f9872501b61d0c45787ff116220143fb85530d821b0c77b8b9716e20cdc97383d713163a3c12e836506d907ce038858b01b601c401483b503e6161c3928743117221ec45888050e6a028c12486c106be02b4659843f1aa902b60f180ad10250d7e3608b2715de146c12e42498e4a1d0c45888050d822c6464e843f1a5107ce00487250e8622ec40d88b1100a1cfc2c386c1107e0f5c763909b046246a445f402980e2161c01481f31e3609243618b69067e1a2c20b85c10ba907ce124828d03e50926128802980e207cc00482490dfe09b409081150626112c014426d84b20d7c13687111f59092e07d8121049509b612c86ff06be09b438889a2849301c40f9879107121c9406d87431162201405186c115fe33a428d8c8b067e059c12483c48713161c53541f380e2036c1c48587079e1c943a088b10fee07ca1e7c071079e161c1c4868b061a207c23644b98d56146c2a1446d9e36105e06d86c312d23aac5bf430d8e6a0c321e7c25107130bcc1c443c18b8221aa1c4c3cf01b601c41c483c0879f161c03843898b0e162c1c486c119e233a47458cd2871300241b48725097217c431080bb04621d0c45887f70d823b4c5fa4369810601fc3bd82e086cb146cae640fd8a363c9204fc5c310d50056092801480e301c41b28225013d01c61c4836901fa1c9403880db0e8622c442888050d821b0c5cb8f0b17462dc42f593028713027c22a836581fa027c03880db06d20d941c487250e8622e443d88b10f7e1b0c1e7846d082e078c40994b51d1e5724740860b09ae24541ef83dd26bd105e3618ba1082e2dba236c6c3154a2ab420bc51904b90f3e5b58aab1d222e521c4c6ff01e50d961c4872501b61d0c45c887b115e216c45b88890d821b0c5cb8f0b17462ecc498892d03c6204cae4860b0ba217642ed83dd2b82) (q (ReplayFast.packedGroup 6 0x4460888bbe83e71b046b14191928e0a8c4e44129801a077a003c00700190476428811d0a7e28ba088c6c31ae5001e00383c707520cbc20d8129032214b4a71821703e6102408842178a26032426441f3878e46da094d59f075204441e38639025207ca105c1510b0107ce0ac835b0e261c349d341c78c4641220c8d3d1097e1bc429986ee806700cc22b411186c204420b8c17129e505960b28eee831b172c266417582ea196c32e924082eb471c32c91d082cb471c24591ca822f015c22b411182ca11741d583c706b61c3408891af07560f1c08b841482e355e41374165878e3fdc357859682c7405c18c413f8ce20e6a08ec8510d8214fc513411786b60e040af4115807a00ec001410d8cd6103a082c2831f1104062cf810081cb058c07289031e4d0406795924b091648fa07fc6c11add0396b0784831e4102b63608bb2815322143a140a3a382249c22785cb20b63a640288017048e026c05980cd09624b1a046c5350ce5022605d81f905fa4352039c7210e463382038c93d093612bc0ba803680731c8c7a84029854e25ea00ac73704f6570436b86a50d11003600a800d00722662006c01500720034014899d01e500a60068015007231240448ae318ea078c06d80d71d7e316c2c3844f0dda319c11882391f02157c637400d802a03e400a803918ea31240448ae318f600a40398c5b056e078c4cb899b01b61d1cae488b1117222ec3df885110f6206c30586070802135c0e382ed001a1e7c3c4884310ea01c461f81670a06285c2f140738b9601cc07c4029802a00e463a808915c6312406b86c51d7e316c0f189971336036c3a395c9116222e445d87bf10f6206c30588130802135c2e881c705da1e5c9b180290206161c9ad8c67296608e40b085fa8113005401c80db0112161c62d85cf011a040461f80d70d161d1c1868c7f116231bc39084b8811b005401c83b50c49022601c801518ce1c8c06d8741116221444578c4f0112316c50b8519258231ec21e902d01ae30fc87083230c3a398a044c039002a46345b286c506b231ea01cc0390b1600e40468225002a022405186c301522a8c5ac8b3f13d22d6a054c2f30119028e01c8089011a0054051868b052d028e0fd80db0e8622bc361885b21162d645ad858f0a32258c2e8868b26022d8a046c08d0072005422a80f8811b0054044808d0d8210c2046c015007202240fd86c117a2315c72b80fb29ea03e2044c5910073005406d803901120234361891301e5023642b83cd04da096407d811d022a0484189843d0e8e22c442885451882315456b81e308e627647d54089802a03e415b808d0072005406d8747116222bc45c88bb0d821efc428885b10f6206c622898d131e31cc62b902d15be078c409860b08020ff42e884d705da071c43e87950f120224631807102c2554461e816718d501c60f1891700e20632044d303258203fc24190cf085100e60518039002a02b404480a90d862d7a054cbcf18aa002475f889715b9022605680390146022400a80db0d862d6459f8ebf15462d4c19c868b061a2d8c7558b5c811302b400482b70072028c00a80db0e8e22e445d887b1036039444b80891292252c55c81e31026182cae4840109ae0bb440b408981b6005401c80a3015a002444b8747115e22c442880891d7e395c054853d087a37f45708623145a1c8487040a98a360f0456d40898012039444b87471176206c45c887b11621efc15b898713122b5c0f192eb1026182c20082ed038e174426b80a90f2e203c9b1802902064d6ca5981612aa2022462940e5978a310475f889715a502b601c80a3002a036c3a388b1115e214407280ad18aa2f3c63089e921162b72072c6c3002a00e40518b59167e2d6c28c92c10e4610f46fe8b5314522d8a056c7471176206c45c887b115e216c4588851015a422c072894912962f245e58ab926064b040f1881301fe10f430595c90802135c2ed8dfd05da2f4c86787710f29039684580e518a23afc56c40e5a11602b43a388bb103622e443d88b110a2039448f92c081cb1c8c4c3898915ae078c975881314e21a2c30583d505da071c2e884d718b21d847a98794815b2f146208c431d7e14647448ad2814700e400a80db0e8e22c445d87f710361b0407c8c4518e62f442188c571d12395c37e80fb10520d4201cc015011a249c22785cb01b61b0c0518bcf16be091c05680fb022e048c7c087790071028e06d80150e8e22e443d88af10b622dc44488b10fee0234361844f0b0e172c0518b3f16b62d5448883591bfa3e143918aa316c629c44b1833d1026188c2338f2908ca0bbc2ed90cf0acd028e06d80150e8e22e443d88b10fee1efc4578927089e161c2e582470146039405680fb022e048c08287791796439454b40ad815a155a082c723124e172c07d8117024615243bc8a9704623a8455c81e30ac608e45e640e5802a2f147c78f851bfa311c31190e1186d028e22785cb023e403c3c0905b053213a2046c01501b61b0436180f9188a31cc046858718c502364c7898d0e8e22ec40d88b910f61c8c8c68adf03c64bac4098a710c160bb426b85db26bd02260b383e480531d1c45887bf1f0220940c840158146022411280150052023404480a30e4a036c0728743116222ec402881b021a32dc0828bb4821b04340f18e8f138603ca086c90501e5) (ReplayFast.packedGroup 6 0x3bba069c0d3011e02cc1bc866d09c10de606980b306f213a48e2928f0ce21d6a274c08f01de472a1bcc08f2396034c31891c501df124477740d3811e0592068c181030a44940748378811f023c8e880d30dc20a72066c7592385023e77780cd1f7600ec04784fb2b4e01bc27d91c709c613a48e680d323760bbc777805f019a3eec03b80d122c61df4077887d036e449227dc4e9239a034c8dd82ef1dde017c0668fbb007603448b1856f2552472426f8a89224a03bca2744e981a646ec1778eef019a3eec01d807701a213a48b143878df23bba077c77f26c61df406991bb05de3bbc02f80cd1f7600ec03b80d122c60e1c8f3887d238606e486680ef0e910e1e27184df238e1b3c8e4408f89f6471c27180d323760bbc77780cd1f7600ec03b850d011e4eea111c0770a963bba047c0d122c6033406980af1bf606f40dd81b7037247348e19125219a1ce4a8185a90b5e0e1c0a8948520b2023c11182948a1b03448b1850d037a06e48e685118ae64332286c4fb238e138c06991bb05de3bbc066854f1f7513ee06991bb05de3bbc0668fbb007601dc06891630c624734274c4e5037a4eea270ceef23960594248928f238913166de875289731b5c7c541b183620a8474643ab86721d1c4928e53075622ea05dc0bb0d0a56aa257c00d1a0232041eb8cc28223146c0838e6a81ff35cc07f8110875708c440d880281ff0bcc07f40678bce171c382874f0e0216d4033875f03a60c3c1d585110126241c84680cf05c10e1621083851fda022a255c31f052912861f28b5089370f2c44b44978e5e105a082c6290d3e1cbc082447390a21fdc1a2446f88de2e241af82f31a1911be3618d0e8723036474e4335822a01ba13ac11527e1049e1d485cd04ea1c3c19a9089024e460219ac3a904ea1c3c4dd862f04f61c6c1d183912ad20cd213ac6a504ea11242c3907c84eb1a9413a805c88db3e349cf421f843e001c12f4467a55245cc80284c688bb02c405783f488ab19b4aa0444b89a64fa221fc81d043500ce3d488230aba13844de87a2803b00740194439a9fe55043ad4225838644720c6c18d009e08921a5c34b25a910c6227865488170e7420544298062007412f441ba38e13848e6419183222a7a20bc69f0e95105633984a0881f1c5c946440d8d563d5483f863e88171aac201c3f1065e0facada88c50de1051e0a390050c9d0fa659e81071a7d0f965ce8107156d0f7e04980d484df0f2413743dd82ce43ca1e7c4fb0bfe56d209ec44302790f363638660827b119439392c11f3621542e88889027a1d6a164c5190e4e0b22196d2a907261332112c5cb044a0632125c55b07d60cb412543c784f63c4a1e0c183275d0eb628a809109550dce1a48372827b1b1c334412387e6142a04bc13d026e239c0af405b812e048c228805a8757171c84385e5018d0ea61b3800c8733090412681190f9d0e5679582571fc50e2e29483898bee424a1b7ce95264106660b9819886db1b044cc4367a29e0d6e1ad800c86cb187c33d435b86b61a641afc63500c50d6e00386c106ca21dc3a388b106ca035c3fb880506ce0d7c97391a911fe08c48a9835b22ad0d9e42887f72af20f245798b1d272e08c432285f525821024591436586ca18d406b83670d8a2ed45ba8b65067e1c948d487430c8a18f445888a30b0e0cf41978063174a2ef424b867b09fa3eda1b3c59106cb2ad406b86c51d7e2e6a1afc3c91d7e0c2462d435d8d822dd21adc3d5227d0d6600483d2868b041c1ab86451d610d0eabc81ce867b0cbc18cc6d7280d0c4e0038a3485e30bc4377850d10750846115821080d301e403442d791aa1772154c08105510a1614288a88407080c20c42c785de505a15ec34d08710aae04080850b6d0a362e1828c854f0c4420642a38f420a6214bc51d21c10a362f995b8850717ccada426f87d61cdc201426d820e562c455874084bb10f482f425b8fca42a42f790b484b33a6c87b4257aad6513a129c1570ecd02b60568bb484931c8c2b2424785ae024c3c542438dae57042f6882e84530fcc2eb421d815e3e4a10bc4ef09da1d82107d2ab28e5082eab08306831703ec05140a783c6062a035c40307de1a0c03585a28147029c05142059ad22ce40f18cfc839b0e3c1a040f38be65702003c257075a001c85c8a670e1a0d141834007800e077c003957101e5050639b81408137007c04d419989ea1d6a0bdc4410c35046e94282b10eb904360e6875e801f413c99081d50ec1001e007821d000d003e0bd810d0e8a001c086825307320d0c39b811b25ee03ec49a875128da015421e8057001e1aac4798a6f01e61c3c04d808511aa132c27e83950416174410288b11172214443d85450c0a288a092c03f041d04360bd81250b0e001c358810c823b006c124410d8e3a001c1a18125045209cc12381990e7a01541d686d50af60fa46bd944100c6043401782490c661d4426292ff0a2e03ec08e88b1040b56f4abd410d84ee09cc0cc83430e3a00dc285946f021a5274142917e824b081409286d3000e0eb497b82430c66172c10b83430e3a1cdc2a3424b83da1ae2102c00706861c740cc839511aa171c287873707e21d4c0f69465288252740638439040a42342584249805e115c84442478a6a18cc82b42398e461c846a64071aafa01c2112c011098d085e844835d0aa1))))) (q (q (q (ReplayFast.packedGroup 6 0x4e0128151219a3bbc0ac91630b2e03448e286350026124c07795a7239e472c2ba856f0881004e020855300de1df43bf87a91042227c009844681a300941de855301a2471c77781132396054486680d302b2458a069ceef09823eec25991c901a6123426d84231cc205e4238944f03721df423187a9103a227c09c84a501c2038c39486230d9621020bcceef00760cc2089c55301a2471c0ac9163089a03d2068c057004a37ec9e780d1224a044c0a6803101d6039c866816f0c5229ec808872f0b2d05be21594e308fa11ec823941f2392154c06284d1239a099c2ce87ab106e129c15a95a481db03b4075842b1bf6192433390110aea11f20a6c0071409044e012805708564f3c089802d005602e4af4869d239d044e089802500ae10349e740d1804a015c9e7808101d21de421580d10b9e066c0d691d681a3015c9e780070901009606891cb0a9a471407785390b0e3bbc02090c50efe20840128445238e1084092d2a9239103d60a890cc81a7469c37c40d18a9a4714777853902b2161c8b180d10926569c8e786a522e50346020806f0efa1dfc3d48821004a11148e3841d002613ac23c85530aee227c86640cf856e0aec16191b520a2466a066c6370539023e0aa90cc800b136426b91d10d2a4732000ceef000a47340009163011e472c06981c88003000405980af016218240678fbb23760884066878d015e02c405986091f76226477740cd815e02c405986091f76049477740ab90ea1f440f340058002034c0fb838722c606ec00291c51dde430c020877d0efe1e0c3da93630f9a03d489280ab20aa43c40f38fbb0c02032c10e91bb0b320fe40b791c301be0532055c005238a034c04783871dde430c3c3884b0f061f3400081f722c606ec8e580d11f76032c8dd80ab043a180424e81eb23a20fe406640ab81a23eec1c3916301ea44940c1903f009e00040758005238a0ab4069808f1dde430c3be881d044a472c055859904364724219868f0fd2282207ac005238a034c0478eef21861df440e82250002472c05780f502f21e941bf40d1800a4714069808f070e3bbc861877d103a08948b18001239602bc0c280d1224a472407a81790b32086a112c181000a471404791cb1dde51540488fba800b001477741bb837606e48e1814d87024332068c18901a103c63ea9124800b0e1c8b180f1219a06e402f8001011e472c31891c709aa0de406591bb044a4e0c13291b50456053403e80792392449407a8004829b00041c391630c62471c1bc80cb2376017c07890cd0372023c8e584d5044a4e0c13291b5029a16148e1414d870e458c31891c706f2032c8dd808f2396135402f91e70efa13a2078c05f070e458c0fb800101a6023c8e580af070203c40a691c30692054481f803d0c6201bc8e3877d09aa0de406580052376472403e91e6870f02bc05880b30c123eec77780ab0c7646ec000838704430adc16182bb233646d411082ae86ff166410d91c883ef154c0fb91c5011e472c777856f238e01041bf41f7811e472c0fb84d50c62471a274ceef044b034c9e041f78aa6000404791cb044a15bc2b991c7219a3bbc27490d322c64ac4133912503ee222a112d1c3015602cc058850722c618ec8dd82ed09f63eec777803b00ee034c2b982252199141e777808f09d2472a27dc08f23960324777916309d315bc27d91c681a3034481f413f86be111a000c0011f76023c8e5813f238e13542748eee86f33eec777803b011e472c26a80d3024a13ec3c68839108a1404300821d0b3202bc3c7808b0f8e0de2264c4d50a0500060698eef2782023c8e58001027e471c15691c509aa034c3be87850f0e1fcc42584c90a0d13ee2a98573089a4332264c0c922c6032c8dd808f2396135403280d30992470c3ac91d109f612ec8e444fb85de0194a5181e121a113261ea83f923ce10644e642ad9dde471c069804100de1df43c393831096023c8e588230f3a154c0649163019646ec26a806501a6453428391c90c0204c48928079036e479caed91c30eb2474209fc001016637ec09f82ad1f76032c14e42ad800218c42b780d3011e472c77782ad27724744264915d229a4722264c08f010e00046fd867d099216b494c821c827f15bc09f94fe8003023c8e580b3015e02c48e684d70002180c8b186091dde13a47dd42e38aea15b417144e981a6023c8e595230df10e1e069956c85a70e1c41c4001a39a000427d8fba855b2114092c0d3070d000600091c7239a0ab4777808f2396473406982d3024a4712169c4d7008257b2092d1c900fa03248b180cb2376019404791cb01a604948da82e90af1049602980cb011e472c274812505a6507410f41259dde04948cd42ad855a13a63c3884b01a6023c8e584d70a0d0ab6777808f09d2472a000d1cd055a0002274c4bb09d113ee777808f2396135c06984fb108a0e1e9c186f8855b023c8e584d701a613ec4229383055a46ec0658386855b034c17682ef05d2470c1568387870e3eea156d1b5011e472c777850d239e1ee48cd82d3055914368e8808f239614cc274d0c52389000604791cb239a135c2748fbb019213ec7779163011e472c069805f108a210c9c18641000201ba27dc0d3011e141c8e544e9811e472c8e684d701a63bbc01d95ec89c3017c7774379a07e03448e440d3811e472c06991cf092a) (ReplayFast.packedGroup 6 0x16605291cd011e569c8e680a5009e472404791c70846136c009903f097e13047dd81890f1e1e2440e84a5009e37ec777848d239e1b9c370875301de569402c864d05a2087a052d1cd002640fc0528eef007a01bc3bf936301a6130406840d3a39a472c04791c7002640fc777803d00de1e1c425804f2392136c2814043802640fc0c48042814b013c8e4808f238e108c8e280a50efe004c81f804b00de3bba066c0311ddd02964108013207e012c09f409b904204fa047c1dd0026022c2b780472a0215842b780130c62165c14c92b902bd022e2b784f70c1e11e4a8080e70b820ffc2b08596809f022c04d804e8117023c7dd808b22c6004c81f818901da471402581391ddd026e0459163011e3eec009903f0312010c95480f50f564d8c069408f896e472c04591630136473430184d7011e0294a05408f896e472c04591630136473430184d7011e037a04dc09b2316471a04dc08b22c612dc8e580ed238a04d48928079036e05340a78131019a021400082e7018e076c8e182f705da46ec167809b055d053e0459163026a44940db80790262033425b91cb01da471404280010f02053417380c703b6470c17d82f7250a47420a6c48309aa01943ca4135897a37ec09a819f0ea504d609885b107c504c625b91cb01da471424184d50116458c8e6860301bd033625b91cb01da471424184d50116458c009903f09e612b48e680cd037a180c0f385010302060c42191250066399c86641258faa3bba066c0ed238a1f2c9c18124811f03b48e284830269022e0458fbb096e472c0a6808f0269001606091cb1dde017c00080cd2386070c14e8005148a47948da408f811e13540a6814f01da471477790c50efa1ea49c1805f00021e8c8e68611026205cc89282e700f206fc9b5414f802640fc06c808e829b03b48e280a50efa04968628eee814b154c07691c510461ea43ce91c70ade03d48e6408b824a154c043807701da4714009903f00023bbc0458187224a029427884330ade15dc29891cd219a0b9c07a80d9038a4ac4413878309ca4e548e88213239d0296777855301da4714009903f238e569c19a877d10461ea4a2380a50836412c288408b9dde004c81f80ed238a012c0458139ab4e514a045c125002640fc07691c5009615bc8e6808b292603d2092c0ed024a4aa4ad34125802603b481f8125224a061c77791c50096514a092c077002640fc0aa90cd01b2054c8e681c5024a1bcc17392a9238e106c29d412582aa43340a991cd002640fc06c80ed238a472c0928135a552471a092c48309aa04863d1855d0f6620b4a2340ed897603b47dd40f1802640fc0e581d101e2458a073d50109ee09f42ff4043802640fc0218eef28a6472c7779455238a059424a80e7085618c48e7866f239a54b43c687930f5a212c282860101ea044e80286a308561fa42cb40f5802640fc2a9857711a24332077ceef23360dc48dd40ed81ce03b425991ca81db3bbc8e380ed002640fc021806f0f0e212c26440ed89fa0592073d18b239a039c954855309e212cc25d91cb1f76135c07480eb8aee4332074c077002640fc00080d9038a209c82582e70f5614c49b1878f22c5039e21684f12aa64aa2071c013207e431c3d593630f1d03860099511207d034e009903f096e03463c78fba80af1674af04047a3964aa48e48eef002640fc01e860125364f4c4224031a18a4f2c2254013808e004c6fd80d3006203448e280570a9a10ac0a693cf01d6171c19691d70c5229ea068c0131dde00c47dd803b01a2472c30c860f22c6473407091c909ba1084071912501d2039c41c40e981d2472402384a30b3205f2073d383289d038e0c2838481c3004c069858b255103460698eef01a2135c26991cd23164722018c0010026011c7778dfb1eba03848cd803f0062472c30c860f096e2a6c8b191cd23920b6416a81bd09ba01f48dd91b505d24eea018c0130b8e034c27e80310b06153433c403189fa004c2e380d31dde00c48e284c701a2135c027d18b239900c60708047009e034c215814d08ae00c407380e9219a44940b780ed09cd03860098001008e171c7ae8dfb285d034e0098601238e034c8e5816509aa037e28080251089034e8e380130c32183c8b191cd01be47140a890cd0aba034a06fc0130c1e473477791c7090e0104037877d006603d2068c0130c0243149e593e8808f011c7dd8013034e37ec9404047802617240c08087008e471477780df01a205942c5839281bf037c892819d002637ec54d40df81be458c777803b0026060430094430fbd037e0c08013032607bc100912501be053c86640df8c32037c0df8eef00be01dc8e580e30f52038409a84d509a6154c09291c681c73bbc01d8e8481c306fc3d487b510fa4cfc0b682e707c20d8c1fa91c2819f474417791ba808f004c0a890cd008e06043008eef28aa472c30c91630372104c3e487cb27064e548e786e7019e46ea068c03b28a500969eb8eee80273bbc00980d1238a009424980ef2b4e473c8e586a30b1a45ca012c0130b1a3bbc06891c50e5a018c31a84172c2e10e420f91c68027004c031802502b2458c0a890cd03723bbc2cb855301a247146fd849301de569c8e791cb09d615bc37086e705c647348e891bb01d6139417789c5224a038c07081210551038e2e7819d0ea5038650482231f75)) (q (ReplayFast.packedGroup 6 0x2d60598005000e036c1368be08167164c65c806d1926001c5f080b318761c9405a8cb50d2e127a05ac0070b422f82059c06d0b12164c65c805500da324c65a86ab0b0e32940a38465074648fa054c26d0009029665a8c930b1a48d465290050c55026e0038be0811f1cbc3a58dfd0cfe10ac2c68497020a4112045cca5000a14647928623196d01be6ca80679c7e121c71a405980b2179c16b4059a3fa179c033805903ea1bdc1049095018d016603380590bce423403787610a2a20ea037c06f0a2a4232037c06f00ce016441d802680df1b94846406780ce14248464067818602cc06285e70b7a080426184f503321d84380840480b30c0c8fe85bd00ce4ada02bc0b5079e46ca027c72b0221012e68f84651aa5010e3558042808f10ec95340438086143c84685c72152163c46a827e8087001c10381fb0c2e0bcc234403d88da0aba019c3f10dde048caef40318e1e192c2a840258b9e0f4404c81b103f1008639080a90cc5004e01a802104bd00160028b9505e62332002c6c31a6500067778033009e472403e8013207e00048e280050aa600948e684dd007a124c24891cf239615dc86680d9038a02944134025800a15bc0194005807a00c48e58033000a11e421a847f00024714777802522c6004c24991cf0c320c5c047403d802640fc777803d00de013c8e48001238a1084009903f1dde00f404d877e8063013c8e48001238a1084777849106be585a002c001238a3bbc019804f239213ac27b91cb239a1244862803108de1df42e9843e800300cc21580010aa611e47c3802522c6055401984f7239a3bbc2a9823f239647442688013207e00f402791c900fa43340e2800523760bbc9dd4005806613dc8e690cd038a3bbc8e880c3018a017c0129163009e472403e8013207e00143be93830f52109c1c891c306c654f2002c0e11ddd0006009903f1dde00f401980010c6247349e680f4800300140198113000100160028033008e001402792a10b06171c019802522c637ec02993cf034a00948b18f35001221aa002c033000a039c8664005806613047dd84eb009e4724000853323a2137c0129163000a4734309804a800b3bbc009903f007a0714074904b224a1eac0c3919e800300cc02791c9002640fc00091cb09d608fc00290cd09823eec04591cd09ba071407a80e90f5644943db8056800b039c0194001a39e3bbc019849508de03ac77791cf092a004c81f803d00de1df43d4938309fa02e4019802522c600048258267038a44948e684f7000a14c2019c02522c605548e3804f2392004c81f8eef007a010c1be804300663bbc866804f2392471c26d802522c6059424691cf0c32012e009903f01b200948b1804f239201f40008dfb097e1d4c0528827138a070c89291c3032e1014473404380663bbc866804f2392471c26d802522c6154c2ae91cd00860594232848d253e473c2cc86e1014a1f1c8e893dd1079010e009903f007a013c8e491c709b6010ca9291ca8087471c0129163009e472494f859909821f1c1698fba8067004c81f8eef007a433406c804f2392471c26d802522c64714ad38121006647342a9804323964a7c2cc87c7284220e2021c04f239243143c3884b229900ce0259489288d009627080590066472c301804f239213740de807d282e00cc0218fbb019a471402c91cb0c06013c8e484dd037a034c86680df004a038c8e882ef05ea46ec8da80bf03021092012c03302ca0092071c42b0aee3e1a06fc03300b2472c301804f2392211494d40d381a646ec009903f01b203348e2803300863eec02c91cb0c06013c8e484dd037a14144228849108e1eb443987cd218e1e8c0f38553238e0604a4c9005017e13e432b91d12b4a1b32069c013207e036406691c500b200cc8e58603009e472426e81bd00fa0b1c8e88505108a1eb486387a30aa6237c8e340cd809e472402c80332396180c066408f8d46165a019c033002640fc04791c50096013c8e4805909ba06f403e93bb1ddd033e0d0875280673bbc0678553011e47146fd80330926569c8e784eb08fe19b433891d107360bec17a91c30b0a46d2019c08f019e154c1738013238a01640ee80010066471c2759433005e031c06f815e8067004c81f804b00de1df402791c909ba1164a468033219a034c8dd86e502ea02948e740df809e47240e8912901e1033e009903f011e4714025804f2392033c8668eef01be471cad3837c81bf0b9c00084eb0aee50cc23f846f005e124ca2c91cf238619b417d91d081a7000417682e905de470c8da91d101064eca067c013207e431c77792b10f060382052c6e70dc2033a047c0a5219a016406980e3011d034e2a9855d01a502960528eef01da473c06f912503a20204009903f007a013c8e4805909ba06f403e800127760b9c06384ef23a20bbc37391ba81db12348e380e78aee08fa06fceef002640fc02791c9068e0162069c23f238d029605280df224a020406981d11dde013c8e4805909ba06f4009903f0002017c01e806f0efa1e0c411881d02761f3417381e7018e13bc27591d1238e108c88891690ba61b2c25440d380b2004c81f90cd1dde00f4037877d0f5200cc06940df80b2013c8e48013207e167409240d3a18e471c2a9823e814b004c81f8189011f13047dd4059a39a023c052805902c9034645691e70fd9) (q (ReplayFast.packedGroup 6 0xf42d3806b1162223c4028007001600ac1fb800d01060e0c03bc07d00f6021201ec06b11622014003809d00ea1d92015c0a1005601e403e807700f61aac17980e31eaa027c01e8fd1096e483a04fc0db001501e6005802b06ce01e404f40a18016015403c802b0d1a56f42d3409fa4f2263a03cc02b00f222c44028007013a20143608082813b1a9c4b64079800e22c44028079111e01f403d855b0d1a1b1c04185a7010b188c35f4079900a1fdc03c807b000e021433b810912950216003800b00fa01ec4a689811da608c435588c901c609c406d8e6f0966483a041c0d70cee2702015c06b005622c2035c00b005b036c3a3402b900a001c042400b805a164c03580070106002c015807900fa01dc04e896112a2235c047809f0a36078c436409d813a01ac0168083005616340508107148e0492050ca19000a274c052886529690276041800b00f201f447788e9295621bc405867711b902164a886771349020e041802d001600ac003805911ae254404794b503c61f143e1887f10320ff41ea80848107020c02c808b005a164c016809d010600ac4d289ad296a041c3e08853260616344d7409d8106002c46e4083805a002c041800711ae19dc40392d1013a23a405088d91da602ac2c688ec815708c442985191fd24b0430e863d087a194c47c40a18cee201c429802d001601e403d858d074e28ec47692c10c8a53b447c409d8b2600b2041c02d0b26020c03c8077000e01640478ea70009020e041802d00f201eca5a87bd26fa0f0c1ea809c813f001c4ac409da96a1f1443f8085871e23f2041c02d001600ac03c807711c2001c4a8867710121f0ca62859313a501ae2ca802d8016242401589eb005a29dca5a87bd26fa02144e3400b8016271c015800b13d6001c4be806b128a01e403d8677024628ec40280fb046220543f3406b8106002e015840f0e2e0604050809d00ea01e403d80070e5a027c7ce806b017223f476f90bb02361a6c89b80cb08ba0af40059117096e12c489a85990c0602ac2ef40cb87e601d4063836300f201ec34d912f0c12032c1bb8375113902e6035809f081e1cb438b807900f602e406792df0262001c34d8075026a17e404886b8826b3f7c1a692a682630e9489740cf80d6103c04f80b90d3612dc0ed8f9d0e5a01d404880f081731cb408d406b8e5a103c08d809f01723e7403585b103aa0dba035c07700f623f485d81d300d60fd204fc40f0e5a01e403e807b013e046c899409f881e027c05cc717033e033a04fc72d00fa01dc03d811b1f9d01ae1d38fc8805700ac2ca802b005b01ac0218a8a805700ac04f80b9138e01f403c802b013e02e4532802d146252ac437880b010b19dc042402d813e00ac05c8a6500fa00b49378587149900b6015809f01720d844be886f101600b205cc007017104964d88123952219da05cc07900ee16342c980b912c228dc4fd8a190a3226c433b88071012214c3e18f3f298a295c24d88ee8173164c1db858d014a21bc40580b90cee048a05cc0a510d2217c429895d12aa256428e85d31e7e585405c896c82470294434885f10a626b44d789ab0a36174c79f9615136e02e624b85a6814b01e403e94ab24de285204fc02b14ee29442c68a3d0a3a01e403e80070b4a023c437880b0cee022a042c00712f9020e3618a9c805b19dc4e3402b80f201dc003802b12fa271c33b88090f8600b448494c5031e28c407d829901061c6c2df92b71289020e362844f151500b60168a8b00d71b0454e402d8796027a015c02b000e1cb41db874b0d523a9406b402b805a11d4035872d00f201dc2c980830cee26b408394c525c200aa041c07900ee20243e186c5298a3f14512406b8e5a1b147e288f8805b1cb438b807521ea00b403588d2805b164c03c80770106063c01687c081071cb403a8107124201ae1db83c900d500b642992d100ea4b9c1a986fd0a7e26240528920805716344d69303135d00860b8832f07d6048c201401b8d56006c1f885228037268435580b9010a00bc015801b010600b4040855306c611dc25c95e9028a0e8c87791472402491491f933f0322503c21184db0f561ec43d9883710e620b425281d708e21af40104123817201fc0418081044e564c48c412187d60e741c641139b6a1d4a088c45700a60b92086c529053212ec2dc4105a1b24a8207ac5ef021a42a2078c6b9018e1d7418086ee81df4e5c04540ed87823f5a075c6d50af60fc406340e980aa1d1a073cf190065038e355931881c3249c36f40df8b820e2a069c5c1071103361d18372818701fc12340bf8e66090a038c5c100e102d6083851b02ce28cc8828a988167188c16440a5874209ba047c08f1195026e1f98620811f0bcc24c8b48811701b404580b319720014649808f196a1a5c0038be104da2bb435580b50daa09c439087411162214404d89b52352394c61d86fd0af614f405280c6816b02cc2cb40a5936a10f42858f40811f01b44da8764811701b4354808b011e32d2045c09b000e3b9c5f08c3b1da61fd47738c3b000e2f84059858d0115026e04d80a516de1b0c65b40a5a11601b204dc09b016600145768107046202d465c80a50d2202cc002806d0caa10f47968731201502961188aed016a32e4036915f016600145768107046202d465c806d0d5a01b47e180b3000a029479683a72015) (ReplayFast.packedGroup 6 0x39a054c0210056013c0548ebf021e02f2047c021000e036c0478ac9021e2fd2060c007146a036c0158021009e030400280bd021e02ec02788eb0dae1a9409540c1811603a4458885101b6018c05d8fe7142e09b43608b2b01e62c8a05dc08b076a008407488b1017621443fb804f003609445cb811b0182031c3608b7512824e5c322859b04c6073c5d2828d175d031e02a893316e22ee406388010dae0f541538032818f0ce407488af00aa2edc31187e302a6146c5d1828d1755030607488bb103622c43fb805500561cfc36286c3197a4e5c16082c5074648048fa832b0b2d02ee003801b1ded029601080b28057022c46a83f103da013ca32802b03fe01d60638059075900ae0158043172e010c0158ab10116010c02a8007005609b477b402b91aa022c1f8804f28ca07b402c802b018d013e396873701161ccc07f80bb00ee01d402c87351a4a029438f870101820364940817f020e013c735836c809f31f46a8804f1abd03663968737011602ec0ef40c18116001c45340bb808601d2052c07500861cb473f80a38e6e022e010800c80ef187c3118d7080eb1cb439a859680d732046a983e91ca9008601082f30042006c35580a2808f036409a402f879607f496680912b8e068a010d14f0041009e79e81108043009c010802f021500860138020805f011c035824b00d6011c0d58407004e00bc23c8120808f011c035c0270686008c3234047804e011cada83eb0cea4ae409040278d4a1a4419783b3004e01ac1f5855b073e4ca437083ae80d7001c023832f07660d9c20891b300ea0f540358077011632ac61e8aef197656f4290826d116222e464e886710f603b42c38ca680ef001c023832f07660d9c20891b300ea0f5403580c100ee31ac63c95bd115e4df41ee8ade80ef0ecc197804700ea0fbc1ea8741064622bc11887ff1f4e142c1308eff0db612aa035cbd1183a2b245f1833f02ce4e2a013c32f109a0c8410380270ea20bc43aa80a4808f02ec2fc80f92b06011c3ac86b9076601aa023c0bb01f2560c03b815f0be6011c2ad8367085e01640038159011e022c6a4874126ea22dc07d833d00c620c414c8eff04ba35920afc6910dd5056605d85f3008e156c1b3842f0e8222e443d80f92b0601dc2e8860509fa1bba07cc0bb0b82453c02385f70bf203e408e800710e2057a07cc00707920da452a80d30d721b74a86933b0be9034e3ae81770ead02ee07c85c1256e0aac382870101a616d43af875b0eae0c9ca8680bb120d03e6ada8007008e056494580d30b860f2c01180db1dee03e452a894f0ed203ec0fe8091036505660b281590d8e1d843ad81770e16034c41d4165800e56d4023834102bf036c77b80f9156209645cb4159ab821704ada8367008e001c0b0948502b21cd4ad941598822036c3a088b1100a3bdc07c91a9066e018c0ac86c305820f1465e415997722e8c01c8bb6808f011c02c873f0b2e1c642e0849b0baa18a4446404785e6011a0a9c727118d04ae375875d02561d6a077c0ef011d053e39b83f303b21d7a0a6c6e70dc200ca04dd5df01361bba0a3c73700aa043a070c7c310f6158a05ec215016657fc66c40b380360032038c01b001a03fc0388b670d863202038c007003600347aa8719017a02cc21e86551d6e3ebc118861d01c2051c76987f5029a3c9428d80711761053621e865504623b4c3fa8eb70c3a3ebc05e8f550d86001c00d800d0e323c9428d8d6300e301c41ac92e4828f001c78a40e1817a02cc21e8eb70c3a195411880070036003478a8729066e3b4c3fa80e10d863c9428c8ba681c3354c28c8772817b02e400d800d1e8d02ce394801b001a051c19b80e101661b0c6808d531986146405e92c081672e9c0598bc081c3051c19b8f2d0e52006c00680e1061a05345e081c71761053600d800d028e0cdc79680e1061a1ca43618d011986358c28d8263017b150c4278859102a4df43fe80bd1da5038605c801b001a03820a3c0070036003478a40e187d21b0c1f2401b88ee010c00d80b90b2d028e01187650215011e227804680af1d94355810a808f442438c80472b0616fc294829911ca10ec06980e105461bb40ad81592556015c2678f5d02ee1d5403540578dce144c3ab8418808f161c89d86db1e96010c0608057008e0fbc28592c6808f051c884875f008e063405141478e123ada060c0c1018a0fb436e8fd281a306543b7400b801603420a2c00b059904fe00591e68277002caed413980164eea09ac00b0c2904ce00590288263002c867412580161db2091c00b0ec50426005936a820b002c9af40cf801622f2065d2350f3248fa05cc6ab01c102ae083845306a9027e2b082870d461b5cae08169013d02963ac817a81430fbc898409f8e5a570436b86a30d11027636e831b0dd500861ce80208107020c031408597561b0c6ae408385e62e2c3618d1280f71d0c45887f700f601f60c5835680f71d0c45887f7272e2bac75f8c9880f301e415f82c31c0501e66f582bb1bd901de2fb85f9063d01d603a806b060a1ae47e982170ddd01d610384190266096a035c333040500f635294e2805714540498104804b03ec012400b80161b0401588b100d500ae00388050105002e005802b07ee003403a800700d622c445d8805111e206c01e85a700f20f5404180770d8e0fec188803280f3)))) (q (q (ReplayFast.packedGroup 6 0x1d3c013815d02b60acc0378061022a165c2a98157007a02a40de93f104ae1df46cd80030f52412a054c2571b39010603c850f00c6018403c8067007a02a4249815d0e2e1c6c2cb81570aa6056c020805f0002376c6f38dc11b621b840e2904b1bd21eb4079404180ce056c031806100f200f40548493008200043a6874f037a03046d984c50dc203f46df40c1807a06f438b871b0b2e154c033815700c6018403c80a90926017c00095110efa4e0c3d4904b1b86374437080f31ba502a60ae87170e36377c287859702ae154c0ad8dc72a3236da01ec06700c201e401e81571b9d00f60ae8de50372000470b80a91c9a1b8472782ef00c603047198041090e04e471e84df007a3912060c0011c2e0bbc25984c11c8a03046d640a98002385c03187190e3612342498e3d1c6628042158dad1e7a03b2033c1091bba388c054806100f2143c03181bd00be1d343a787170e36165c0a885770286465c0898e1d090e386c25980670a16387c3c782e72a9e1e22084c155015301e403180610152124c0208e23000237147068e25038a1b8471380fd85de139409c40a981520a9403080010e321c6c7068e1b140210ac79e8da5205637ba076d02b1bed02a6076807880c301e407687d91b2601e415285531af2361c0e28061000236140ad8d7720961ec43d687f3265602a43708d9701e7139409d40a98002361437580a90cae1b643408d8105d6469481b83151afe360c15b94ba815300043758d851a8e538c01a8d8f07461ddc26e8d8105d6042203cc0791b0e01e405481571af101e600086f10dde02a407980fd0aee055c03c40fd9b9a0a9403185330922371a079c0a900021bbc378874d0e2e1c6c22a80f31af2165c0aa861a81e7018c3a687170e36165c30d81551b9a122c6e440a980021bbc378806301e6115408580a90e9a1c5c38d80fc821703cc3a687170e36361c07ec59702ba186a07cce2f1c62122c6c540f38e9a000437886a5025e0a94a7186ef0a66131a035c2eb00d6360206cc28b1c4102de8dc8df480f302a4031406f800201e46d18d9f05723682035c28b1b0d01360008e111c5237848c18da8807f00fc6c5804d1afd00060358063000201bc05b80d909f252646c586e5023103660008d8d00de02dc372800100c612246c840b7800203e2037c00100de0a1c6c3406f80de000406d80f880df01bc000806b0e9a1c5c07f8467016d01be00080d90e061c043438f3300d600043a682811b2e36546bf832d01b6000403592a91b1e1c6438b8a012ba2362c6c186430d7635c2000c0010e9a01ac1968a01255203cc263400180020a4c70e80010526018c2458e210dce0002033ce1b09823692000c00100c6004c03391ad0982095c6d740678002018c24a848d1c76130412b8da88027039c033400180c601ac38c87030e021c6c38e82b70002004c79e828f05023e2423e806e800303cc00040ed8e2e1c6c07640f38e3601ac38b80ed8a1e165a01fc041007e37c2037c06f01cf0444242848d1b15031e6d78da9091a35d2000c00101ce03b403180f31b2238ec2468e4b05263882000c0e701da018c07989fd00c60a4c1448001018d03ce035874d2552280426340ed80c601ac3a68dab065a36a42458d7481cf039c04382b700d61d3407980fd01da0cb408541198926123c6c8410b80c627d471d40ed8d22018c08580ed022338bc2498d8c82170bf40358901286503f6079808700d61d3407e832d1c7d03f60798293010e01ac3a6832d1c3903ce17e808700c61d3438c871b01e61234243848b01fa38c4265842d08ae007c15740fd8dce03b471a40f381e603e606c8d9481e7018c24286911b1603b617e871b072e0aba073c08700c601ac3a6832d01ce03cc24680ec81e703cc15f8e0b05263812079cdf9052637ba076cd7f057e360a073cdf3057e381a06cc2931b0d01ae19787190e2e01ac19281288003195c6c380011bde122c9df8e1d0efa19b499e95f11c4d01ae035870704f63efa063c28f05261d3414d8d870dce388403184910916386c70e94e31402132a035c32f00d5030626f854e80d701ac19287170e32077a05bcd811b1a197c6cb408f811e018a035c06b001902a6710808f89163872035c06b0e0e3efa035c2870512018c6c38e25092612542468e1b1c424a4470e406380d60c74031406b80c6006c045806a80ef173c54b844f04aa091408c862c80d70524179812c807300ac01c89230c6a018c221800701ae001459e80b7198500e60158005124634fa015c02b000a57fc69f402babfe00ac00380d70c6a00146b58d01167a32040f190f700d611cc3fa881507fa0f54400886101fe358c03b80fc8057001c06b8005009e3b9c6b58d01167a078c239881511b50016003808b01d222c43fb885100720014015808f068a035a047c6c1007100ae05d8005007218d404580e911622144060804f0d822cec0318fe7027a052c2358b22800b00e405d88c3004200ac05e800501b6013c087403981b602ec00380a500722c640548c0c8073029400380bb011603a406c88af0182023c47d8b351e161c8431183250066018c06386c7007211ac590408f805602ec052804f1d7e023a06cc2cb01ad031e0038ac9164e146c8708aee8183030425c808a818302ec0158021009e022c06d80e91176206c060808f01522bfc47d88010dae) (ReplayFast.packedGroup 6 0x32fc19c80011aa2018c01e802f22ae0a849d48307008e08441168517009a03fc3118fe910c6201c2e89575077d00f602787330b7e171407f8003043235a2017c3c9151a00bc05880c5013a0a442d1402fa6760ca41e482e1018607c40504001951a10240578001197e00bc0038c31167200040018a8d08120ce43618bbb0792161c69d80ab046217d2000ca8d081202bc36a8735000e010429785f30506570401e85bb0002554a020c04107a2077a013cb39020e34ec01385911ad1009e59c81071a76040c15b81e3004e1fec3fb87c310f620541fe840105da01840018fd71e9d01865438f4f0c0e17442ed85d9053d009e59c8061020e34ec07d81e3197e4e5c118802710fe181c2e8834102c2029c534860d18f9009e65f852910361f141fe840107aa0f5c1888c7d0e6e019416f802722ea577a032c5bf010e194408640619672041c69d81e3000632fc0b393970462161c6a890f90ba6147443795c51036202c0438401134e52f202fc61d11c500c62e1810d035100b6293831d0a4e0184672808b01d222c43fb800717de00b4376823100f900b601688b1100a1fdc0038bef19ca275c0188cdf0d8a017c5be4031800a047c36985cf0dda00c403b402d805a3392030c00519c9017e6428025a72e4e8411880248003000415e405380021052028c0010695013600080be808f000410540458002083a020c0012c0500fe0008088807b00044bc403b800235ea01ac001263d009e0009560803f000495b401d80021c52008c0010ea5002e8c68b70800757fc0058003017602e4008918d0109004600580030176463405c86c5175e1b045d5400f8a4a0492006c0f5075a03c2001c00f0022000c006800f03e500462ca8002801f00142c88002801b010c6af4003abfe003c0018cef001e001c5f88afb1d7e02f467680db0d8233a435585870b1210c4039823100f5000e0018d5b001e02cc3f040038006003465786c305e62db2006c003195e1b046554003800e000c5628c23001e051c00640038672000c11893970ff621ec0088b2d03c61fe41ea83d718e2440c75a4011a72e1ff445d800f01d20032001c0030017002c40840038006004400240038006051c002800311e22c9c3628aaf0b0e0c9458f8083002a00cc59480138d8e0d92001c00f00060d6c635401181b646248e0400f8042003caff8810801f0084aff800b85e63cda001c363001900060078d87001e000c38d871700223634031800b1b16120c6c8860f0b2e15cc6bc80e71b2a1b846cb84e300023614177855302ba056c6be80471aed002e007800b0fb235e2005c7190e36003c0088d8d00ca00046c2800b0026130402984bb0dde364422b91a100d635fc6c784d300023614001801d05fe360c2be87590fe605146c4401d800600043a782b70bea0b7408281b506d5004e005800f000236146ba80131b2e0bbc02291a11afd004e6ba87190e3600046c2874d0e9e1b84265842d1e7a009c0098d7e8017003c38d87190e9a04740088d8d00ca00046c280030de21bac25985131b1e178426d8d890016361c0ae8d7c8027011417582e91b0207a46c1400f801e004600187170e3600442b7860f0b2d004600180010de21bbc2b78454801f018c00180010e2e1c6c00e8013001e12442438e3b1c22183c37085971c8215cc1778dc9002237cc0228da9096e38e470e84df02ba033c6f040118026121c1488e1c801f018c009871b0006000438b80f91c1e38bc30786e10b2e38dc2a9857305de138c6e389c51baa371c0008e0f0dc238dc1778003001e00fc6f88163019e01141fb8ddf01a2369a007c0011c1e1b8471b82ef00061c6c38e800f1b4e014400882b701320c5447b87f11cf636da008c0510022575c0cd8f94801f1d3438c871d010e095c26682b70b6210a4007401d80021c6438d871d003a384400f84c11b52095c15b82c30afe37ca00fc0011c221c6c38c874d023a000c38b86f10dde38ec00f85970aa615cc6e48035099638e4269803b1bfe3a1c0998e29037217840648de080770a2c70e40358e3638ec00086ef00c6000c38c842d0976023c08b8f3d1b5205746dc80b71bc2035401a401f80021bbc38d87190e9a047403180030c22378400f8e39085a12ec08b8f3d01aa36a46dc80b7006b17840c4804c803f000c3088de10c0238ec00086ef1c22017c269929b108604fc3ac8e28803b1c6438d874d023a017c03180030002122c00e850f0c224e6400f856b1c8600d426d803d007637d201ec0351bc6000470a80030e321c748a583df00161784715403b9bc6000470a805f00064efc00587851c561fcc2f0830f0afa0f7c1578e08803f378c0008e1500061c6438d842d0976045c79e8dab01aa36ec6fa85e103121a4c715401d8e36018c24580030e2e165c2b9801d1b9a018c24580010dde1bc400180d91c023a1c3ac8e2a803b1c5c38d87190e9a0474031848d0006165c2b980010a2612cc260801d0dd638640638dd11c8e178401d84db1c5a0bb40e18138803b13042598513000613b438b871b0e321d3408e801d0b2e15cc2a987010e9e1c7437080d30a8246f42fe830b01ee0b9c0d7801f0ede281426d811504ea04e43be843708b6208caab401f8002384c7248dcb1bb20bbc27189c480071c6c38c804100ce1c14380871700f2143c129842b1e7a13049e7801f0002)) (q (ReplayFast.packedGroup 6 0x1efc02a8019003a4e5c1a88ca719761bec37e833b001d007601080090016001c4b58bf5117e2f8c20095c90c160bb41ed84ff02090066010800700120d5c48b8bf4802f001404580e911621fdc3df800b0042001c00480fb0f420d5c29a8bf515922f8c1dc8002802b00341268241000a004c1d8808b0da604dc3e74013800a164404583a3001a093c11880e911621fdc0058021000e0024040807f11f625bc1ab837b08c1003600285cb05e6022c07488b7106201542c3806300120054009805b0019004e8448a43075e097453f400d800a172c0458587002a119c15b801904e6007400b800d0512004a00ec00501160e8c02a80630a9a03940a680ca801b001400c8591000a022c369867304ee0e8c006814112a5003600286d3011609cc1d8800d01260a1200cc08b074622d200ad1d50115004e045805500c60e8c08084c1072900361d1800b00420a541398097006d002e00f800b0d86029404580e9116220143fb8021000e0024009800d17ea00945c0400d8026018c00580a50012028c00280270892114404580e9116e222445888050fee01541b18007001a24cc5a5892d0ce64e5c19c8925005201240e78bb70e42188c3f1851701ba0074319820d047a1f4c99e812314c6117c3324013814a00240068b70801700840528009011601540038cfb01ae002c5dc83ab1979002e0528009150a001c06b802119f6002c2e88005011603a445d881b1162201402a8cbd124a03ec0e78d6d0e42005400185f30026353c1ea802c802b0294004802119f6001c06b80631ace32f4002808b01d222c43fb9397046608dc00585d1150a2a0401384491176206c45c887b100a01541b18599254e181c30282c5058201340f084ff07f652f407583d902d601a46a7851f0031002e0028587001600840528009011601540038cdf182e353c3618ba30756329a005c08b0aa6005400480a5006235b46b28007185a1c8c002808b01d222c443388af0066000c937851d0d861ad4870800a80670014045802708a2112400480a514fe19cc6b68007185a028c07488b1100a14a41a080451976058401f918f176d00c60138063014600142248451087a022c07488b7106201542e6926d09fa0ebc339801128c63ad43ad82290d8e024433d805f03c900b604580e9115e216c45b888900aa018c23283bb0ad2098409790fc804f009c002805d0a5614a42e68e99000a173484484b50e261c2c0458095076209cc9ce82b1045d009e00285cd2112009c1cc852b00b9009e11880a50012022c07488b10fee001c1a793971ded007e2c88004803304c41244013a1e60ff40b081dd0061003e07488af10b622dc444805506c6119498086610cca159c17c82690f5e0e42006d18d000900260318313075203a445888050fee015400680130d8200240128ca90b0e1f5c65084431101002600c86c10026003c18983a901d222c43fb800d0c6a14d4579890516464e5c0048231019a09e48ea863300a5006601e831303021b04009800f075203a445887f700aa00346548a4904da4e5c9d08d23046203ec294802680271b0400f8313075203a445887f7001a004c4ef93a10059004e00f83a901d222c44288063142e003c18987f700aa003407d8013272e00d2009c0fb003e0ea400682310032018c0068905064a47540198013167500d6650802d053210f4440402d8fae2bca00fc00f0752015431a802d0d82007c646873700b2043c036402d875203a445887f706264e8407d939704620ce40c08723001e1704457800d0c7a1dcc28b9087000a009e135808d0e6e011c1d18325028200cc16f80930d71007e2e0801f0019003e18983a901d222c43fb88af0006009c9cb802d0c7a003a016c313075203a445887f7004e2014006802510a2018c0018fe7000a00d41d4831301d222c44028167297a0a841d4800d0b0e03a445887f706264e5c1189157005a1b042c881471a9500d63608b1d0b0e2c8a013c6c106260ea407488b100aa00d407d89df0462003445b80270b0e018c44487f7138632a41a987230df60c948ea8cc1007600ca01ac00d0752015407488b7004e161c03188890da600d436089c319521c8c19291d5198200cc30f803b88ca0f3201ac00d0752015407488b10626009c2e58231110210f474c82db0021009e1d480e91162214403180031fce009a00bc5cb2112005a006c0210019003e3918296801b001c00683d306120012006c9390d8a0d7431a83a9001a1b140028063024e14e439b800701d222dc44488af00aa01043fb80ad0d820f9c77b893b0e42187c19c9397274208ec11a90e101f6145c06e86d3137601443398037006a053c01d859901be1e6c01986c70cf6198422f800e8077018c39b800303822e9407586d50076013604887ee808322c407483a8807b161c00240278d823282006c7370ab207b41f8946500e90006546800100b2171c01381fb0b22013c2879465001a163a013c001167201640018027007a32fa013c591000335a402680610a52010459c85c1000e30c40008cfd00220f4c65f8027274203843fd406180822ce42e08001000e30c469d810700220f4c0048d51220e32fa026c003000235a40038c31197e013459c820512ae34ec2c38d512abe43e2026cd71076a3bea01ec007186234ec017c04f016900060ef8d710ed631f400f80071862) (q (ReplayFast.packedGroup 4 0x160e78319064a027c00486c3002d000636080050001007e00284a0803b001455b4019800a2e7200bc005128d00560028b76802700145b34011800a2e9a005c00516a1002600280110012002c6808a9f00ad004600280090016340454f840a80130014000800b1a0200240ef8011064200e2008c00510ee077a007c00503bd002e002800b001e010c6b5400f800a330c00380d700122cf40f1800f1a7e0fa402790a512ae441c3fb80031aa620542f988c0801f02e4005c00500023c3c0028cc3001635ac2c8800500b2000c00380d700122cf40178d3e8017002c0028009167a00041fb86010056078c6618c81095e029c1fe816102ce2064001887b0399002e002800701ae002459e800107ee1804015858703c6330c54f83f100160f541f98a6902c2059c285800301be0d043ac809a8017001439b88011d6a1d7407f85d10d8e00146a987270002181c43c888700c6012c3344009800a002454f800b05e61d94006c6ab00e1002e00280010d8a0ed45e04009800a126c1da81de800b001400585cb0012008400383d30021002600980050b22002c0458587001a093c12083a3049a08c407488b10fee018c15b8007001203bc00b86d3002a19cc0b09485078e003c564939715dd003e0048239000e03a445887f701de22ec40d88b910f6) (ReplayFast.packedGroup 2 0x63b9c00480010036000eaff8009000e004400186c30015000e008800500461b0c0078015002602e489d80e30936013c36d851300061da2002c011000a0034007401185e60002001c019009e001c00f801d1caa02d400885f30005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37058 : (runProg 6 (evenMask 217) (s37058,get4 s37058 0) p37058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h93 h100 h102 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,Z7040,(R u1 Z4 1)⟩,⟨Z800,(R Z4488 u100 100),(R Z7650 u28 28),Z800⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5357 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6430,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,Z7152,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R Z4677 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1817,(R Z5504 u117 117),Z1817,Z1817⟩,⟨Z2658,(R Z6741 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z450,Z4104,Z7271,Z450⟩,⟨(R u71 Z1163 71),Z4986,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2052 u8 8) u38 38),(R Z5648 u117 117),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u121 Z2949 121),(R Z6818 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z652,(R Z4315 u93 93),Z7456,Z652⟩,⟨Z1379,Z5241,Z1379,Z1379⟩,⟨Z2241,(R Z5978 u68 68),Z2241,Z2241⟩,⟨Z3353,Z6902,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,Z7071,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4563,Z7711,(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5393 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6550 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3833,(R Z7178 u28 28),(R u7 Z310 7)⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨Z1885,(R (R Z5547 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u84 Z2696 84),(R Z6759 u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u76 Z480 76),Z4215,Z7313,(R u76 Z480 76)⟩,⟨(R u84 Z1219 84),Z5023,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),Z5753,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R (R Z6840 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z687,Z4364,Z7505,Z687⟩,⟨Z1427,Z5278,Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),Z6054,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,Z6933,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7099,(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z4599,(R Z7753 u28 28),(R u84 Z891 84)⟩,⟨Z1715,Z5433,Z1715,Z1715⟩,⟨(R u54 Z2573 54),Z6650,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z330 71),Z3875,Z7201,(R u71 Z330 71)⟩,⟨(R u54 Z1083 54),Z4942,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u102 Z1963 102),(R (R Z5577 u93 93) u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6781 u68 68),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4240 u117 117),(R Z7356 u28 28),(R u76 Z525 76)⟩,⟨(R u57 Z1250 57),(R Z5194 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5789,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6860 u68 68),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4407 u93 93) u117 117),Z7583,(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5308 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6174,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3454,Z6965,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3721,Z7126,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z4636 u117 117),Z7817,Z917⟩,⟨Z1770,Z5474,Z1770,Z1770⟩,⟨Z2634,(R (R Z6721 u28 28) u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z401 1),Z4071,Z7240,(R u1 Z401 1)⟩,⟨(R Z1126 u118 118),Z4961,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z5620,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2910 120),(R Z6798 u68 68),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z599,Z4283,Z7412,Z599⟩,⟨Z1340,Z5216,Z1340,Z1340⟩,⟨Z2209,(R Z5828 u117 117),Z2209,Z2209⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6885,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z768,Z4451,Z7613,Z768⟩,⟨Z1564,(R Z5333 u93 93),Z1564,Z1564⟩,⟨(R Z2426 u63 63),Z6322,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3503,(R Z6998 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,Z7045,(R u1 Z10 1)⟩,⟨Z804,(R Z4496 u100 100),Z7665,Z804⟩,⟨Z1638,Z5374,Z1638,Z1638⟩,⟨(R (R Z2478 u46 46) u64 64),Z6474,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R Z268 u8 8),Z3789,Z7157,(R Z268 u8 8)⟩,⟨(R u84 Z1003 84),Z4686,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1824,(R Z5514 u93 93),Z1824,Z1824⟩,⟨Z2662,(R Z6746 u68 68),Z2662,Z2662⟩⟩,⟨⟨Z460,Z4115,Z7276,Z460⟩,⟨(R u71 Z1171 71),(R Z4994 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2058 102),(R Z5667 u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2955 121),(R Z6822 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4331,Z7463,Z663⟩,⟨Z1387,(R Z5249 u100 100),Z1387,Z1387⟩,⟨(R u108 Z2274 108),(R Z5994 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,(R Z6907 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7077,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4570,(R Z7733 u28 28),(R u65 Z853 65)⟩,⟨(R u1 Z1678 1),(R Z5399 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),Z6574,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3840,Z7183,(R (R u7 Z317 7) u8 8)⟩,⟨Z1041,(R Z4925 u100 100),Z1041,Z1041⟩,⟨Z1897,(R (R Z5555 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u120 Z2703 120),(R Z6764 u68 68),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z485,Z4226,Z7325,Z485⟩,⟨(R u120 Z1223 120),Z5031,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2115 121),Z5762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z699,(R (R Z4374 u93 93) u100 100),(R Z7523 u28 28),Z699⟩,⟨(R u84 Z1431 84),Z5285,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2325,Z6074,Z2325,Z2325⟩,⟨Z3422,Z6939,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,Z7105,(R u1 Z43 1)⟩,⟨Z899,(R Z4608 u117 117),(R Z7760 u28 28),Z899⟩,⟨(R u102 Z1743 102),(R Z5439 u117 117),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2589,Z6670,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z362 71),Z3939,Z7210,(R u71 Z362 71)⟩,⟨(R u54 Z1095 54),Z4946,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5592 u100 100),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2837,(R Z6785 u68 68),Z2837,Z2837⟩⟩,⟨⟨Z535,Z4253,Z7370,Z535⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),Z5796,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3117 108),(R Z6864 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4416 u93 93),(R Z7591 u28 28),(R u71 Z733 71)⟩,⟨(R u126 Z1541 126),Z5317,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6206,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R Z6972 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,(R Z7131 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z4650,Z7832,(R Z938 u20 20)⟩,⟨Z1787,Z5481,Z1787,Z1787⟩,⟨Z2643,(R Z6726 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u65 Z418 65),Z4083,(R Z7250 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z4969 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5626,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),(R Z6804 u68 68),(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨Z615,Z4288,Z7418,Z615⟩,⟨Z1361,(R Z5222 u93 93),Z1361,Z1361⟩,⟨(R Z2214 u44 44),Z5841,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨(R Z782 u8 8),Z4462,Z7618,(R Z782 u8 8)⟩,⟨Z1585,(R Z5338 u93 93),Z1585,Z1585⟩,⟨Z2431,Z6346,Z2431,Z2431⟩,⟨Z3519,Z7007,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7050,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4508 u100 100),Z7680,(R u1 Z817 1)⟩,⟨Z1646,Z5380,Z1646,Z1646⟩,⟨(R u108 Z2487 108),Z6506,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u102 Z288 102),Z3806,Z7162,(R u102 Z288 102)⟩,⟨(R u84 Z1011 84),(R Z4695 u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1831,(R (R Z5522 u93 93) u100 100),Z1831,Z1831⟩,⟨Z2666,(R Z6750 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R Z464 u12 12),Z4195,Z7290,(R Z464 u12 12)⟩,⟨Z1182,(R (R Z4998 u100 100) u117 117),Z1182,Z1182⟩,⟨(R u102 Z2071 102),(R Z5681 u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2962 121),(R Z6830 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4350,Z7469,(R (R Z678 u30 30) u46 46)⟩,⟨Z1391,(R (R Z5254 u100 100) u117 117),Z1391,Z1391⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6010 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3378,Z6912,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,Z7082,(R u65 Z31 65)⟩,⟨Z864,Z4583,(R Z7743 u28 28),Z864⟩,⟨(R u65 Z1695 65),Z5406,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6610,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3859,Z7191,(R u71 Z321 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4931,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),(R Z5564 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u54 Z2722 54),(R Z6771 u68 68),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z512,Z4231,Z7336,Z512⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5037,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2123 121),Z5769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),(R Z6849 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z703,(R Z4391 u93 93),Z7541,Z703⟩,⟨(R u76 Z1436 76),Z5290,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2336,Z6110,Z2336,Z2336⟩,⟨Z3428,Z6946,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7110,(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z4623,Z7789,(R u84 Z904 84)⟩,⟨(R u102 Z1756 102),Z5464,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2608 u118 118),(R Z6713 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z369 71),Z4054,Z7220,(R u71 Z369 71)⟩,⟨Z1107,(R Z4952 u93 93),Z1107,Z1107⟩,⟨Z1977,Z5610,Z1977,Z1977⟩,⟨(R Z2848 u56 56),(R Z6790 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4263,Z7381,(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5206,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2187,Z5805,Z2187,Z2187⟩,⟨(R u126 Z3209 126),(R Z6869 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4430,(R Z7596 u28 28),(R u71 Z742 71)⟩,⟨(R u126 Z1546 126),Z5321,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨Z3475,Z6980,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3752,Z7138,(R (R Z164 u8 8) u20 20)⟩,⟨Z943,(R Z4658 u117 117),Z943,Z943⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨Z2647,(R Z6731 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z427 65),Z4092,(R Z7256 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z4974 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5632,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),(R Z6809 u68 68),(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨Z625,Z4294,Z7436,Z625⟩,⟨Z1368,(R Z5229 u93 93),Z1368,Z1368⟩,⟨(R u108 Z2221 108),(R Z5858 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z790 76),(R Z4474 u100 100),Z7625,(R u76 Z790 76)⟩,⟨(R u127 Z1597 127),Z5344,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2438,Z6370,Z2438,Z2438⟩,⟨Z3547,Z7019,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7058 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4559,Z7705,(R u1 Z825 1)⟩,⟨(R Z1657 u128 128),(R Z5386 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u108 Z2498 108),Z6526,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u102 Z293 102),Z3823,Z7170,(R u102 Z293 102)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z4704,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R Z1842 u44 44),(R Z5543 u93 93),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2680,(R (R Z6754 u28 28) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z473,(R Z4200 u93 93),(R Z7297 u28 28),Z473⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),Z5015,(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨(R u57 Z2086 57),(R (R Z5694 u100 100) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6834 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z682,(R Z4354 u117 117),Z7481,Z682⟩,⟨(R u84 Z1422 84),Z5272,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z7092,Z35⟩,⟨Z882,Z4592,(R Z7748 u28 28),Z882⟩,⟨(R u65 Z1703 65),(R Z5421 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z6630,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z326 71),Z3863,Z7195,(R u71 Z326 71)⟩,⟨Z1077,Z4937,Z1077,Z1077⟩,⟨(R u102 Z1955 102),(R Z5570 u93 93),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u54 Z2729 54),(R Z6776 u68 68),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R Z518 u12 12),Z4236,(R Z7343 u28 28),(R Z518 u12 12)⟩,⟨(R u57 Z1242 57),Z5045,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5775 u117 117),Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R Z6855 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4400 u93 93),Z7577,(R u7 Z710 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5299 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2346 u125 125),Z6142,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3445,Z6960,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,Z7120,(R u65 Z71 65)⟩,⟨Z908,Z4628,Z7801,Z908⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨Z2619,(R Z6717 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),Z4063,Z7230,(R u1 Z389 1)⟩,⟨Z1116,Z4957,Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z5615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2858 120),(R Z6794 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4275,Z7403,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1336,Z5212,Z1336,Z1336⟩,⟨Z2204,(R Z5819 u117 117),Z2204,Z2204⟩,⟨(R u127 Z3257 127),(R Z6876 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4442,Z7609,(R u71 Z749 71)⟩,⟨Z1555,(R (R Z5328 u93 93) u100 100),Z1555,Z1555⟩,⟨Z2406,Z6270,Z2406,Z2406⟩,⟨Z3493,Z6987,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,Z7147,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),Z4673,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1813 u100 100),Z5494,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,(R Z6737 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z436,Z4099,Z7266,Z436⟩,⟨(R u7 Z1148 7),Z4982,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5638,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z6813 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R Z4300 u117 117),(R Z7445 u28 28),Z647⟩,⟨Z1374,(R Z5235 u100 100),Z1374,Z1374⟩,⟨Z2226,(R Z5962 u68 68),Z2226,Z2226⟩,⟨Z3339,Z6898,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z796 76),(R Z4482 u100 100),(R Z7644 u28 28),(R u76 Z796 76)⟩,⟨Z1614,(R Z5348 u117 117),Z1614,Z1614⟩,⟨(R u127 Z2443 127),Z6394,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3566,Z7030,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7041,(R u1 Z5 1)⟩,⟨(R u76 Z801 76),(R Z4490 u100 100),Z7653,(R u76 Z801 76)⟩,⟨Z1633,(R Z5358 u100 100),Z1633,Z1633⟩,⟨Z2463,Z6450,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,Z7153,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R Z4678 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,(R Z5511 u93 93),Z1819,Z1819⟩,⟨Z2659,(R Z6742 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z457,(R Z4106 u117 117),Z7272,Z457⟩,⟨(R u71 Z1165 71),(R Z4987 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),(R Z5664 u100 100),(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2951 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4318,Z7459,Z653⟩,⟨Z1384,Z5242,Z1384,Z1384⟩,⟨(R u108 Z2269 108),(R Z5982 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3355,Z6903,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,Z7073,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z4564,Z7712,(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5395,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z6558 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3835,Z7180,(R u7 Z314 7)⟩,⟨Z1032,Z4922,Z1032,Z1032⟩,⟨(R Z1893 u38 38),(R Z5549 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2697 120),(R Z6761 u68 68),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u76 Z481 76),Z4216,Z7320,(R u76 Z481 76)⟩,⟨(R u84 Z1220 84),(R Z5025 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),(R Z5757 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z692,(R Z4370 u93 93),Z7513,Z692⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5279,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6058,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3413,Z6935,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7100,(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z4600,(R Z7754 u28 28),(R u84 Z892 84)⟩,⟨Z1726,Z5434,Z1726,Z1726⟩,⟨Z2576,Z6654,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z331 71),Z3881,Z7202,(R u71 Z331 71)⟩,⟨Z1088,Z4943,Z1088,Z1088⟩,⟨(R u102 Z1965 102),(R (R Z5582 u93 93) u117 117),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6782 u68 68),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4246,(R Z7357 u28 28),(R u76 Z526 76)⟩,⟨(R u121 Z1265 121),Z5195,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5790,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6861 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4408 u93 93) u117 117),(R Z7588 u28 28),(R u7 Z722 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5313 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6190,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z6966,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,Z7127,(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4642,Z7821,Z928⟩,⟨Z1771,Z5475,Z1771,Z1771⟩,⟨Z2635,(R Z6723 u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z402 1),(R Z4074 u100 100),Z7241,(R u1 Z402 1)⟩,⟨(R Z1127 u118 118),(R Z4962 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),(R Z5621 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2911 120),(R Z6799 u68 68),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z602,Z4284,(R Z7413 u28 28),Z602⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨(R Z2210 u44 44),(R Z5833 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,Z6886,Z3317,Z3317⟩⟩,⟨⟨Z774,Z4452,Z7615,Z774⟩,⟨(R Z1578 u63 63),(R Z5334 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2427 u63 63),Z6330,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3505,(R Z6999 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7046,(R u1 Z12 1)⟩,⟨Z808,(R (R Z4498 u100 100) u117 117),Z7671,Z808⟩,⟨Z1640,Z5375,Z1640,Z1640⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6486,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3795,Z7158,(R (R Z269 u8 8) u38 38)⟩,⟨(R u84 Z1005 84),Z4687,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1825,(R Z5515 u93 93),Z1825,Z1825⟩,⟨Z2663,(R Z6747 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R Z461 u12 12),Z4116,Z7277,(R Z461 u12 12)⟩,⟨(R u71 Z1172 71),(R Z4995 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R (R Z5668 u100 100) u117 117),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u121 Z2956 121),(R Z6823 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4342,Z7466,(R (R Z675 u30 30) u46 46)⟩,⟨Z1388,(R Z5250 u100 100),Z1388,Z1388⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5998 u68 68),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3373,Z6909,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7079,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4571,(R Z7734 u28 28),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5401,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6582,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3841,Z7187,(R u71 Z318 71)⟩,⟨Z1046,Z4927,Z1046,Z1046⟩,⟨(R u102 Z1898 102),(R Z5560 u93 93),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6766 u68 68),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z486,Z4228,Z7327,Z486⟩,⟨(R u120 Z1224 120),(R Z5032 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2117 121),Z5763,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R (R Z6846 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z700,(R (R Z4375 u93 93) u100 100),(R Z7524 u28 28),Z700⟩,⟨(R u76 Z1432 76),Z5286,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2330,Z6082,Z2330,Z2330⟩,⟨Z3424,Z6940,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z7106,(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z4614,(R Z7761 u28 28),(R u84 Z901 84)⟩,⟨(R u102 Z1744 102),(R Z5444 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2596,Z6682,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z363 71),Z3947,Z7212,(R u71 Z363 71)⟩,⟨Z1103,Z4947,Z1103,Z1103⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z5594 u100 100) u117 117),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2838,(R Z6786 u68 68),Z2838,Z2838⟩⟩,⟨⟨Z538,Z4255,Z7377,Z538⟩,⟨(R u121 Z1277 121),Z5202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2173 108),(R Z5798 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3119 u128 128),(R Z6866 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4422 u100 100),(R Z7592 u28 28),(R u71 Z736 71)⟩,⟨(R u126 Z1542 126),Z5318,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6210,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3471,Z6973,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3738,(R Z7132 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z4654,Z7835,(R Z940 u20 20)⟩,⟨Z1788,Z5482,Z1788,Z1788⟩,⟨Z2644,(R Z6728 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z421 65),Z4084,(R Z7251 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z4971 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5627,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6806 u68 68),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨Z618,Z4289,Z7421,Z618⟩,⟨(R Z1363 u28 28),(R Z5225 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2216 108),(R Z5848 u117 117),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4463,Z7621,(R (R Z783 u8 8) u12 12)⟩,⟨(R u127 Z1586 127),(R Z5340 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2433 127),Z6354,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3521,Z7009,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z7051,(R u1 Z16 1)⟩,⟨(R u1 Z819 1),Z4554,(R Z7689 u28 28),(R u1 Z819 1)⟩,⟨(R Z1654 u128 128),Z5382,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2489,Z6510,Z2489,Z2489⟩⟩,⟨⟨(R u102 Z289 102),Z3818,Z7164,(R u102 Z289 102)⟩,⟨(R u84 Z1014 84),(R Z4696 u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1834,(R (R Z5525 u93 93) u100 100),Z1834,Z1834⟩,⟨Z2668,(R Z6751 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z467 76),Z4196,Z7293,(R u76 Z467 76)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5000 u100 100),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u120 (R u102 Z2072 102) 120),(R (R Z5683 u100 100) u117 117),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u121 Z2963 121),(R Z6831 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z679,Z4351,Z7471,Z679⟩,⟨Z1392,(R Z5256 u100 100),Z1392,Z1392⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6018 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3380,Z6914,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,Z7084,(R u65 Z32 65)⟩,⟨Z869,Z4584,(R Z7745 u28 28),Z869⟩,⟨(R u65 Z1698 65),(R Z5408 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z6618,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z3860,(R Z7192 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4932,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z1951 102),(R Z5566 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u54 Z2723 54),(R Z6772 u68 68),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R Z514 u12 12),Z4232,Z7337,(R Z514 u12 12)⟩,⟨(R u120 Z1228 120),(R Z5038 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2125 121),(R Z5770 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6850 u68 68),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z704,(R Z4394 u93 93),Z7559,Z704⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5292,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2342 u125 125),Z6126,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,(R Z6949 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,Z7111,(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z4624,Z7797,(R u84 Z905 84)⟩,⟨(R u102 Z1757 102),Z5465,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2611 u118 118),(R Z6714 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z370 71),Z4055,Z7222,(R u71 Z370 71)⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5611,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6791 u68 68),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4266 u100 100),Z7398,(R u76 Z578 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5208 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2189,(R Z5812 u117 117),Z2189,Z2189⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6872 u68 68),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4431,Z7605,(R u71 Z745 71)⟩,⟨(R Z1547 u93 93),Z5322,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2402,Z6230,Z2402,Z2402⟩,⟨Z3488,Z6983,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3756,Z7140,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z945 84),(R Z4660 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1803,Z5488,Z1803,Z1803⟩,⟨Z2648,(R Z6732 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z428 65),Z4094,Z7258,(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5633,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z6810 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z629,Z4295,Z7437,Z629⟩,⟨Z1369,(R Z5230 u93 93),Z1369,Z1369⟩,⟨(R u108 Z2222 108),(R Z5864 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,Z6894,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z791 76),(R Z4475 u100 100),Z7630,(R u76 Z791 76)⟩,⟨(R u127 Z1598 127),Z5345,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2439 127),Z6374,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3550,Z7020,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7061,(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4560,Z7706,(R u1 Z827 1)⟩,⟨(R Z1658 u128 128),Z5390,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2504 u128 128),(R Z6538 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z294,Z3824,Z7172,Z294⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4714 u117 117),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1843 u44 44),(R Z5544 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6756 u68 68),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z476,Z4204,Z7299,Z476⟩,⟨(R u120 Z1212 120),Z5016,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z5696 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6837 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z683,(R Z4355 u117 117),(R Z7491 u28 28),Z683⟩,⟨(R u76 Z1423 76),(R Z5273 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2306,Z6034,Z2306,Z2306⟩,⟨Z3386,(R Z6922 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,Z7095,(R u1 Z36 1)⟩,⟨Z884,Z4594,(R Z7749 u28 28),Z884⟩,⟨(R u65 Z1704 65),(R Z5424 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2566 54),Z6634,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z327 71),Z3864,Z7197,(R u71 Z327 71)⟩,⟨Z1079,(R Z4938 u93 93),Z1079,Z1079⟩,⟨(R u102 Z1957 102),(R Z5572 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2735,(R Z6777 u68 68),Z2735,Z2735⟩⟩,⟨⟨Z519,(R Z4237 u117 117),Z7345,Z519⟩,⟨(R u57 Z1244 57),(R Z5047 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,Z5777,Z2145,Z2145⟩,⟨(R u121 Z3059 121),(R Z6856 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4403 u93 93),(R Z7578 u28 28),(R u7 Z713 7)⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z6150,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3716,Z7121,(R Z87 u68 68)⟩,⟨Z909,Z4630,Z7802,Z909⟩,⟨Z1766,(R Z5469 u117 117),Z1766,Z1766⟩,⟨Z2620,(R Z6718 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),(R Z4066 u93 93),Z7231,(R u1 Z392 1)⟩,⟨Z1119,Z4958,Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5617,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6795 u68 68),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4278,Z7404,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1337,Z5213,Z1337,Z1337⟩,⟨Z2206,Z5821,Z2206,Z2206⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6881 u68 68),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4447,Z7610,(R u71 Z751 71)⟩,⟨Z1556,(R Z5330 u93 93),Z1556,Z1556⟩,⟨Z2408,Z6306,Z2408,Z2408⟩,⟨Z3498,(R Z6993 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,Z7149,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),Z4674,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1814 u100 100),(R Z5495 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,(R (R Z6738 u28 28) u68 68),Z2655,Z2655⟩⟩,⟨⟨Z440,Z4100,Z7267,Z440⟩,⟨(R u7 Z1149 7),Z4983,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5639 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z6815 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4306,(R Z7446 u28 28),(R Z649 u93 93)⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨Z2230,(R Z5966 u68 68),Z2230,Z2230⟩,⟨Z3341,Z6899,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z797 76),(R Z4483 u100 100),(R Z7645 u28 28),(R u76 Z797 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5350,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),(R Z6410 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3569,Z7037,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7042,(R u1 Z6 1)⟩,⟨(R u76 Z802 76),(R Z4492 u100 100),Z7654,(R u76 Z802 76)⟩,⟨Z1635,(R (R Z5359 u100 100) u117 117),Z1635,Z1635⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6454 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,Z7155,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4680 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1821,(R Z5512 u93 93),Z1821,Z1821⟩,⟨Z2660,(R Z6743 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z458,(R Z4108 u117 117),Z7273,Z458⟩,⟨(R u71 Z1167 71),Z4989,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2054 u8 8) u38 38) u56 56),(R Z5665 u100 100),(R (R (R Z2054 u8 8) u38 38) u56 56),(R (R (R Z2054 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2952 121),(R Z6820 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,(R Z4322 u100 100),Z7461,Z654⟩,⟨Z1385,(R Z5243 u117 117),Z1385,Z1385⟩,⟨(R u108 Z2271 108),(R Z5986 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3357,Z6904,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7075,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4567,Z7718,(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),Z5397,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),(R Z6562 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3837,Z7181,(R u7 Z315 7)⟩,⟨Z1036,(R Z4923 u93 93),Z1036,Z1036⟩,⟨(R Z1894 u38 38),(R Z5552 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6762 u68 68),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u76 Z482 76),Z4220,(R Z7322 u28 28),(R u76 Z482 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5029,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2105,Z5759,Z2105,Z2105⟩,⟨(R u57 Z3022 57),(R (R Z6842 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z693,(R Z4371 u93 93),Z7515,Z693⟩,⟨(R u84 Z1429 84),(R Z5281 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,(R Z6936 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7101,(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z4602,(R Z7757 u28 28),(R u84 Z894 84)⟩,⟨(R Z1734 u38 38),Z5437,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u54 Z2579 54),Z6662,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3915,Z7207,(R u71 Z332 71)⟩,⟨(R u54 Z1089 54),Z4944,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u102 Z1968 102),(R Z5588 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6783 u28 28) u68 68),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4247,(R Z7359 u28 28),(R u76 Z529 76)⟩,⟨(R u121 Z1270 121),(R Z5196 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5791,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6862 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4414 u93 93),(R Z7589 u28 28),(R u7 Z723 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5314,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6194 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z6968,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R Z7129 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,Z4643,Z7825,Z932⟩,⟨Z1773,Z5476,Z1773,Z1773⟩,⟨Z2637,(R Z6724 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u1 Z405 1),Z4081,Z7243,(R u1 Z405 1)⟩,⟨(R Z1128 u118 118),(R Z4966 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z5623,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2914 120),(R Z6800 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z605,Z4286,Z7415,Z605⟩,⟨Z1355,(R Z5218 u117 117),Z1355,Z1355⟩,⟨(R Z2212 u44 44),Z5838,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z4456 u117 117),Z7616,(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1579 u63 63),(R Z5335 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,Z6338,Z2429,Z2429⟩,⟨Z3506,Z7002,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,Z7047,(R u1 Z13 1)⟩,⟨Z811,(R (R Z4500 u100 100) u117 117),Z7672,Z811⟩,⟨Z1643,Z5376,Z1643,Z1643⟩,⟨(R u108 Z2481 108),(R Z6494 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3799,Z7160,(R (R Z270 u8 8) u38 38)⟩,⟨(R u84 Z1007 84),Z4688,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,(R (R Z5517 u93 93) u117 117),Z1828,Z1828⟩,⟨Z2664,(R Z6748 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R Z462 u12 12),Z4190,Z7278,(R Z462 u12 12)⟩,⟨(R u71 Z1174 71),(R Z4996 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2064 120),(R Z5674 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2957 121),(R Z6824 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4345,Z7467,(R (R Z676 u30 30) u46 46)⟩,⟨Z1389,(R Z5252 u100 100),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6002 u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7080,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4572,(R Z7739 u28 28),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5403,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6594,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3854,Z7188,(R u71 Z319 71)⟩,⟨(R Z1070 u93 93),Z4928,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1899 102),(R Z5561 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u84 Z2707 84),(R Z6767 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z491,Z4229,Z7332,Z491⟩,⟨(R u84 Z1225 84),Z5034,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6847 u28 28) u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z701,(R Z4383 u93 93),(R Z7526 u28 28),Z701⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5287,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2332,Z6090,Z2332,Z2332⟩,⟨Z3425,Z6941,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z7107,(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z4615,(R Z7768 u28 28),(R u84 Z902 84)⟩,⟨Z1746,(R Z5448 u100 100),Z1746,Z1746⟩,⟨Z2602,Z6702,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z364 71),Z3955,(R Z7217 u28 28),(R u71 Z364 71)⟩,⟨Z1104,(R Z4948 u117 117),Z1104,Z1104⟩,⟨(R (R u102 Z1975 102) u118 118),Z5608,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z2846 u56 56) u63 63),(R Z6787 u68 68),(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨Z545,(R Z4259 u93 93),Z7378,Z545⟩,⟨(R Z1282 u93 93),Z5203,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2177 108),Z5802,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3205 126),(R Z6867 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4423 u100 100),(R Z7594 u28 28),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),Z5319,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),Z6214,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,Z6975,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3739,(R Z7135 u28 28),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z941 u20 20),Z4655,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1789,Z5483,Z1789,Z1789⟩,⟨Z2645,(R Z6729 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z4087,(R Z7252 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z4972 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5628 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z6807 u68 68),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨Z620,Z4291,Z7427,Z620⟩,⟨(R Z1364 u28 28),(R Z5227 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2217 108),(R Z5853 u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3323,(R Z6891 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z785 76),Z4464,Z7622,(R u76 Z785 76)⟩,⟨(R u127 Z1588 127),Z5342,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2435 127),Z6358,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,Z7014,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,Z7052,(R u1 Z17 1)⟩,⟨(R u1 Z821 1),Z4555,(R Z7690 u28 28),(R u1 Z821 1)⟩,⟨(R Z1655 u128 128),Z5383,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u108 Z2491 108),Z6514,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u102 Z291 102),Z3820,Z7165,(R u102 Z291 102)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4702,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1837,(R (R Z5526 u93 93) u100 100),Z1837,Z1837⟩,⟨Z2669,(R Z6752 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z469 76),(R Z4197 u93 93),Z7294,(R u76 Z469 76)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z5013,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u120 Z2076 120),(R Z5687 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6832 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z680,Z4352,Z7472,Z680⟩,⟨Z1393,Z5270,Z1393,Z1393⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6022 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3382,Z6915,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,Z7088,(R u65 Z33 65)⟩,⟨Z873,Z4590,(R Z7746 u28 28),Z873⟩,⟨(R u65 Z1700 65),(R Z5413 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6622,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z324 71),Z3861,Z7193,(R u71 Z324 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4933 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u102 Z1952 102),(R Z5567 u93 93),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u54 Z2725 54),(R Z6773 u68 68),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R Z515 u12 12),Z4234,Z7338,(R Z515 u12 12)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6851 u68 68),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z705,(R Z4396 u93 93),(R Z7568 u28 28),Z705⟩,⟨(R u84 Z1438 84),(R Z5294 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2344 u125 125),(R Z6130 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,Z7116,(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z4626,Z7798,(R u84 Z906 84)⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R Z2612 u118 118),(R Z6715 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R Z386 u68 68),Z4056,Z7224,(R Z386 u68 68)⟩,⟨Z1110,(R Z4954 u100 100),Z1110,Z1110⟩,⟨(R u7 Z1984 7),Z5612,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6792 u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4267 u100 100),Z7400,(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5209,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2200,Z5817,Z2200,Z2200⟩,⟨(R u127 Z3255 127),(R Z6873 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4432,Z7606,(R u71 Z746 71)⟩,⟨Z1553,(R Z5323 u117 117),Z1553,Z1553⟩,⟨Z2403,Z6262,Z2403,Z2403⟩,⟨Z3489,Z6984,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3757,Z7145,Z194⟩,⟨(R u84 Z947 84),Z4666,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1805,(R Z5490 u117 117),Z1805,Z1805⟩,⟨Z2649,(R Z6733 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z4097,Z7262,(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R Z4979 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5634 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z6811 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,(R Z4297 u117 117),Z7439,Z632⟩,⟨Z1372,(R (R Z5231 u93 93) u117 117),Z1372,Z1372⟩,⟨(R u108 Z2223 108),(R Z5954 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨Z794,(R Z4476 u100 100),(R Z7633 u28 28),Z794⟩,⟨(R Z1600 u93 93),Z5346,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2440,Z6382,Z2440,Z2440⟩,⟨Z3563,Z7028,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7065,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4561,Z7707,(R u65 Z840 65)⟩,⟨Z1659,Z5391,Z1659,Z1659⟩,⟨Z2507,(R Z6542 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z308 7),Z3825,Z7175,(R u7 Z308 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4715 u117 117),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1871,(R Z5545 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2693 120),(R Z6757 u68 68),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4206 u100 100),Z7300,(R u76 Z478 76)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5017 u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2095 57),(R (R Z5698 u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6838 u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z684,(R Z4356 u117 117),Z7494,Z684⟩,⟨(R u84 Z1425 84),Z5275,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,Z6042,Z2310,Z2310⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,Z7096,(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z4595,(R Z7751 u28 28),(R Z887 u20 20)⟩,⟨Z1712,(R Z5425 u93 93),Z1712,Z1712⟩,⟨(R u54 Z2567 54),Z6642,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z328 71),Z3866,Z7199,(R u71 Z328 71)⟩,⟨(R u54 Z1080 54),Z4939,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u102 Z1959 102),(R (R Z5573 u93 93) u117 117),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2738,(R Z6779 u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u76 Z522 76),(R Z4238 u117 117),Z7346,(R u76 Z522 76)⟩,⟨(R u57 Z1245 57),(R Z5052 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5779 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z6857 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4404 u93 93),Z7580,(R u7 Z714 7)⟩,⟨Z1464,(R Z5303 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z6162,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z6963,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7122,Z88⟩,⟨Z910,Z4631,Z7806,Z910⟩,⟨Z1767,Z5471,Z1767,Z1767⟩,⟨Z2623,(R Z6719 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z396 1),(R Z4067 u93 93),Z7233,(R u1 Z396 1)⟩,⟨(R Z1124 u118 118),Z4959,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z5618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R (R Z6796 u28 28) u68 68),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4279,Z7406,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1338,Z5214,Z1338,Z1338⟩,⟨Z2207,(R Z5824 u117 117),Z2207,Z2207⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6883 u68 68),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z758,Z4448,Z7611,Z758⟩,⟨Z1558,(R Z5331 u93 93),Z1558,Z1558⟩,⟨Z2412,(R Z6310 u28 28),Z2412,Z2412⟩,⟨Z3500,(R Z6994 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,Z7150,(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4675,Z958,Z958⟩,⟨(R Z1815 u100 100),Z5497,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,(R Z6739 u68 68),Z2656,Z2656⟩⟩,⟨⟨Z446,Z4102,Z7269,Z446⟩,⟨(R u71 Z1158 71),Z4984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z6816 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4307,(R Z7448 u28 28),(R Z650 u93 93)⟩,⟨Z1376,Z5238,Z1376,Z1376⟩,⟨Z2232,(R Z5970 u68 68),Z2232,Z2232⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨Z798,(R Z4484 u100 100),(R Z7646 u28 28),Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5355 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2446 127),Z6418,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3570,Z7038,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R Z7043 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z803 76),(R Z4494 u100 100),Z7660,(R u76 Z803 76)⟩,⟨Z1637,(R Z5361 u100 100),Z1637,Z1637⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6466,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3787,Z7156,Z247⟩,⟨(R u84 Z1001 84),Z4685,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,(R Z5513 u93 93),Z1822,Z1822⟩,⟨Z2661,(R Z6745 u68 68),Z2661,Z2661⟩⟩,⟨⟨Z459,Z4114,Z7275,Z459⟩,⟨(R u71 Z1169 71),(R Z4992 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5666 u100 100),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u121 Z2953 121),(R Z6821 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z657,Z4329,Z7462,Z657⟩,⟨Z1386,(R Z5248 u100 100),Z1386,Z1386⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5990 u28 28) u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3359,Z6906,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,Z7076,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4568,Z7725,(R u65 Z851 65)⟩,⟨(R u1 Z1675 1),Z5398,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2525 57),(R Z6566 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3839,Z7182,(R u7 Z316 7)⟩,⟨Z1038,Z4924,Z1038,Z1038⟩,⟨(R Z1895 u38 38),(R Z5553 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u84 Z2701 84),(R Z6763 u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z484,Z4224,Z7324,Z484⟩,⟨Z1222,Z5030,Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z5761,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R (R Z6843 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z695,(R Z4372 u93 93),Z7517,Z695⟩,⟨(R u76 Z1430 76),Z5283,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2321 u61 61),Z6070,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,Z7102,(R u1 Z42 1)⟩,⟨Z897,Z4603,(R Z7758 u28 28),Z897⟩,⟨(R Z1735 u38 38),Z5438,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2584 u58 58),Z6666,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3927 u100 100),Z7208,(R u71 Z333 71)⟩,⟨(R u54 Z1092 54),Z4945,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5590 u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2825,(R Z6784 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z532,Z4248,(R Z7360 u28 28),Z532⟩,⟨(R u121 Z1271 121),Z5198,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2164 108),Z5794,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6863 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4415 u93 93),(R Z7590 u28 28),(R u7 Z725 7)⟩,⟨(R u126 Z1539 126),(R Z5315 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6202,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3469,Z6969,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,(R Z7130 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4644,Z7830,Z935⟩,⟨Z1782,(R Z5477 u117 117),Z1782,Z1782⟩,⟨Z2642,(R Z6725 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z415 65),Z4082,(R Z7249 u28 28),(R u65 Z415 65)⟩,⟨Z1129,(R (R Z4967 u93 93) u100 100),Z1129,Z1129⟩,⟨Z1998,Z5625,Z1998,Z1998⟩,⟨(R u120 Z2923 120),(R Z6801 u68 68),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z609,Z4287,Z7416,Z609⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨(R Z2213 u44 44),(R Z5839 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4461,Z7617,(R (R Z780 u8 8) u12 12)⟩,⟨Z1584,(R (R Z5336 u93 93) u117 117),Z1584,Z1584⟩,⟨(R u127 Z2430 127),Z6342,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,Z7004,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,Z7048,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4506 u100 100),Z7676,(R u1 Z814 1)⟩,⟨Z1644,(R Z5378 u117 117),Z1644,Z1644⟩,⟨(R u108 Z2485 108),Z6502,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z287,Z3803,Z7161,Z287⟩,⟨(R u84 Z1009 84),(R Z4694 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1830,(R Z5519 u93 93),Z1830,Z1830⟩,⟨Z2665,(R Z6749 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R Z463 u12 12),Z4192,Z7285,(R Z463 u12 12)⟩,⟨(R u71 Z1175 71),(R Z4997 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R (R Z5676 u100 100) u117 117),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u121 Z2961 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4347,Z7468,(R (R Z677 u30 30) u46 46)⟩,⟨Z1390,(R Z5253 u100 100),Z1390,Z1390⟩,⟨(R u108 Z2280 108),(R Z6006 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3376,Z6911,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,Z7081,(R u65 Z30 65)⟩,⟨Z859,(R Z4576 u117 117),(R Z7741 u28 28),Z859⟩,⟨(R u65 Z1694 65),(R Z5404 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6602,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3858,Z7189,(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),Z4929,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z1902 102),(R (R Z5562 u93 93) u117 117),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R (R Z6769 u28 28) u68 68),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z493,Z4230,(R Z7333 u28 28),Z493⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5036,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2121 121),Z5768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),(R Z6848 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z702,(R Z4387 u93 93),Z7534,Z702⟩,⟨(R u84 Z1435 84),(R Z5288 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,Z6094,Z2334,Z2334⟩,⟨Z3427,Z6944,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z7108 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z4622,Z7769,(R u84 Z903 84)⟩,⟨(R u102 Z1755 102),(R (R Z5450 u100 100) u117 117),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2607 u118 118),Z6706,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z368 71),Z3967,Z7219,(R u71 Z368 71)⟩,⟨Z1105,Z4950,Z1105,Z1105⟩,⟨(R (R u102 Z1976 102) u118 118),Z5609,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z6788 u68 68),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z573 76),Z4262,Z7380,(R u76 Z573 76)⟩,⟨Z1288,(R Z5204 u117 117),Z1288,Z1288⟩,⟨Z2180,(R Z5803 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R Z6868 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4429,(R Z7595 u28 28),(R u71 Z740 71)⟩,⟨(R u126 Z1545 126),Z5320,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6222,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3473,Z6976,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3741,(R Z7136 u28 28),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z942 u20 20),Z4656,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,(R Z5484 u117 117),Z1790,Z1790⟩,⟨Z2646,(R Z6730 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z4091,(R Z7255 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R Z4973 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5630,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z6808 u28 28) u68 68),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z621,Z4292,Z7432,Z621⟩,⟨(R Z1365 u28 28),(R Z5228 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2220 108),Z5855,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩,⟨⟨Z788,(R Z4473 u100 100),Z7624,Z788⟩,⟨(R u127 Z1589 127),Z5343,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2437 127),(R Z6362 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3546,Z7016,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7057,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4558,(R Z7695 u28 28),(R u1 Z823 1)⟩,⟨(R Z1656 u128 128),Z5384,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u108 Z2493 108),Z6522,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u102 Z292 102),Z3821,Z7166,(R u102 Z292 102)⟩,⟨(R u84 Z1018 84),Z4703,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1839 u44 44),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2674,(R Z6753 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u76 Z470 76),(R Z4198 u93 93),Z7295,(R u76 Z470 76)⟩,⟨(R (R Z1206 u8 8) u56 56),Z5014,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2083,(R (R Z5689 u100 100) u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6833 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z681,(R Z4353 u117 117),Z7474,Z681⟩,⟨Z1421,Z5271,Z1421,Z1421⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6026 u68 68),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3384,Z6916,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7090,(R u65 Z34 65)⟩,⟨Z881,Z4591,(R Z7747 u28 28),Z881⟩,⟨(R u65 Z1701 65),(R Z5418 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2561 54),Z6626,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z325 71),Z3862,Z7194,(R u71 Z325 71)⟩,⟨Z1076,Z4935,Z1076,Z1076⟩,⟨(R u102 Z1954 102),(R (R Z5568 u93 93) u117 117),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u54 Z2726 54),(R Z6774 u68 68),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R Z517 u12 12),Z4235,Z7340,(R Z517 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5043 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6854 u68 68),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4399 u93 93),Z7571,(R u7 Z707 7)⟩,⟨(R u76 Z1439 76),Z5298,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2345 u125 125),Z6138,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,Z6954,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z7118 u28 28),(R u65 Z70 65)⟩,⟨Z907,Z4627,Z7800,Z907⟩,⟨(R Z1762 u100 100),Z5467,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,(R Z6716 u68 68),Z2613,Z2613⟩⟩,⟨⟨Z387,Z4059,(R Z7228 u28 28),Z387⟩,⟨Z1114,Z4956,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5613 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6793 u68 68),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4274,Z7402,(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5210 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2202,Z5818,Z2202,Z2202⟩,⟨(R u127 Z3256 127),(R Z6875 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4436,Z7607,(R u71 Z748 71)⟩,⟨Z1554,(R Z5327 u93 93),Z1554,Z1554⟩,⟨Z2405,Z6266,Z2405,Z2405⟩,⟨Z3491,Z6985,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z7146,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z4667,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1808,Z5492,Z1808,Z1808⟩,⟨Z2651,(R Z6735 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),Z4098,Z7265,(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z4981,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5636,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R Z6812 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4298 u117 117),Z7442,(R Z646 u93 93)⟩,⟨Z1373,(R Z5233 u93 93),Z1373,Z1373⟩,⟨(R u108 Z2224 108),(R Z5958 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,Z6896,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z795 76),(R Z4478 u100 100),Z7634,(R u76 Z795 76)⟩,⟨Z1606,Z5347,Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6390,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3564,Z7029,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7070,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4562,Z7710,(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5392,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6546 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3830,Z7176,(R u7 Z309 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4716 u117 117),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1882,(R Z5546 u93 93),Z1882,Z1882⟩,⟨Z2694,(R Z6758 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u76 Z479 76),(R Z4208 u100 100),Z7306,(R u76 Z479 76)⟩,⟨(R u120 Z1217 120),Z5021,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2097 57),(R (R Z5703 u100 100) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,(R (R Z6839 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z686,Z4362,Z7503,Z686⟩,⟨(R u76 Z1426 76),Z5277,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6046,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,Z6932,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R Z7097 u28 28),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),Z4597,(R Z7752 u28 28),(R Z888 u20 20)⟩,⟨Z1714,(R (R Z5427 u93 93) u117 117),Z1714,Z1714⟩,⟨(R u54 Z2572 54),Z6646,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z329 71),Z3868,Z7200,(R u71 Z329 71)⟩,⟨Z1082,(R Z4940 u100 100),Z1082,Z1082⟩,⟨(R u102 Z1961 102),(R Z5575 u93 93),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2745 u61 61),(R Z6780 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4239 u117 117),(R Z7355 u28 28),(R u76 Z523 76)⟩,⟨(R u57 Z1248 57),Z5193,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5784 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3071,(R Z6858 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4405 u93 93) u117 117),Z7581,(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5305,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6166,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z6964,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,Z7123,(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z4632,Z7810,Z915⟩,⟨Z1768,Z5473,Z1768,Z1768⟩,⟨Z2632,(R Z6720 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z398 1),(R Z4068 u93 93),(R Z7238 u28 28),(R u1 Z398 1)⟩,⟨(R Z1125 u118 118),Z4960,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z5619,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),(R Z6797 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4282,Z7409,(R u76 (R Z593 u68 68) 76)⟩,⟨Z1339,Z5215,Z1339,Z1339⟩,⟨Z2208,Z5826,Z2208,Z2208⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6884,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z762,Z4450,Z7612,Z762⟩,⟨Z1559,(R Z5332 u93 93),Z1559,Z1559⟩,⟨(R Z2425 u63 63),Z6318,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3501,(R Z6996 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3764,Z7151,(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨(R Z1816 u100 100),(R Z5499 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2657,(R Z6740 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z447,Z4103,Z7270,Z447⟩,⟨(R u71 Z1161 71),Z4985,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,(R Z5643 u117 117),Z2035,Z2035⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6817 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z651 u93 93),Z4308,(R Z7450 u28 28),(R Z651 u93 93)⟩,⟨Z1378,Z5239,Z1378,Z1378⟩,⟨Z2233,(R Z5974 u68 68),Z2233,Z2233⟩,⟨Z3352,Z6901,Z3352,Z3352⟩⟩,⟨⟨Z799,(R Z4486 u100 100),(R Z7647 u28 28),Z799⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5356 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2449,Z6422,Z2449,Z2449⟩,⟨Z3572,Z7039,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37058 ok37058)
