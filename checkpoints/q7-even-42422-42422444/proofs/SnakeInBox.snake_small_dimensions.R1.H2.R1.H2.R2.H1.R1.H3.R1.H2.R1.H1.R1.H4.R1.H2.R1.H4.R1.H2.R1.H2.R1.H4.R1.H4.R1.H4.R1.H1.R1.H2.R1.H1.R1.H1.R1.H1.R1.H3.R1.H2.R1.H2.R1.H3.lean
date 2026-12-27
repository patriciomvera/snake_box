import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s29605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 6715389554328785485864) (lf 12953329821) (lf 12953329821)) (node (lf 1581216) (lf 9150666041026793046100) (lf 1581216) (lf 1581216)) (node (lf 123710025113761) (lf 7674737329858134196246) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 22542605918217) (lf 819749696892747820) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 666609718919331852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307900137643) (lf 7453367404769078444074) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 116560312827956) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 1103489673596534846) (lf 62128917192781) (lf 62128917192781)) (lf 1108019663920054450)) (node (node (lf 1269787) (lf 6641602571436743295004) (lf 1269787) (lf 1269787)) (node (lf 8120705079) (lf 8855491099955487916090) (lf 8120705079) (lf 8120705079)) (node (lf 53332287348821) (lf 7453151215494289850380) (lf 53332287348821) (lf 53332287348821)) (lf 3293467))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 819747497869492264) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1035951066443448416) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 7969885237237047148570) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 954857684640038923) (lf 112711552966797) (lf 112711552966797)) (node (lf 92919941079177) (lf 954857685714108460) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061920104516) (lf 720657312494387220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080994218401956012) (lf 7969885257028256448574) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10182836931262867980292) (lf 1008922873824018516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91882494649641645491159056) (lf 128654940913716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933443) (lf 1103512765085892696) (lf 5704933443) (lf 5704933443)) (lf 16577650871)) (node (node (lf 18143888187405) (lf 7822230220953321111580) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1008911876358930496) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 7231862344203410636812) (lf 15101272277) (lf 15101272277)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552483) (lf 954855486690852904) (lf 95119098552483) (lf 95119098552483)) (node (lf 6912925767) (lf 1117021358502264932) (lf 6912925767) (lf 6912925767)) (node (lf 135805189808295) (lf 7674728328156437577760) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 1008905281637974068) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 8264961099116549947444) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 1103486372377247766) (lf 130305886822541) (lf 130305886822541)) (lf 1080995317913796782)) (node (node (lf 1237015) (lf 14362001419) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 8265096208204882935862) (lf 3557187621) (lf 3557187621)) (node (lf 12544308436063486509076) (lf 7010510420318724866056) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195139)) (node (node (lf 1302559) (lf 837755299309240348) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 1008918473428697164) (lf 4094009373) (lf 4094009373)) (node (lf 1810645) (lf 7453367388276404027404) (lf 1810645) (lf 1810645)) (lf 3522869))) (node (node (node (lf 581639) (lf 810733698323546123) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 9150620980841263448104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 663623) (lf 1103464381204840456) (lf 663623) (lf 663623)) (node (lf 925797) (lf 7231979452087373643814) (lf 925797) (lf 925797))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 2214731789) (lf 2214731789)) (node (lf 11068316686594672508940) (lf 864790091213045812) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731143) (lf 1103500666968145956) (lf 7449731143) (lf 7449731143)) (lf 1007699)) (node (node (lf 10805764245) (lf 1080992560946429963) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841255) (lf 128655075131446) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881943) (lf 7969876220142187741192) (lf 122610110881943) (lf 122610110881943)) (lf 3162383)) (node (node (lf 12819095707) (lf 8855392004271011168284) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327662) (lf 8855401042256591503444) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321423) (lf 7010510426915794632724) (lf 15101321423) (lf 15101321423)) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 9150359772062875484200) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570617411) (lf 8634085150467459645526) (lf 5570617411) (lf 5570617411)) (node (lf 1013431976714764448) (lf 6125039693076896153626) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1155085) (lf 864783491727163403) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 9150422824656682041388) (lf 2751782921) (lf 2751782921)) (node (lf 13893214411) (lf 738667312957390860) (lf 13893214411) (lf 13893214411)) (node (lf 129207851638955) (lf 972881979022753840) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 105559827677195) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 8634085131775761973300) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 1103512763341062206) (lf 132506252353741) (lf 132506252353741)) (lf 958549)) (node (node (lf 10671595675) (lf 7527046286976412385308) (lf 10671595675) (lf 10671595675)) (node (lf 8120606761) (lf 136351925076026) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769431) (lf 8781316788803793485836) (lf 66526963769431) (lf 66526963769431)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 8264979106917989695528) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 8855473106447699329120) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 7010510433512864399392) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046286980976582794) (lf 1053936877918584843) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 92919873962120) (lf 123156845821996) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912724082885) (lf 1103486372243030036) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 8781623061066245931070) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283283) (lf 1035944471856726100) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 9150422830154240180278) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 6124985639985762959368) (lf 14295916739) (lf 14295916739)) (lf 991321)) (node (node (lf 10478020865789331144716) (lf 8486313007608072929308) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 104466155389082) (lf 1053947873035321408) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967087259) (lf 7010510422517748121612) (lf 14967087259) (lf 14967087259)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552453) (lf 8265105207707556298792) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044291) (lf 16643981412) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108012517094375590) (lf 7231871364596804927524) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302667) (lf 1053941277911760948) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 100067638165556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 1103500666028621846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385)) (node (node (lf 10256777044238822162438) (lf 128649974808587) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93091568025196665124454420) (lf 8634040096878999814198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 7969741112153366380552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 6375612447) (lf 7527136358968959959068) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893935570974) (lf 1080976068271964236) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101305037) (lf 8781559983183671934988) (lf 15101305037) (lf 15101305037)) (lf 3277113))) (node (node (node (lf 1630343) (lf 864776899422322716) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 9150666016837537234984) (lf 127005338443943) (lf 127005338443943)) (node (lf 581641) (lf 1103475376321282056) (lf 581641) (lf 581641)) (node (lf 827433) (lf 8191210143922015158310) (lf 827433) (lf 827433))) (node (node (lf 3288473609) (lf 1035927978913873974) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 105565196386356) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 855775196920397862) (lf 14966989007) (lf 14966989007)) (lf 679987)) (node (node (lf 14563942551) (lf 15704342539) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322663) (lf 864793389747929146) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 8781541966586139164680) (lf 118211661586583) (lf 118211661586583)) (lf 3293455)) (node (node (lf 14966841503) (lf 117658213859356) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 8855446078252865290324) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967038111) (lf 5903651740395191353366) (lf 14967038111) (lf 14967038111)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 810740298614734888) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 1035945568885309526) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7453223280784909303834) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 1116985075893731368) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 864785693166534700) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198019) (lf 1103490769752735756) (lf 13893198019) (lf 13893198019)) (node (lf 1062978719843958954) (lf 972886377069330480) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013723795) (lf 12885426187) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 1053941275965554740) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670284) (lf 1103503967650562116) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2007221)) (node (node (lf 12550660251) (lf 8486276978811053899804) (lf 12550660251) (lf 12550660251)) (node (lf 1405189058732671016) (lf 8265096213702441074752) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 8120901717) (lf 7010456379322219577356) (lf 8120901717) (lf 8120901717)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 128657893703776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6912794663) (lf 972865486348222496) (lf 6912794663) (lf 6912794663))) (node (node (lf 253963) (lf 11543085067) (lf 253963) (lf 253963)) (node (lf 58827831877675) (lf 9150620983040286703660) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 936830094608564244) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090855) (lf 7969930296323065118788) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147925125) (lf 1117009265149542484) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 864791190724673590) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 7453160220494521352200) (lf 14430134419) (lf 14430134419)) (lf 1007723)) (node (node (lf 86322065875085) (lf 6863008536317934354460) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 126456722931776) (lf 4094124085) (lf 4094124085)) (node (lf 14966939803) (lf 7453250294686092181516) (lf 14966939803) (lf 14966939803)) (lf 3522861))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 774711505958748292) (lf 9150593959243499175976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035945575395639430) (lf 136354877866086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121016421) (lf 8191120070829955956772) (lf 8121016421) (lf 8121016421))) (node (node (lf 1433735) (lf 12080701492) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 837768493448773684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 1103489671583268896) (lf 5436465227) (lf 5436465227)) (lf 7583965233)) (node (node (lf 14429642899) (lf 1106020) (lf 14429642899) (lf 14429642899)) (node (lf 1098977826827436180) (lf 123157516910646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775720983) (lf 972852292208689160) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 4228112407) (lf 8633941003393546321948) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 9150621000632472748108) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 6272586620770541846548) (lf 14832738461) (lf 14832738461)) (lf 3506491))) (node (node (node (lf 11342520453) (lf 1008892084880637963) (lf 11342520453) (lf 11342520453)) (node (lf 6715398561535624495238) (lf 7527082324569524437036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 729157) (lf 1103490769484300296) (lf 729157) (lf 729157)) (node (lf 991273) (lf 7674737338654227218470) (lf 991273) (lf 991273))) (node (node (lf 5436219409) (lf 12214255627) (lf 5436219409) (lf 5436219409)) (node (lf 129753983303820) (lf 8633995059783214399540) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040714443) (lf 855777395541000234) (lf 16040714443) (lf 16040714443)) (lf 2007251)) (node (node (lf 14563844233) (lf 6715371533333206204444) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161174) (lf 954865382295502906) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 5903624713299868942348) (lf 135804116066455) (lf 135804116066455)) (lf 3211543)) (node (node (lf 10625612834976808796176) (lf 1116978477548732444) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 1053958868151599188) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 7010510428015306260502) (lf 53332690018337) (lf 53332690018337)) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 7084369471799921393704) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 126458199326806) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 7453250302382673575962) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479126669) (lf 837764092583575563) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670217) (lf 105564659515436) (lf 3288670217) (lf 3288670217)) (node (lf 1679437) (lf 1103503963892465676) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 7453367415764194721854) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 1035940073810214988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 8855473082258443518004) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670224) (lf 1103503967784779846) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130775)) (node (node (lf 18143888236565) (lf 94568469331996) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 116561118134336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384981) (lf 6272613637970259607564) (lf 14564384981) (lf 14564384981)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 105564391079976) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561924366468) (lf 1053968763756265572) (lf 116561924366468) (lf 116561924366468)) (node (lf 127008828350631) (lf 7969849211738563002400) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 864790093561856052) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 136350985551916) (lf 96218878664867) (lf 96218878664867)) (node (lf 130306155323589) (lf 1103512760522489876) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192058031) (lf 7969930297422576746566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 1053959967663112203) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 7453223270889304653832) (lf 48933972254741) (lf 48933972254741)) (lf 2007261)) (node (node (lf 990879889489084564) (lf 9150404801462079504412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575917) (lf 136352327729216) (lf 4362575917) (lf 4362575917)) (node (lf 122060556288154) (lf 7231979437793722482700) (lf 122060556288154) (lf 122060556288154)) (lf 3260721))) (node (node (node (lf 1105927) (lf 9060515851) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1080956277062664232) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 136355548954736) (lf 5973270597) (lf 5973270597)) (node (lf 991335) (lf 7453340379872779288612) (lf 991335) (lf 991335))) (node (node (lf 1695919) (lf 864791193341919286) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 134701180649508) (lf 5302214727) (lf 5302214727)) (lf 132507124990160)) (node (node (lf 100615985488019) (lf 1117019160754192486) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309015) (lf 1116992771199893558) (lf 4228309015) (lf 4228309015)) (node (lf 103367511432038939215151126) (lf 7674701293364533772296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765)) (node (node (lf 10805829783) (lf 9150503880653881835548) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 9150666036628746534988) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576312652513787934) (lf 7010483405318030360596) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3277119))) (node (node (node (lf 106507) (lf 1080949679992307723) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 8633886968994110799916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352457) (lf 1103503963624030216) (lf 5973352457) (lf 5973352457)) (node (lf 13355992209000575549482) (lf 7969930279830390702118) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10805715081) (lf 954865381221548043) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 8265096207105371308084) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 134704133701680) (lf 1712209) (lf 1712209)) (lf 2023603)) (node (node (lf 118757994446996) (lf 8264898035527627112476) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362526773) (lf 1053944574500438074) (lf 4362526773) (lf 4362526773)) (node (lf 9076770979996205891734) (lf 666609713886167052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326231)) (node (node (lf 123705863954589) (lf 9150638988642703196188) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953567392) (lf 8855473099850629562452) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315872) (lf 7969849206241004863510) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 7084324435803647606824) (lf 15100813469) (lf 15100813469)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 7969885235038023893014) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1269899) (lf 774711497837576203) (lf 1269899) (lf 1269899)) (node (lf 3288670247) (lf 9150404810258172526636) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 1103464381473275916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 7674755355251759988778) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 12482723851) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 9150548929844295155764) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 972881980969123902) (lf 7584096337) (lf 7584096337)) (lf 2007157)) (node (node (lf 85231410240267290920763402) (lf 6715389547731715719196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623145) (lf 9150639005135377612858) (lf 8120623145) (lf 8120623145)) (node (lf 5973401685) (lf 7674512144379207122956) (lf 5973401685) (lf 5973401685)) (lf 3375389))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 9150404808059149271080) (lf 15235063971) (lf 15235063971)) (node (lf 5704884293) (lf 1053965465221365856) (lf 5704884293) (lf 5704884293)) (node (lf 1053968771877191842) (lf 7969930273233320935450) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92919873962120) (lf 9150539918246993887276) (lf 92919873962120) (lf 92919873962120)) (node (lf 1495239061920104460) (lf 1103472078591655956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 7969930293024530235454) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 1008922871206674443) (lf 12147925139) (lf 12147925139)) (node (lf 91882494649641645356941328) (lf 9150666023434607001652) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5704933395) (lf 5460866824533992112136) (lf 5704933395) (lf 5704933395)) (lf 1117028512710705334)) (node (node (lf 33537050976269) (lf 7896017197248293535772) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 8634085138372831739968) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 7453223273088327909388) (lf 16711885013) (lf 16711885013)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063587) (lf 8634031081983163662376) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 15704342628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 7969876233336327274528) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302673) (lf 98965107015732) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 819754094939258932) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132676) (lf 855766400827375638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080995317913600174)) (node (node (lf 47832446984211) (lf 123152013983755) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074917) (lf 954863183272247350) (lf 4094074917) (lf 4094074917)) (node (lf 9003002018649834406084) (lf 7305658325498614562824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3252619)) (node (node (lf 2214846491) (lf 8633913981795782049820) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 7969876222341210996748) (lf 1810637) (lf 1810637)) (lf 3178809))) (node (node (node (lf 1122439) (lf 819740903148535836) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 126455112319016) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436399625) (lf 1103469878763061256) (lf 5436399625) (lf 5436399625)) (node (lf 7584129065) (lf 7305766428382346068006) (lf 7584129065) (lf 7584129065))) (node (node (lf 3288473613) (lf 1008906381418037302) (lf 3288473613) (lf 3288473613)) (node (lf 11068316684945203691532) (lf 8633941016587685855284) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449862223) (lf 1103503965503078436) (lf 7449862223) (lf 7449862223)) (lf 1007667)) (node (node (lf 10134659209) (lf 1117021359509012586) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 9150666024534118629430) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415303) (lf 7674737322161552801800) (lf 135804250415303) (lf 135804250415303)) (lf 3211535)) (node (node (lf 14966579355) (lf 9150539909450900865052) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327646) (lf 9150548947436481200212) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321375) (lf 7453232284685629177876) (lf 15101321375) (lf 15101321375)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 6715425583125804515368) (lf 12953329809) (lf 12953329809)) (node (lf 6644359235) (lf 8855446079352376918102) (lf 6644359235) (lf 6644359235)) (node (lf 1013431976714698912) (lf 6272613645666841002010) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42334217707533) (lf 92365687947275) (lf 42334217707533) (lf 42334217707533)) (node (lf 335911) (lf 7527136367765052981292) (lf 335911) (lf 335911)) (node (lf 13758980291) (lf 1103473177566429196) (lf 13758980291) (lf 13758980291)) (node (lf 1071986469458690250) (lf 891820483057057840) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10403094675) (lf 1053947874981527616) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150593965840568942644) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 1103490773510832196) (lf 123709085556881) (lf 123709085556881)) (lf 958517)) (node (node (lf 10537361555) (lf 7822194192156302082076) (lf 10537361555) (lf 10537361555)) (node (lf 8120705065) (lf 918839883811356736) (lf 8120705065) (lf 8120705065)) (node (lf 8120901719) (lf 5682272791614206427148) (lf 8120901719) (lf 8120901719)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 837761896379007016) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 9150621011627589025888) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7453232291282698944544) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 1080958476085461003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11342758024) (lf 1035922479141126188) (lf 11342758024) (lf 11342758024)) (node (lf 121510062301387) (lf 1103489670777962516) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503521126143666798638) (lf 7674737355146901635140) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10537312389) (lf 1053958870097805396) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 7527136373262611120182) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 6124994647185017716744) (lf 14295916691) (lf 14295916691)) (lf 16712122612)) (node (node (lf 10478020867438799912972) (lf 8633886960198017777692) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 102816283967642) (lf 1080969471202197568) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832787659) (lf 7453232280287582666764) (lf 14832787659) (lf 14832787659)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 963862685945610280) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 9150639029324633423974) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 7453232293481722200100) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433739) (lf 1116991671687872519) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 7084387492795500675124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 765696607303057434) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211025)) (node (node (lf 10256777044239291965446) (lf 131948912345099) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517816152213) (lf 9150548930943806783542) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 8781397851398063046664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3416479)) (node (node (lf 2080595991) (lf 7822284264148849655836) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 1117004865827799116) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101304989) (lf 5682272796012252938260) (lf 15101304989) (lf 15101304989)) (lf 3309881))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352517) (lf 134699301601288) (lf 5973352517) (lf 5973352517)) (node (lf 991345) (lf 7305793449980110340134) (lf 991345) (lf 991345))) (node (node (lf 5435957257) (lf 1035927979182309430) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 7822338320538517733428) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1103489671985922086) (lf 16040730831) (lf 16040730831)) (lf 111830139851395718072385586)) (node (node (lf 14563860617) (lf 15704612970) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 9150449853951027707962) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 7969930263337716285448) (lf 135804653068487) (lf 135804653068487)) (lf 3326223)) (node (node (lf 1318945) (lf 1035913683048103964) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 7010456384819777716246) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 8855247895680004816936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 1053959967663226966) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7453232287984164061210) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 11275395112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670245) (lf 8486367059599694495788) (lf 3288670245) (lf 3288670245)) (node (lf 129206509461699) (lf 909804098797781004) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071985919098699946) (lf 972891874627551280) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161207443) (lf 12886040640) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 1080962874132430900) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1103512763743715396) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986798679)) (node (node (lf 12550627475) (lf 8633850931400998748188) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058732654632) (lf 954868680830386240) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 8120967257) (lf 7305604284502109274124) (lf 8120967257) (lf 8120967257)) (lf 3293473))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 7896071247040891846696) (lf 55528357404707) (lf 55528357404707)) (node (lf 112163408068740) (lf 9150666047623862812768) (lf 112163408068740) (lf 112163408068740)) (node (lf 61029808136231) (lf 7231979448788838760480) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385035) (lf 819754091852234763) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 126455380754476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1103500665894404116) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 8191291225207982391364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 14227767307) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 8633941017687197483062) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 7674521149379438624776) (lf 1728707) (lf 1728707)) (lf 1007675)) (node (node (lf 88521223348365) (lf 7527091322972686172188) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 9150639008433912496192) (lf 4094124077) (lf 4094124077)) (node (lf 14161633435) (lf 7674611223571009454092) (lf 14161633435) (lf 14161633435)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 85770966892555) (lf 13221666949) (lf 13221666949)) (node (lf 810740302977712260) (lf 123156577386536) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1035945575865442438) (lf 9150666053121420951658) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 843877) (lf 909817289648767012) (lf 843877) (lf 843877))) (node (node (lf 1695879) (lf 12080021515) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 8633913994989921583156) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1103490771094913056) (lf 5436465223) (lf 5436465223)) (lf 132507192107217)) (node (node (lf 12282224791) (lf 819211) (lf 12282224791) (lf 12282224791)) (node (lf 134152566636692) (lf 1035927976699265078) (lf 134152566636692) (lf 134152566636692)) (node (lf 48934106488855) (lf 7231979435594699227144) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 6375596055) (lf 8855301932278463594524) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 126457528238156) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 7010456383720266088468) (lf 1826911) (lf 1826911)) (lf 3522875))) (node (node (node (lf 11342585993) (lf 85771235917852) (lf 11342585993) (lf 11342585993)) (node (lf 8486285992611741450374) (lf 7822230229749414133804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973254153) (lf 1103492968507588616) (lf 5973254153) (lf 5973254153)) (node (lf 1925227) (lf 7969885243834116915238) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 12214951990) (lf 9731940489) (lf 9731940489)) (node (lf 129753983254668) (lf 9150503893848021368884) (lf 129753983254668) (lf 129753983254668)) (node (lf 14966972615) (lf 909820591472197674) (lf 14966972615) (lf 14966972615)) (lf 2007219)) (node (node (lf 14563942537) (lf 6862945485923151052828) (lf 14563942537) (lf 14563942537)) (node (lf 1107986125593821334) (lf 8634031091878768312378) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571270) (lf 6051198665889813790732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227927)) (node (node (lf 10625756950164884652048) (lf 10469802012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362575921) (lf 1080980466318475348) (lf 4362575921) (lf 4362575921)) (node (lf 53332689952801) (lf 7969741119849947774998) (lf 53332689952801) (lf 53332689952801)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 7822239234749645635624) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 9150639020528540401750) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7674611231267590848538) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 864785690750451719) (lf 112711552868493) (lf 112711552868493)) (node (lf 401449) (lf 8265060173910305767468) (lf 401449) (lf 401449)) (node (lf 44535388921925) (lf 1103512759985618956) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 7674728344649111994430) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 1053954470104891403) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 9150620987438333214772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898653840) (lf 1103500669920936016) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16712130743)) (node (node (lf 18143888236557) (lf 6862999529118679597084) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178115550791936065562) (lf 963875880085143616) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930391) (lf 7010483400919983849484) (lf 136904298930391) (lf 136904298930391)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 9150503887250951602216) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1080990361923141732) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 8191210140623480274976) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 864790088797028363) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 7084369478396991160372) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 1103472078725873686) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 8781623070961850581072) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136348821) (lf 1117010364392734806) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 918834386253217846) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 7969732104954111623176) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1941725)) (node (node (lf 990879889489084556) (lf 7084387479601361141788) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575901) (lf 8855392030659290234956) (lf 4362575901) (lf 4362575901)) (node (lf 120960373571738) (lf 7453340366678639755276) (lf 120960373571738) (lf 120960373571738)) (lf 3309873))) (node (node (node (lf 73735) (lf 128651921014795) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 1116985074618499112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581701) (lf 134700107522068) (lf 581701) (lf 581701)) (node (lf 8121016361) (lf 7969849213937586257956) (lf 8121016361) (lf 8121016361))) (node (node (lf 7600842271574581133446) (lf 954863185621057590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103489671851704356) (lf 6375989323) (lf 6375989323)) (lf 16175186128)) (node (node (lf 118209782145171) (lf 15436144742) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 12214632502) (lf 3691307031) (lf 3691307031)) (node (lf 119311441748167) (lf 7969849198544423469064) (lf 119311441748167) (lf 119311441748167)) (lf 3195149)) (node (node (lf 12819112095) (lf 112160655638556) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 136353133035596) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393488019486) (lf 7674566191972782178324) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309887))) (node (node (node (lf 221195) (lf 1116978478555529244) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 9150395803058917769260) (lf 1384489) (lf 1384489)) (node (lf 663561) (lf 1103512759717183496) (lf 663561) (lf 663561)) (node (lf 13355992209000575352874) (lf 7231979454286396899370) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 14026940553) (lf 102261292744715) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 954862083760619572) (lf 4228259887) (lf 4228259887)) (node (lf 6510223439) (lf 134704670638128) (lf 6510223439) (lf 6510223439)) (lf 1859795)) (node (node (lf 118757323341960) (lf 756690506016423964) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691421737) (lf 1116994970223149114) (lf 3691421737) (lf 3691421737)) (node (lf 9076798002144061472918) (lf 7010429357724455305228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163)) (node (node (lf 12953329823) (lf 128653330300956) (lf 12953329823) (lf 12953329823)) (node (lf 1581246) (lf 126458065109076) (lf 1581246) (lf 1581246)) (node (lf 1585320401054597152) (lf 8191210135125922136086) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490125))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 8264916056523206393896) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 136353669906516) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 8191246163922941165590) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1400971) (lf 774711504212951080) (lf 1400971) (lf 1400971)) (node (lf 26940786663433) (lf 100067101294636) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094859710474) (lf 693631316683603980) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407411962027) (lf 8191264189316566958122) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 12483387450) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 117659824472116) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 1103500668712976446) (lf 132505178595533) (lf 132505178595533)) (lf 991349)) (node (node (lf 10404098780955983101962) (lf 6862963500321660567580) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362510377) (lf 128655343566906) (lf 4362510377) (lf 4362510377)) (node (lf 66526426882133) (lf 7969660049559096819724) (lf 66526426882133) (lf 66526426882133)) (lf 3440925))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 100066832859176) (lf 11476983971) (lf 11476983971)) (node (lf 6778626117) (lf 1117015860944076896) (lf 6778626117) (lf 6778626117)) (node (lf 6778806341) (lf 6272631663363885400096) (lf 6778806341) (lf 6778806341))) (node (node (lf 7526974222789667537028) (lf 94564711235595) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11342758052) (lf 116559775957036) (lf 11342758052) (lf 11342758052)) (node (lf 1495237412451287052) (lf 1103473178103300116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 8191291221909447508030) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408787) (lf 116557293060180) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 6124949611188743929864) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 10478020867438799962132) (lf 8264952078723155656732) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 104466155454634) (lf 9150593972437638709312) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711950553) (lf 7674584201973245181964) (lf 16711950553) (lf 16711950553)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 9150539916047970631720) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 1117024657037197412) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108016365720846502) (lf 8191237162221244547104) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433745) (lf 98962757812235) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 8855256909476329340980) (lf 129205167055019) (lf 129205167055019)) (node (lf 8117504253868195217548) (lf 1103489670912180246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080995317645164718)) (node (node (lf 10256632915856606773254) (lf 1053965467167572064) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557072917) (lf 8634031089679745056822) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 7453232278088559411208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260675)) (node (node (lf 2214846487) (lf 9150422815860589019164) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 1035940071327170636) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810589) (lf 7453376395475658784780) (lf 1810589) (lf 1810589)) (lf 3211577))) (node (node (node (lf 1237127) (lf 819740903416971292) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 9150638995239772962856) (lf 127004935774371) (lf 127004935774371)) (node (lf 729159) (lf 1103472077786349576) (lf 729159) (lf 729159)) (node (lf 991333) (lf 7453340380972290916390) (lf 991333) (lf 991333))) (node (node (lf 5435957261) (lf 100062269456395) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 8855301945472603127860) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 134701314867238) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 14563860629) (lf 1117021359777448042) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 7969885227341442498568) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 12819095703) (lf 116558702215196) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 117661971955796) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025162911) (lf 7453250299084138692628) (lf 123710025162911) (lf 123710025162911)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 6862999535715749363752) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 9150593984532266614870) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 7010483408616565243930) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 42333143932933) (lf 1080956277062172679) (lf 42333143932933) (lf 42333143932933)) (node (lf 2751782921) (lf 7822284272944942678060) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 134699570036748) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690218) (lf 936856480001851440) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161191059) (lf 1053947873035026443) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579089) (lf 1103496271069052996) (lf 132505178579089) (lf 132505178579089)) (lf 2040053)) (node (node (lf 12550643867) (lf 7895981168451274506268) (lf 12550643867) (lf 12550643867)) (node (lf 1405158271735988264) (lf 9150503900445091135552) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6510288981) (lf 6125012663782550487052) (lf 6510288981) (lf 6510288981)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 8633913988392851816488) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 126458870415456) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 7453250305681208459296) (lf 7449927751) (lf 7449927751))) (node (node (lf 139275) (lf 1116987274916986924) (lf 139275) (lf 139275)) (node (lf 11342741640) (lf 1116987273641754668) (lf 11342741640) (lf 11342741640)) (node (lf 130306155323595) (lf 1103490770289606676) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143398363182) (lf 7969885260326791331908) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12147990677) (lf 1053958868151468043) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 7896071254737473241142) (lf 12282405043) (lf 12282405043)) (node (lf 1761491) (lf 7010438362724686807048) (lf 1761491) (lf 1761491)) (lf 136905708437720)) (node (node (lf 88521223397525) (lf 9150395794262824747036) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 1116998268758032448) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832722075) (lf 7231889365801174908940) (lf 14832722075) (lf 14832722075)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 9150548923247225389096) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583311200390) (lf 9150666050922397696102) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 7453250307880231714852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 1116991672695062580) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 7822257255745224917044) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898083468) (lf 909811795379175450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584210993)) (node (node (lf 84023517546408279781031942) (lf 136348502524004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566751396) (lf 1008906378800791606) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761367) (lf 7453250292487068925960) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 4228112411) (lf 8265006121918684200988) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 13691027532) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832804045) (lf 7010438369321756573716) (lf 14832804045) (lf 14832804045)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 954848888546885643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 136350717116456) (lf 127005875298467) (lf 127005875298467)) (node (lf 663621) (lf 1103486371437723656) (lf 663621) (lf 663621)) (node (lf 8121098281) (lf 7969876236634862157862) (lf 8121098281) (lf 8121098281))) (node (node (lf 3288604689) (lf 1053942377423388726) (lf 3288604689) (lf 3288604689)) (node (lf 95119165653132) (lf 8265060178308352278580) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893198023) (lf 1103500667102363686) (lf 13893198023) (lf 13893198023)) (lf 2023669)) (node (node (lf 10805747849) (lf 16643981323) (lf 10805747849) (lf 10805747849)) (node (lf 855784546461073558) (lf 105565599039546) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976533143) (lf 5534689831825006821388) (lf 122609976533143) (lf 122609976533143)) (lf 3195157)) (node (node (lf 53328528777233) (lf 1053928081826021404) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362592305) (lf 123159530176596) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 7010483406417541988374) (lf 1843297) (lf 1843297)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 9150395800859894513704) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1117010363385938006) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 7231889373497756303386) (lf 7181475939) (lf 7181475939))) (node (node (lf 86321394720901) (lf 11274616843) (lf 86321394720901) (lf 86321394720901)) (node (lf 2751766537) (lf 8855301941074556616748) (lf 2751766537) (lf 2751766537)) (node (lf 15772246211) (lf 1103496267310956556) (lf 15772246211) (lf 15772246211)) (node (lf 16175177963) (lf 1071975465952673840) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013756563) (lf 963882476215304203) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 1116991671688265780) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360118928) (lf 1103496271203270726) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7986667575)) (node (node (lf 6862900449933387776138) (lf 8855211860285916020764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 8634031095177303195712) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 7453178237092054122508) (lf 123709622509781) (lf 123709622509781)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 864783494143279144) (lf 55528894275619) (lf 55528894275619)) (node (lf 116561454579844) (lf 131956428636256) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526599) (lf 7305766425083811184672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647179) (lf 819754097556504628) (lf 647179) (lf 647179)) (node (lf 90068884478223274941366282) (lf 128654404042796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 1103503964429336596) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 8191327254005001420868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295670933) (lf 1008923970718318603) (lf 14295670933) (lf 14295670933)) (node (lf 12550856883) (lf 8855301946572114755638) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 6125012661583527231496) (lf 1728659) (lf 1728659)) (lf 208915397509180)) (node (node (lf 121506840682637) (lf 7822239228152575868956) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124061) (lf 128655746220096) (lf 4094124061) (lf 4094124061)) (node (lf 122060556353738) (lf 855760899175481356) (lf 122060556353738) (lf 122060556353738)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 98965106622475) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 1035920280117870632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486466157489704943750) (lf 131957099724906) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098343) (lf 972867685371478052) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433759) (lf 837769595577647158) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 9150422829054728552500) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1103496268653133856) (lf 6376005711) (lf 6376005711)) (lf 132507124990160)) (node (node (lf 14429708439) (lf 1138788) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 1053942375477182518) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 7305766411889671651336) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 6375858207) (lf 9150449837458353291292) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 9150639015030982262860) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001999) (lf 8191048004439824875540) (lf 53332690001999) (lf 53332690001999)) (lf 3162431))) (node (node (node (lf 756683911430455428) (lf 1035913685531148316) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 8264952087519248678956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565257) (lf 1103496267042521096) (lf 565257) (lf 565257)) (node (lf 61030076604459) (lf 8191246172719034187814) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 864793387331960843) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 134703328297008) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 87970997764232) (lf 7822176177757792567324) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220062870) (lf 9150539925943575281722) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 6124985642184786214924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277079)) (node (node (lf 10625756967207516225552) (lf 9150620974244193681436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362477601) (lf 1117009263874310228) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 8191102048734865047574) (lf 53332287299617) (lf 53332287299617)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 7896026211044618059816) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 9150666042126304673878) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7969849208440028119066) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 864785690750451723) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 9150503889449974857772) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 1103464382010146836) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7969876249829001691198) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004465157) (lf 1080976068271767563) (lf 29139004465157) (lf 29139004465157)) (node (lf 91882494649641645491191848) (lf 126455917625396) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1728595) (lf 1103512764549021776) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 15944730714125) (lf 7084360458003596869660) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 8634040102376557953088) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272279) (lf 7453205258689818394636) (lf 15101272279) (lf 15101272279)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 112161460944936) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839118407) (lf 1117019159478976612) (lf 5839118407) (lf 5839118407)) (node (lf 135805726941351) (lf 8781505950983259668512) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 864790093830291508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 7527091336166825705524) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301325) (lf 1103473178237517846) (lf 121510062301325) (lf 121510062301325)) (lf 131407411994799)) (node (node (lf 117110136283269) (lf 1117010364661170262) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 9150503894947532996662) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 6272640657369000624136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16376496348)) (node (node (lf 990878240020267148) (lf 7822257242551085383708) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 9150539935839179931724) (lf 4094074925) (lf 4094074925)) (node (lf 122059885199514) (lf 7969849200743446724620) (lf 122059885199514) (lf 122059885199514)) (lf 3424565))) (node (node (node (lf 188423) (lf 774704900767711243) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 11275108392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 1103458883646619656) (lf 4765294601) (lf 4765294601)) (node (lf 843817) (lf 909818389160394790) (lf 843817) (lf 843817))) (node (node (lf 1187857) (lf 954863185889493046) (lf 1187857) (lf 1187857)) (node (lf 33538124849165) (lf 7896071253637961613364) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731147) (lf 1103490771363348516) (lf 7449731147) (lf 7449731147)) (lf 16175169744)) (node (node (lf 118209782210711) (lf 15435874315) (lf 118209782210711) (lf 118209782210711)) (node (lf 7986405415) (lf 126456051843126) (lf 7986405415) (lf 7986405415)) (node (lf 122610110881991) (lf 7305793433487435923464) (lf 122610110881991) (lf 122610110881991)) (lf 3244301)) (node (node (lf 14966595743) (lf 954848889621086236) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 8265105231896812109908) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576312102153994270) (lf 8191075026037589147668) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3350935))) (node (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 98967589650476) (lf 26940786663461) (lf 26940786663461)) (node (lf 729097) (lf 666609718516678668) (lf 729097) (lf 729097)) (node (lf 13355992207350703931434) (lf 7674701312056231444522) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14027071633) (lf 102263910334522) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 8634031088580233429044) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 118755510911024) (lf 6510223437) (lf 6510223437)) (lf 1859763)) (node (node (lf 118757994446984) (lf 9150341751067296202780) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623157) (lf 12483067962) (lf 8120623157) (lf 8120623157)) (node (lf 9076798001593970114710) (lf 7231790286609372577804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 15100813471) (lf 9150666010240467468316) (lf 15100813471) (lf 15100813471)) (node (lf 12953567392) (lf 9150639019429028773972) (lf 12953567392) (lf 12953567392)) (node (lf 123710025179345) (lf 7305793441184017317910) (lf 123710025179345) (lf 123710025179345)) (lf 3539277))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 774711501595705384) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 1008923970986836054) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764496) (lf 7969930271034297679894) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1663115) (lf 819747494782369803) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 7084387488397454164012) (lf 3288670247) (lf 3288670247)) (node (lf 12175328513094792527882) (lf 1103469879031496716) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 882809985133166640) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 105562176782400) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 1008905279289163828) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 972881981371777086) (lf 132506252353743) (lf 132506252353743)) (lf 958565)) (node (node (lf 10404224882845061103626) (lf 7084324429206577840156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120705077) (lf 9150666026733141884986) (lf 8120705077) (lf 8120705077)) (node (lf 6510288983) (lf 8191020978444014092300) (lf 6510288983) (lf 6510288983)) (lf 3473693))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 7084387486198430908456) (lf 12013854883) (lf 12013854883)) (node (lf 6778691653) (lf 15033204832) (lf 6778691653) (lf 6778691653)) (node (lf 6778560549) (lf 7453223284083444187168) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 1035922481624170540) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92919873962120) (lf 9150593961442522431532) (lf 92919873962120) (lf 92919873962120)) (node (lf 1495239061920055308) (lf 134700106907668) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076833871) (lf 8191327250706466537534) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 99516339626131) (lf 116554944118795) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 837769592960401462) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 7453115184498247565320) (lf 1745107) (lf 1745107)) (lf 991351)) (node (node (lf 10478020867438799962124) (lf 810733701544968220) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 104466155454618) (lf 1035933474257403968) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117015867454570708) (lf 7969732107153134878732) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 116559507521576) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 16107044964) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071983720075411622) (lf 747687701318516772) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695889) (lf 1035926879670681652) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 9150404814656219037748) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707800064226900869260) (lf 1103490770423824406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1076488969238724782)) (node (node (lf 10256777031044682629126) (lf 1053965465221333003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538661720085) (lf 9150539923744552026166) (lf 33538661720085) (lf 33538661720085)) (node (lf 9002984002601856041108) (lf 7674593206973476683784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 4228128799) (lf 102265050841116) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 1053954470105088076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 7674755338759085572108) (lf 15101305045) (lf 15101305045)) (lf 3227961))) (node (node (node (lf 1368199) (lf 837755296490422283) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 128654135607336) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973270537) (lf 1103473177297993736) (lf 5973270537) (lf 5973270537)) (node (lf 8120999977) (lf 7969849215037097885734) (lf 8120999977) (lf 8120999977))) (node (node (lf 2214731785) (lf 100064887078966) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125925) (lf 9150449850652492824628) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 1103486373450989606) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 10805764233) (lf 15704580202) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 7822284280641524072506) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 8191246156226359771144) (lf 122609976631495) (lf 122609976631495)) (lf 3260687)) (node (node (lf 14966579351) (lf 9150548916650155622428) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 1008922871475208276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967038159) (lf 8191291198819703324692) (lf 14967038159) (lf 14967038159)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 7084360464600666636328) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 123159664394326) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 6272631660065350516762) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 42334217805837) (lf 1080956277062172683) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670245) (lf 8265006130714777223212) (lf 3288670245) (lf 3288670245)) (node (lf 15772262603) (lf 1103486371706159116) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 972885277557686320) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 1035926877187637300) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 1103500669115629636) (lf 132506252353681) (lf 132506252353681)) (lf 2007253)) (node (node (lf 10671579283) (lf 774704904525938716) (lf 10671579283) (lf 10671579283)) (node (lf 1405189058732671028) (lf 7896161332227578953792) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 66526963769429) (lf 6272586616372495335436) (lf 66526963769429) (lf 66526963769429)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 9150422822457658785832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366530) (lf 9150639026026098540640) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449927719) (lf 855771894291759136) (lf 7449927719) (lf 7449927719))) (node (node (lf 647185) (lf 11543085063) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 11543543852) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1103496267847827476) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 7969903274725300846660) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 14295474325) (lf 14295474325)) (node (lf 12550840499) (lf 8265006136212335362102) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 7305586267904576503816) (lf 14430134467) (lf 14430134467)) (lf 16712106200)) (node (node (lf 88521223397517) (lf 98966515908636) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362575931) (lf 12885721152) (lf 4362575931) (lf 4362575931)) (node (lf 14967005339) (lf 7305676342096147333132) (lf 14967005339) (lf 14967005339)) (lf 3506477))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 810742502202319010) (lf 117659019165736) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035941177349128326) (lf 131956831289446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584145509) (lf 7674611236765148987428) (lf 7584145509) (lf 7584145509))) (node (node (lf 1302663) (lf 1116991672963498036) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 8264979113515059462196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 1103472079396962336) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 12282159251) (lf 136348770959460) (lf 12282159251) (lf 12282159251)) (node (lf 134152566751380) (lf 9150593966940080570422) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232775721031) (lf 909801896485978120) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 6375596059) (lf 864776897073512476) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 8855473095452583051340) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832803997) (lf 6125012668180596998164) (lf 14832803997) (lf 14832803997)) (lf 3473723))) (node (node (node (lf 9731907717) (lf 1008892087498440732) (lf 9731907717) (lf 9731907717)) (node (lf 127005875364007) (lf 7084360466799689891884) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436383241) (lf 1103489669972656136) (lf 5436383241) (lf 5436383241)) (node (lf 925737) (lf 7453376409769309945894) (lf 925737) (lf 925737))) (node (node (lf 5436088337) (lf 1116992772475125814) (lf 5436088337) (lf 5436088337)) (node (lf 129753983303844) (lf 918833286741590068) (lf 129753983303844) (lf 129753983303844)) (node (lf 14966972619) (lf 134701583302698) (lf 14966972619) (lf 14966972619)) (lf 2007267)) (node (node (lf 14563942549) (lf 16644137080) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 8265096210403906191418) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068439) (lf 5682263784414951669772) (lf 135804653068439) (lf 135804653068439)) (lf 3162391)) (node (node (lf 53330676293661) (lf 1080949679992897564) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592289) (lf 1035944469373681748) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 7231862349700968775702) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 9150621006130030886998) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 7305676349792728727578) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 11275427880) (lf 95118293082253) (lf 95118293082253)) (node (lf 335909) (lf 9150449846254446313516) (lf 335909) (lf 335909)) (node (lf 8634004080183119200394) (lf 1103500665357533196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 7305793463174249873470) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 1008918473160097803) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 12080414772) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906966672) (lf 1103500669249847366) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712130791)) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 9150539929242110165056) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 8781343810401557757964) (lf 136903762043093) (lf 136903762043093)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 9150449844055423057960) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 136354475212896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 7674701306558673305632) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 837768490630152203) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 9150666019036560490540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 999880489391865876) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058063) (lf 8781560015069509140550) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626117) (lf 117654455762955) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 9150449851752004452406) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 7010483398720960593928) (lf 46734814781461) (lf 46734814781461)) (lf 2007277)) (node (node (lf 720662262378037388) (lf 819740900799725596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362575925) (lf 9150666030031676768320) (lf 4362575925) (lf 4362575925)) (node (lf 122060556353690) (lf 909804095509233676) (lf 122060556353690) (lf 122060556353690)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 123154362793995) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 810742502202318980) (lf 1053934678895788072) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436399685) (lf 136355146301546) (lf 5436399685) (lf 5436399685)) (node (lf 925799) (lf 7231979450987862016036) (lf 925799) (lf 925799))) (node (node (lf 1695903) (lf 864791188308672523) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1103500666699710496) (lf 7449747535) (lf 7449747535)) (lf 16175186156)) (node (node (lf 14429905047) (lf 1053968765970890854) (lf 14429905047) (lf 14429905047)) (node (lf 4228309031) (lf 1080963973644058678) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215151174) (lf 7453340364479616499720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449)) (node (node (lf 10805829787) (lf 105563585773596) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 128656551526476) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001951) (lf 6272613642368306118676) (lf 53332690001951) (lf 53332690001951)) (lf 3244351))) (node (node (node (lf 1138699) (lf 1053928081825431563) (lf 1138699) (lf 1138699)) (node (lf 8486322024707362447494) (lf 810742497637990444) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 729169) (lf 1103500665089097736) (lf 729169) (lf 729169)) (node (lf 13355992209000575549514) (lf 8781559997477323096102) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 14026940557) (lf 864793392365174842) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 7896161325630509187124) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 134703462531120) (lf 16040845519) (lf 16040845519)) (lf 2023635)) (node (node (lf 972865490509791368) (lf 7895963154052764991516) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 1035930175722520634) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 6272559594774731063308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293463)) (node (node (lf 10805829789) (lf 126454307012636) (lf 10805829789) (lf 10805829789)) (node (lf 11806208975238779502624) (lf 14227898452) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401457315920) (lf 7305766419586253045782) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 8264961092519480180776) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 136353804124246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7969876230037792391194) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 918828887084204043) (lf 112711552835717) (lf 112711552835717)) (node (lf 335881) (lf 112161729380396) (lf 335881) (lf 335881)) (node (lf 44535388872717) (lf 1103469879568367636) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 7674737351848366751806) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 1117004867103031372) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 9150639001836842729524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1103503968992739416) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 33537051025421) (lf 7527082315773431414812) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911276699) (lf 9150548936441364922432) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885015) (lf 6272631652368769122316) (lf 16711885015) (lf 16711885015)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 7896161319033439420456) (lf 55528894275589) (lf 55528894275589)) (node (lf 6912860231) (lf 15435874404) (lf 6912860231) (lf 6912860231)) (node (lf 131407143297191) (lf 7305793446681575456800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 954862086109429812) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 7896026217641687826484) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323533) (lf 134700241125398) (lf 130306155323533) (lf 130306155323533)) (lf 1080995317913796814)) (node (node (lf 7822230220957683957892) (lf 14362402902) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 747672308155727880) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3187075)) (node (node (lf 990879889489035404) (lf 8264979100320919928860) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094074909) (lf 116561923440716) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 8781505939988143390732) (lf 1843421) (lf 1843421)) (lf 3506485))) (node (node (node (lf 319495) (lf 810733703893778460) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 8855473075661373751336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973352519) (lf 1103463281693196296) (lf 5973352519) (lf 5973352519)) (node (lf 8121098341) (lf 972868784883105830) (lf 8121098341) (lf 8121098341))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 1140957193) (lf 1140957193)) (node (lf 11068316686594672508964) (lf 8265006135112823734324) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989319) (lf 1103496268921569316) (lf 6375989319) (lf 6375989319)) (lf 1007715)) (node (node (lf 7896026205551422750854) (lf 15436177510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 9150639002936354357302) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 7674728314962298044424) (lf 135804653084887) (lf 135804653084887)) (lf 3293453)) (node (node (lf 10671579287) (lf 8634031075386093895708) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 8634040113371674230868) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321431) (lf 7453223277486374420500) (lf 15101321431) (lf 15101321431)) (lf 3375425))) (node (node (node (lf 614411) (lf 10470088732) (lf 614411) (lf 614411)) (node (lf 2751782949) (lf 7527091331768779194412) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 7969849217236121141290) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 936836693155217544) (lf 1053944574500093963) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3154468903) (lf 9150539922645040398388) (lf 3154468903) (lf 3154468903)) (node (lf 7583965261) (lf 134705073340464) (lf 7583965261) (lf 7583965261)) (lf 1728691)) (node (node (lf 118757994430600) (lf 92369446043676) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362526761) (lf 126456320278586) (lf 4362526761) (lf 4362526761)) (node (lf 1777753) (lf 7305577262904345001996) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 12953567392) (lf 128657088397396) (lf 12953567392) (lf 12953567392)) (node (lf 123710025179297) (lf 7969876227838769135638) (lf 123710025179297) (lf 123710025179297)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p29605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151233fc0850cfd113e034844e82bf01940af40a581020292051c081014502a604080a88a971c3c2a545478e1e151a2a1c70f0a8515263878548869f1c441a743538e220d4a395c70d0e550656041819488a301a4228445380d2114a226c06908993f2638b8f069dcf1c447734ee1882a3b8275fc0671d7d3f1e18a8f7e8f431e8415a4f799ef201b27e2c61f00613f0e34b873c8f5b20d43d64fc18d3e0bba7dfc2fb01da0fc418d4f6186ae1e623d1cf610f4505160e6805f06be05127dec02f04a93eee00f802d089d115603484549f370a147cd4fb99eb61f5a7ccc5eb1e6f14b42dd47db901a1f6a3ccc30500be07347cc87991e6d3d4e0e58f4586b61e723ccc79910761f5a3f9c7dd0fe51d86076807f1ea617d47a287609f6f00b400c843480eb018c03a4fb5821600c27d9c1d901b53d1e10e8250856f3d1c15b4fb182ce15da7d6c30f0d8d3dd613e8f348ecf017c7d640bd8ece02f27a9c4d11ee91dce27380da8ecb13a406d47598eb2024a375c05b017a016c3b08765107e20ec3a787731ea601b2204c4090dd53e2e7c581f49f43101c7d04f2f9e5e02f27d7c2ff1e6d1f963f287ef90821fba7d6c35704c13d6605e8f59028d3eae2ce860e9f4f073403d8fa69f530d7c3ce4fa7820e3e961af8f768fb300d404943cb817a1d9c41787d907da0f2a3b5c76b01793e8e02d81469f4319d42434f9f8ec202f27cec0bd0ec220fc3d983f506413ce679c825c9f3703a43ce4f99872e0f1a7cbc7530f6d3e56073828505f21e727c9c3f106413d0609681be8f3b016c7b2880d0f3a096c00780051e813d9602d87570eee3d92797cf2f04bd3d2641787d88f4f20343d347ed843e0bc23b1c7dd0fd91d663ac80bc8ea31d8c05e4183872e02f47a4818282431d440904f799ef207c23aec7530eb90516083814485670e5c1594f9180fa0aca7c7c1e106ed3e3602d80e7038a07c40a28f8b9eb61e3a7c4c57f0c111d7e3d3880d0ebd3e1e107860e8e8f1e9c009880d0e8d3e162be81690ae5211e351864c8ed31da405e47ff908e1ffa777c0f70db91e863d08eef06351f7e135836e8f9b1f7c3e64f8383c20fa27c0c3c307f506ce0d984008edb058c1b941b381ea06ca3a6c74d0f991d463b688410ea13dfe27580da9efb059c1554f6b81e63daa7a3c0bd1e8e1e8a7bdc83b0f313de63c7875390761d4a7bbc05d017a3d640a64f7581e202f27b9c8510f993b1606b83e8863f1e8c7b0831e8eb721043ad48379e660c7a375c6eb0e6a3b1441b484990921cd27b8c24105493cbe79787989edf08242004f6780be3d9a3acc761107e1d627b6c0e305b60c7a7b5c0810086028a7b4c76501791f9e41d87e69ecf086c12e47bb880e1554221474380ba1eea39fc05d01d20a6405e87610eca1cfc3a1874f0ee63d96036800302893d8e3ad8f6190821ed27afc08709ca036a7aecf5901791eee3dd80bc9eb720ec3b94f598ee63cbe41d87648f771d9c77481448e931d243dd41b3810206cc797476f907e1dba798c06d017a3cc43a7477f905e1dfa7abc20108013d561f481db08013d4e13d827106aa05127a8c1cb02893d3e1fa831a8f2b20fc3ca477b90821dea7a6c2f3010a0c3410f82d09e9702f47a4c77b1e8f21043b14f458e7e1e340f94f4380be0a0c1fa825b03e21e5441f878c8eeb1dd4417879a9e8305140368f3f8ede20fc3a74257810a095a79ec05d02893cee3a4879c9e731e7405e87490ed1095e18682cc849f093c00d82569e6f086c12d4f3586363cce05e87b31e6320fc3b04f2f8096028a796c0c507d13cae0338311043a09c21f1c0491d9d0f861f180d507c11cb610784008b2f1c3c2cb872c9e53089c11487009dfb174477e4f278b463c1a792c20b01b53c8e039817c9e43055c1b94f1f83fe06fa78ec12d1e371c4478d484381fa084a3a6c74d0e27210c39a45578e2611042ab4f1b865a0d3a78cc1e91e260f9278bc71b1e0d2116408874b8e96211439a4f15844200c23efc74d0fbd3c460968f109e2703642f54f118e1a0cbc1a74f0f83fe04bc0dc4f0d8e1e14942cc85cf025e1512785c70f065e04d41a74f098e32167c783c70d0e5920e641c86ea9e0b1e14400c83d10013c0e07e84009e031c3438b872a9013214440443a9874e0ea419d82ca8f7b20f43de42078ba2026410381ba9dff08b418782ca9dfb081404c81ba9df70c34164451b86160b2a288c511018e146a77cc7090b06147c29d4ef7874e0eac042821f061a0b2a77ac56d0ace04621a6c71106993bce7798d6b08c23592779c47708ca358a778c31f0f2a3bbe41f87b28fab20fc3ea4eed80d2113c38e844c9dd71fa4774c82f0ee93b9e197834c9dcb033406980309dc71cd440c883d1091088611082230e013b8603484ed08993b7e27b80da9dbb17242644edb8d3e1cf2397c70d0e5d3b6627485189daf0354109457b8246091401845758af61bdc2ba4ed589ce3b4e034840d089d3b4627385189d9f018c07d80749d9b018c273844e9d97139c2264ec98d3e1bc4763c5d10e793b1642888428cff19fc18782cc9d8708941644c0b8b921cf25f4c6ff0dee09ac1b94be18c7e3afa54aca9517d216146054a958b12163c5f049d387760f0454a499593a60ee44ca452b8a5214ac0184ec18e660cac1e283af07313afe112830b04f13af627f85031785) (ReplayFast.packedGroup 6 0x1540184f9184320b647c850e78c361c7c38047a385ee0c6c3d18f90a1cb0364063827321c7006c03a50e18d9e0c8286fc1df021e057a86ec55d21b713cc22950af89da42ba7aec1c51eba052a86cc1e107420c341ef50d787423bea86ac3d1066a0e92869c5d1014206fa867d0cf14222854868c66316292846336865f1421433e5918a139426199c58950cd8b4a1cba865c3591be5432628f85810a79431e096834ea18b173c83450c38df2430609a834ea17f1be41a750bd8b8e150a85dc52d0b6d42e60858194a16f0c341f350b58bc2125a859c5270a8542c634a873ca15f105422750ad8dee3c1a855c819104510e60298432885f10bc00e8438a15303dc05350a7809e10c6259840f08614296402884aa1471c6478350a18ff2128a84fc5c10a4e151284ec32f0755426e2938548a0cf01e403e9066a0e302848385099865e0d3a33dc713104219ea84bc1570e4215f284ac32d2111424e3908370a12314942a3508f900214ea846c745104a19f2845c5250a891eae41087aaa1131c840ab8370a10f1c4439e50858de61cf2841c5c3091e16d2840c5c520f941fe41087f4a0fb06342db507b900214f283cc30d07c941de3c58734a0eb091c807413982721522839c8210e2541c60df84cd03d613e42fd506f8a4e16d2836c6ed0e793e260f58f88a0d704ec1a85069825e1512833c31905c11f3e3d687cea0cb047c0d450638f620b8a830c39b1ee61e0a82fc71306523dcc1cd505d85820e9282dc32f07494166194839aa0af087c165450180fe01e4280505580fe01f482645018a02128a829c07b00f20eec828c1ef034d413e274850f01b5413630a867c9f070c341d08f828f0f1fe43c347eb80be1fac3f38f3b1ed2412e005825ca09301fc26e8814a08f170c2dd5045809e0292821c397079d3ffe07e8ffe9b6b0bf41848db49dd7077407e87648f7701742aa87bb1dd60532820c2fb07e20f1a81fc71104a540f630c868aa0771da43ed83c6a073172c0df50379b9218cc6e2503580860292819c5e70a5a16d2818c1df021e0652817c69f099540b606380c51f7a1864361502b86b23cf2814c115065e0652813c3f1038e3de2812c52d0b7e177c2da502382be15840bf50218216075c0d68194a03f093c1288331069d0ad616a821905693f162a8814c8c7718847e246358c6a18ec380501d8832105c380418380fa0c040c142b780fa0c041cb82b6828b0d7c0a2877504b5406e1448faea0331044218501789ce113a80ac5250a85404e0ed83e4a02313d4227500f865a0d32806c4f308a9402e03281e501b502463ae8090a0131a5c348500786b63eba1e6c7db0799401613d8074a0070d5c7d74fb380ca3eca800c0d90a253ffe30082129ffb173439e4ffb87aa036a76fc1e91dbd3fe635980da9fef04240af4ff5806e01b27e3c1e500ca3f1a7f9c62b089d3fc602380749fdf104421a474d8e9a0e627f6c4f71f793fae206844c9fd30be431786cd0d513b7e18a8ede9fc313cc7f04fe786b63d447f2c77504bd3f8e34a86909fc315b42294fdf89e611327eec35b1ea13f6e2b6844c9fb3139c2894fd7881a15742264fd5881a10c27e9c02f08653f4611082509f9f1c3439e4ef185f218bc3668ef104b93f362aa814c9f7b0c543624fa78a9a18ac22a4fa38442095218fc31509ea036a15ac2f7063e0ad27d0c31507cd3e7e77186289f2b00ac088834f04a93e4e07980749e8710342194f39881a10d23d0c07d05aa08643d044118826104438042eb85d61cf2797c0351ef1213617c884c93a73cec3ab806c932b03f428948518ff6212a1bac7d507990db61b686f906e9213e39483908dd7019c375484d81da3d0a3d0c2f70f41210600e8fbc8eb301e43ac483f80be3ce241ec05f1e5d15ee098857a856701f4159483b85f63e4a41cc07f1f41177627185dc906b0c147d347bb89b61eea419c1c51f4520c60e28f948fb301e43ec406d80b601b233dc7310cf519f6398867c8cf31cc433c46778e6219da314c7070c51096e02f825a812701e404942b580fa0ad20c2c07b0309061e03d8186890701fc241444380c2110a130c05f04c1097602f825c84bf017c12f414d80ba05320a3c05d028d052602e8148829701740a5448180fe1202242c07f0909024603c809086931c2c1a445418e12150229fc7090a7d14f6384853c890f01fc24343998e660e621cdc733073514ee384853a905f274c4ca482b907a20e240cc83d10311f1e41d87c6902b20fc7cf47e3907e20aa3e9c7e30fa51f063f187c08f631f8c3d8478b8fc61e2a409c8151025201640a88048ff720543fd4789902a1e22412c83510491fe641a87f8903720d440d482190a220823eec7dd1065203640688308f9720343e5480b905e202a3e4c82f0f911e4641787908e8321043a04735909e1cd2425c84d0e691d16425873480271d1400947418e82004a7bcc0e700b63de27e5c397039a0c041e34faf80be3eba7a8c10700ba3d42787c5cf1e1d165e38c85969dff021477f451b810a146a77dc0851df53b2e0348eca9da303ec76840ab810202aa053c081014d0d46388835097c3019c5f0427180ce09c224bc087092d09e6033827884eb019c13a427380ce09ca13bc06704ed0b4604282d08593021416442cb810a0b2a166c08505993b0e0428ec2859f021416745458e1e)) (q (ReplayFast.packedGroup 6 0x470619783a6a37f3fdc0bf51bd81ee02a28ddc2d51f7d46e610b827f04b544f610d913ca36f10a487b491f877e0f0453d48cf919e253c43e891f023e10a465551b58b8e15128d9c661236145a633086570cd630f2779cef308d245a28d8c66f0cd6296a8d7c775029540d60799034a35b26244c78429131546ae10f8250a353149c2db51a78e0210448d2c61d0061468e2068ecaa3430eac1f4451b844a146a8cfc30506ae20f28cec0e700d9466e34b861f091a1a2a8ccc5cb22e1465e01b80e900d916262c48b910b0a2e922c4c5810b122e5a8cac1e507cd1b0610e82788d7f1afc06c86c0a327007422651538c66454a8c8c6f10dda15f28b7c21722dd211642285faa31f01a403286f10e1e1bb42be85a6a31b180c39e518b838a03b47ac518986aa4362419c54d106536ae03c807f1b55461e2aa8146a30b11d423d8eaaa30711d468544c98b8613228b3d1671aba11b46b1518180d2019c38e8648a2cf11848b3517f86be20c28bec2db012545ee1588ec0a2f303a414282f9102a3d643a7800300d945de23284711ab945d623a847d1d5945ce10d883e9ecf0bfc7b351178e42445a8b8c69d0e7945be13e915aa2db07140fa516b804600543878434a2d311ec23e8eb8a2cf116c6af51658df61bd42bc51638e223b1a325c3051f51191e32586f50c8d442e2e6908a9ceb123c345495b8d3e028426640d381a6008c4ad4dd98396442a4adc69b0d2a125a474c3c503de047c6ec45578aae1cac474895a9c0b05bc2004d678b86421a4adc06900c6118423d8d66927f147c29d48e981a6033c38c85ea8aaf155c39748e184c21dd40a645578b3e168c2bf88df1e0223842ab88e891c3033c069859f0bd62384395871712b6110449f48e180d2019c0328e0506b639d246fc71b0e55155e47088df11b6147c2ab85f7101320244075161803609c28afc6870d12190a820c1c7208145761f682830641456e17c883ea2b31bec37f822ea2af17140df5155842e454e183825ca2a300740118029005e14ac2a3514f9dca113a8a6c0c7018a1b1a8a5cf2904e145261f6829b0641451e0ea8309079d45160e581070299450e02e81d30ed14506297841d0e0144fe06080bf081e014c018513d85fe098289dc5c3091240ca89cc7111db50846108850b0c1544de2788683083a125a89ac745104a19da899c6150c2e2f12898c5cb0c1544be0ed90ee8a6f1b9429b8628a2530f04894512d8e7606ec0dc804b014d44ae3fd881ca253023c893c7450ff2129a892c7210ae5448e02780aaa2431d2c370853ca23f1804289511d86a63cde0b684009cd303340658087010a1bd438b8dca9c93233c08f887c9bdf37bc1ad8e489bf737ec1ad8e689c1707ac2004e09a14a43226ebc5a51e0d166e2cd90a28337021c0408029002e1a5c0cd4dd1900a14ea6e7c5d10991372e34886930d2a1b126cdcf810e99366635886d6833710d42654199833224041cb819a91c7020404288e28b2b171c2ca908a91b31374356880d0ed1235639a878b0351066e040808311aa24020ccc08511b206640cd819d1bad066646c8081010a35dc0cc8d989227021c04185c11225362e3e088069227149c2dd48d591aa0d7c6e58de90342362a479c03500d9235604080831c12373c0d08d8c87bf0f7c01280c902be23542cf896e91ab0324012815f07be2352471c69d05e12356851896e87bf0f7c1e183fb11a9236604080850106363c70581a11ba1235646a83df122623ca45ec081010a0bc23a6c73307661d321efc3df115b0324065889187d20fea432c7330e990f7e06480cb07be3cdc4488865004a057c05f8087115a24048128212915b032406583df1e6e224443288d9115a00940af808702c2059409a9025117a238c0f78e389203020404188f7920223dc6ec819d1b35244e1e2891292032404706412181be0484036511b8a32132279bc3811225243e01280170e221c3c09f48ef810e020c79b48919122243c47780c90196020404183df040217140dd48ef91de259610083fc921f0204041873b037605840de48ef915a1c4446ec5c50e7922f646e858f11c522d604080830b96080c0dd48ad915a23641c388b4915b0e041be88bc91230094064911b02be3c3446a8081010644741008161037a1cec85188ef1262243c38483c5075e0cac3998087010a0de41bf88cf11220d4c1a782470dfa22b4348874d12c9447601280c92236057c0408083036e04b485188ef119e0de4200890ea2370204041816502d206da46ac0c901960fa446a4dd3a0f621226c8d0a50a7523561fd88d49203374c0d08d9091ef06640cd8d7a91ab0094064815f11aa3c2448048d591ee0e0446a5119809e029a88bc1570a4a150c2bb857909e63b4a3a6c2b10e994456115822d0e01444e380822d0755444603e82f70ed11f9626c840708861f94243510f8bfe17aa886c4dd080e18cc221510b820e3d62884c497220f170c85d510580fe136c40a5103860a07547b44eb582620d4a722c5ef0bb5390e72185ef0bea3912721ceb50be6390a880c1e10742065287fc1db01b543f627a8452a1f714bc2b584190e0143e6296907ca1ef185431450f5a1de036c04183aa8937127424d8d7ca1e703f407a8d828f531f743d450f18c7e09e2877c085061a036a876c6970d1943ae08181071add3d6602e8f58a1d3) (ReplayFast.packedGroup 6 0x3a1470c8e4d1a9a06bc4528e2d00da1d543c881f30be624723e7c499014e012c0268043003602a428d82cb061a1f3c452888a8f9f065c03d807f1c22394c69c8ddf1c9639640d78285204e389a3d7c18d0b7106c6469820905020ba444f84990e7621dc06380f7092e00bc00e840f083616dc3e7885d015606c42a488d3113e12640558903113209543d747cf8e161a7404b8879077e1f3a43bc89f09321cec27f91190152029c00d801d009a21dc24b80d909ca0b2c48188990f5d240e39d88ff831a22862db86ff07551ebe44f873b00f601f445087af1c1e394472781af0c1638942f989430852248a3d7c7af0846249a3d7c23d0f5d229611d82371149228603d807f00f201f42528e150fea1ff40c68f730f62220c8f144ff8d020ba644f807f00f201f417483bd09fd220e03d807d20b121de025909a90bb031406382cb005e125a140c20911a6227c03f807900fa1e1c14082e909ff475c4a4428191a608243c3870b00f201f4398887705022174118873520c613fa42ec07d00fe393403c8db10e16227c3e78499110602ac025885c910701fc03e807b1c3201e46d881b110bb0d146f2428190ee234c104870b0f0e1f3c28d885d018a0b2c166801b043e09f603d807f00f20a046d58d951b4636dc1d0827d113a22a4153c0f9054d0a0644f849900f601fc07980ab050206c41d0888290bb234c385889f04121e1c3e7851b10ee217424c807f00f2228447f821f04aa011c02a8d2708ea370247fc07900fe368c03d8d9503c636ac03b8db704fa22a4153806311f21b6c27490ef223e227247cc4f711eb0c3c06d489d80fe01e46dd8db71b3a0ffc1f891e11139228628d889f093201ec03f80a9014e006c021804d00960b2c18688830503384c708828111170a9c4544883832e01fc03c807d035e228414082a71116220c8e788a9911608f44414281850234e41428e52850309f41408d4e9143392c7328de31cba38ac6a28291204d21de46982090e16227c3c387cf093201ec03c807d09de125c017801d081e107420a85b110ee363c70a8e172152115c70d487780f601e428d82cf05960314186830f014e0e9c6cb8d931b1a1be4436c6330c9a257242ec70b113e1e1c3e784990d4121462798fd68f9f1cc434e894b20e641523c3c3bd05d213fe44f807f00f21a0427f88a48d03227c03f80790d3a14064a584ffa0aa475441342e992c21a74454420991a613fc469820910a21e1c34087330d320ba4850889f093201fc03c807d0b621f3c6798c930a0202a447c80f507420ffa428c699077a22c23d7c42911411e1e469870b10a21406469889f00f201fc8e842e9a142227c385807f00f21e1c17487450ff24742174d0a1113e1e1c17484ff0d321cec03d807f00f21a042d78877094a10848f287af0f1222044a981a90852046c2a4893289ff42844b442e9a1421e1c44f870b00fe01e442e869923b60ba43a287f90a0212944a38421085213fc8e4892c85d31a6403d807900fa1ccc47f818d19960ba4642485da14225a448890a10f0e227c385807f00f22174833886d11ea1d143fc8501094a251c2108429114216848e448f58e661a040c691e290bb42843c3870b0f621eb439a91e90d021f3e0c689028d0301ec03f807d199a1a046654787876e47bc34c890c8413234c104878723d61f3c1db83b111e91f3e3c391eb214201ec03e885d121a23d434c832912121f3c1cd485da142227c39d807f00f223e428084a3128e13e430384ff0d32217247cc7fd0ff21ec48f3485da142227c39d807f00f2140425284a3128e13e430385a1126e23e445091e90f5a419a3c3c89f00fe01e48e887870d32428442e8876921301e403e889d068e242243bc7fd0f6247923c3d0a110ba227c43b890d23e2251c280878720a547c644f873b00f601fc03c84ff0c0e182427c81eb09461e1c0d344ffa142227c2d084ff125947ae850873b23d547be1db83bd113924de2148936a3db168430351e1847a2422104c8d3214208248f08946a3d706342db85b90dfe0eac3408968a3c3428444f85010ffa1ec48f088b1077a47928f3d1e923ce1a6447f51e98e161ccc1d88744a3cf479c44cc3b1077a22628f3c70b0e8a1ccc8f151e580f201f4458834712a5478e03c807d11f60d1c44c51e18d3225a242ec3bf077a21dc34c885ca3bf1c2c03f80790152324c3a291dd877e0ef442e420991a61cec1048939841e18221a3c23d05c50826850889f0b4208241a3893689ff01fc03c84ff0846128c3fb88011df2167449c493780fe01e427f842309461fdc4008ef90b3a24da436d1db11490d1e2bf889f0e1601fc03c8429094a1fdc3fc88191002150429d86e10a6e0d1c3a24209913e1cec03d807f00f201f449686991142249c1de823d05c61ebc3c487fb094613e430581eb0412069c43651db8d3225224a3c89f00fe01e403e89470d32228c4a191d9877a475e11e82e30f5e47563fd91d3884a1292850d0a1113e01fc03c88270ff6474627f84a2a39b06348d450a1a0aa254a48ed0a10e89227e4a9807900fa19848e6889f0d361a5c4b088ab1237415411e83bd20c620a244fd1cd00f201f448e889f0d2a08f41de891b239f0b8c3d59054a39b1a7434f891ca3970cd41b751c98a4e42f28e3c21d04e9471637e864893a7274c12f51c38dfe0dca813c037204d))) (q (q (ReplayFast.packedGroup 6 0x1a4033806300b21c34435803f023e21ec1be8862807f32d46548cab194a32b462f81d5007e0c1426f80df0eb121ae0338065191e31fc6418c8b023e0d7c4314703a2d61332259c92f06fa236a172d08f1045063e2e184890916022417284b3095e027c04d818f010e0604157847f05a61cf4381886b10de22fc49089bd19422dba490c18110d61c0c15788c112b6248408f8ca1137d2486495892501aa0bd4187830b2172084c65c8ca5194632d46578ca9194e327c271805f03aa03c4490492592560b4406d802b044a07040eb813f194a327c6518cb5195e32a4653805f060a03bc26a892187e23dd2460c92b07f522fe5678b07134a2b4c45f8b0890df0aec0c880da90d72514460886f12421cc4599418f8112063c43582af08fe252c49249bd87620efc4de494b8e16021c4958181055e0fec4ad894b0e621cd44e38ca10f1641445b3494b92b62dcc4ef8b9506524184828492b861a44040f0801f01b5249657d89a1159a2bf45698707117f18541da908c90d70abc043847f03260af401886e7925621ac45f83bf0e1632c4492418f8e1202240c082af08fe252c373801f0326042c0c790ef07f6084c4ad89c0936327141be89b0938f32844e349c387623282373c13f0dcd27065c18ca113862704658c7310c2a4232650c73320bd2e0e08f8b33196e32c42f98ca092b70ec41df83b71375250e1c389f091d30ca483081a890430e1c4a646e7a2021c240c082af010e11fc39e870d0de61bb44ad8943032a40c406781d7006208941bb88e90e622e0c1db871316663dcc410867d0dce18541cd89c097071cc44eb8b338e120efc08f88d491d32ccc1c38b8313f223a45af4b3397660df45994943810e250a642c30f0d85256e88083fa92871c3415e81910062084c8c7894312b6346a4a5c94b0056007c0c9810f031e045487782d1061632124a1c57f128617bc2fa8e430a7237724a1c9431d6617c47204c938cfa1b9c30a839b15a1321639e870d0dda0ddc1fd8c8495a71ccc3988ad29297440439e894b0dda1bcc3869101010e0ffc4688031044a0af48188377190b2ba44b08b2493370eec1d7899a92c30e04564495b99ae17cc68f494b83ae0fec10949498e6219ea4a3c7311641250e29c8de70be2376a49bc1e72045060e0e68182856f073415b492d85123d4a493c1091f29248e17d915c92370a247a2490d85f64522484c0f121c123ee02f91029163135472248ab8b32445a454c0ed1e9d1eee0e987ba914b0c048214145860a0512451c2871de1227e17c8f9a807b00f48be489d88d245d244cc1cf030d220e0e98fc490db0774887483b83a240aa159c301056520e6076883a8feb136441c45dd83aa17723d7c5c50f5d1f662e091cc8f0f17444ad419b8b92066a33fc31321e114060f48fa089ff171487c42e983ba3ffa153c0df0fb10a060218f9284fb1a1477f420986163b0a0f9c055086506c634e86950d3602b40d880c7120602a20d8c69d0d2a1a6c05684971206007405540ad90ba21e4053407780ee1a54104894b11a6227c03c807f00fa1a648ec88aa812b013412a40778412234c174807700f201fc280889e80ef025403c807f036201f46d888d30d3a01dc06c82cb043e0a9a03bc281012a06c403c807d00fe36c434e851b1b56234c10482e9113e1cec056800b03e609f403b84f90da6128c6e48db70fea0a1c7b988211de241543d783bd110509f603c807d00fe36c434e851b00f6365406282cb059a006c10f83a11b46227410291ef04f90a9e6d18953047a22c20f9c095036201e403f869d11a6227c24c81f300ee13e425187f923bd07ce03c809500fa01fc0d88db10d3a146c03d8d9511a6031416582cd043e0e846d181f3054e227203bc07900fe371c27f8dc50d3a01f46d888d300ee368c10f878680ef01a403b86da89ff01e403e807f1b621a7428d88d309fe368c10f8255008e118c69344ff887636ac03f807908c6349c0318077206e191c4ae40778d3a01ec03c807f1b2a01f46d880770cfe0c3c1d080db03ae22720d8c8d30412227c24c84ff03621a823e7c4970a4e103c2a441b1836213943e741b1812a01f403c873b11a6227c24c8281041213fc0d8886d00fe125c481802f003a103c20a889904aa36b46d78d9f114613e425187f50c4e3dcc441c88311f5228e03c807d08ae36ca436c07b00f2146c34080d909e213b416582cd045a06342db8d8d1b2e364c37b886c8d03125c017841b20fa0b3a0d8c8d3041213fc8ee88d304120ba4398889f0e1601fc03c81b10d0213e448e4681812a234c44f84990f9e1a02445c4330a851a0603c807d1b66125c20784151b5a115c6d741b191a6082427f82e9113e126403f807900fa146c34084f90da6139425184970fea10540d848798036007443bc2cb01b2125a340c8d3041213fc340889f09320b2c01784970f9f13c436d478785961a0618786da83e7229445441b18c8e20844ae86170cf902564698209050206c40f980f70e7603d430580f3018a0ba4340889f093201fc03c807d0f9e02543c38e851d0638b42f988a31236250a3c3c0c505d2146c16582cd043e1e1c13e47cf80fe01f489180ab00360b2c7408d4d08de3a0a0f9c2e90d02227c24c80a90e7607cc3d7889883e71264053804d008602a40cb87310e1602b400080b100f601fc03c807d0f9e) (ReplayFast.packedGroup 6 0xe9a3e8c3a113611e1e2c78585181232c4603470392ea315a373cb1516de22e458f450b8b8a12be0c689b087ff28541bf8ac687472c045cc809f870e301200ac015138e0bc202cc7310c2a44d200ac0590142174400a807b010e122c3c38acb104a24943e8818b0a1501662e18059002a0abc23f8969013e3f3c1d1409f8e16027c1df83b110cd0e8e4308821076a22da04fccb112a5016604f80591399027e4e683a10b86122400a8079055e021c23f809f095e1cf464783ff074621bc07e8c87191a0fc448843ff8b861cf438683a109120abc043847f0dce21bc07e83fe8747216442d83a31171027e4e681930b86122c15e8015055e021c23f8fcf0dce00c404f87028dcf216c42a88570dce259c4294cf38e2e1932666c16b0545332e338865914a932de272860693df1c3c39e495181ae0f9a466c0870a8615142078fb490d3254443441398b9a10b409c486386fa2d5a410c9ef11721c1458a418f8e0a1c1c58a409b919a218c0c7809b19622082466c7050e162332651c1550ae932860f083e499370e1c1c48a389927007412948db870e236a645cc030cbe2fda62acc550cbe310a641c52f006130be1c38bae92eb1c2c624897517712e8e7e78c5690ff21fc5704ac195822b7a5cec1f701b52e560ff81ba938b1c244e24b83900a20725c0c71f06dd2de607e851895830e045604b73877e0edc4ea4b6f935a0eec5734b6b936e2dac4244b6d8b3a15ca4b3c7310e160efc08f8967136e21242c78b6b8dca41ea5b3c70b1962250c4e74b49a0ee06aa5a2c57f21452c2630b89b695fb05cc2004ae58b1a14f2460c70911812b6e38b864295af1c244f74ad3870a0de45124acf83f60ff2460cb17118232c2566c5310e012b1602a843494870e1c5ca4a2d972a32c45c94a0d884e343a4e8c8c9117d271e25786dc938b27bc59049c389e21b6200ac0870916170c00a80a10f0e2b2c41287d10302062c492850b938a1c2c157847f1386142a4e2c08701420abc179821f13a209244e2870b138527165c08b790cc628b2285c50b076e2db2285c70b0a151f460de85b70a6a1f42492c82515962c8449287070e122bea492c2af08fe2b4c4f7490ba37e05f2412cacb01423d341fd480f876241623e8c80f05721f444e8480f959e0b423e8c05105e51e1e050848b055e021c23f8acb0fa206040c58787159e0b444e8830d05e609241fd880f104a1c2c4e283b11962242c49249c58e162dc44ba8b66904b2b3456d83af117d203e57e8b95070a290a3e8c5c315891e1e043848b159602842e182af08fe06040c58acf05a2274418682f300a2092402a87870a120fec39e870d101e1f44412480f8e1a203c59047d18fa20ec41db8a2707122daa3e8c7091962271c82c87d1102628344e249c796d20e1c5bd480f970a271c1d89059101e28362c69070904b209457483af141a0e2c56a4ad395d20ebc56b482595a61c244124acf843e0bca565c5c3031a2b1676485b693df32c458b4015802a27324f0c44d0c99274616880d1006127362e189b18b6e1bc439e4967996231224b1c11f1ba5252e5d6837916b108461088bae92570e1c62b490786e60f9a460c9af07762ba243fc3811585005602c801484230e1c624409b870e258a02cc0590136170c23f82af030240c443d8489010e1d6449582110e790dde5ce83791691084637986ed06ee1c3410883b1077e26c2108c70b0422142e658870b19422df2108c70b19422e1204dc0590912122c157808708fe084428582bd0326170c04d450b8746142a108c5c300b21224157808708fe0844437850b077e21fa285c70b1296259a02cc181055e11fc28588c100b12346382870915fd01664838ad3117e1c2402c48c1810e122428587591181142e2e184890916021c0c982bd11a2026e43780310a16026c38149c193820efc1db89cc938f30bc1c38ba2938327044e2cc25070e2e824e0c70b196126fe32c8c20937b01747ae49b78e6242324d2c1ef1089266e1c38bf4901f3dcc40748258e6a1d143e98825192525d61db8cb092b70efc1db89d692a30efc1db89d0929732c44a84945884e43da485c3851481241e4cd8acb076a2672476c96306fa23b2464c8c9077e0edc4e548c993420eec56d48bf95f62bf445cc707196121a64d583bb15c5217e0f781a487470e8c45c83bb10bd218e4618cb111910e8e1df83b710d1063e4838cb1121500560c78489002a218c45f83a2925f0df45fa48bf8eb222fc28c49258e1632845b3492186fa26da46dc37d166122fe179821f05a20c3c36b487b844a0c2c16848638036006416880d503291d6606280c305a200ac0ca471386fa2d1233ec1ef176d12ce5728ac507022c8a1d1c18f0b861334245843480b31d1438988251ee6324c590403f83ae084a00ac18f0b86122424582af010e11fc169819307460e8415e873d0e1a0054437803101ba1c0c07e84a901f614341798c850462014412490cf10c600fc02c867d034212ca33eccd108ea318a02ccc8f18ba326464d8c8d1b6a075402d829d0eb100fe08f803f00b2185433e8823103221ae213862890c732d46548c5f1972329c0ea805b053a0c243acc4e30d9a20da381c4cd00aa0bca259c97513c619b44f040598e1a46c44f7403f8e1a27b433289f8802b1bb43868499002a0194033813f06ee1c0c25488d10966)) (q (ReplayFast.packedGroup 6 0x11fc2c48703023e1c24056851b104a03842d6837d16c2215e19a83d1074d1e1e38f91ca81c30efc1f583950e7a1bc462d8cad194a32d463f85b70e6a018426f807903020e843c581a519520df40e480e1060a40ea381c11f077e0abc3988709109626dc40286e50c2f164429e4589928e16242d5ca790782258a2c4c58907822b5a2c4ca7714e210a482688270ff6219a01fc709002a02b428d82af104a11fc2d5803f0b12185c5d9885715cd185e3848787076e315c65889b7129227c430886170d4617140c6870318791e1e42e8b1e8b1300fc00a85ab015a146c157882508fe1e1c2c48bb50e12215e43783bd15162a4442b898690df32c44db8949139e184430b86a30b8a06343818ba68b1326742e2818d09fe06ec10185888f0f00fc00a80ad0a360abc1c38709104a11fc4a3885d14f226ac1dc85c5031a06f442585b70f0e046c402851d0a79217638487d1077229dc538898110af10a482685c5031a06f441185b70236200428e853e8fa325244db8cb10d4618444d388210b8a0634381c64d0dee16da01fc0150b560abc23f8703007e2e345d98ae7175a2a5c389c6150852413411e90ab0c5100fe00a87030b56247c43b8879032e04fc157882508fe215c01f8c568b5721743898497005e0b2c18786d90a2616fc7e7403f8776065c38482af104a11fc658803f0b5616fc4e089b712922c2430886a315b630822d5c11f07760abc23f8fcf0e1232c461287d11f12230201fc47f055e0eec3848cb10e62047c0f7803f0e7216ac3e8886f1612230439a857f0f163f240d5808f155521be1dd8cb106f22cec4db83350e36184438047d18e622ab45e58735011e1e2c0d5403f83de17b423f82af07761c24658811f032e02b442e851b0fa200fc7e78d71155a023c5e547d188fe0eec3848cb1104a16dc85d86f70df6106c3e8886f092e13c43264857832e1c244a386e712c632c44a489b710421a8c3088ada8e070054157885708fe2094381870913362ed408f83bf0e4a065c384847f0e6232c44e08a91171616fc04788c112ce1e1a4cdca6f15c62b841e08cb090af00541c388568f0f15fc384847f0b6e42ec20d8787196e125a42bc3bb08fe209415787030e12146c4a3896319622c1c2df885692c71c244d84857996225244db88210d461844836864c8e071c940cb85ed1336215c1df811f0e06258c5d44877805600b443b49b194f22c4457884291347023c42587fb0949266e1dd8387138925d602680a492d3207440f87c1100a25a41a4409b86f22d3a00ac0150a16026c17782f1009a3bbc05249698dd214fa4b3c1811665258e2c787310e12212c46d88050a7a432428e90971735256e27c86d492a720142a04943883a188a497c379167921861c18a0e90b30ab481a82f28e2713944e142bb8a6a064c2db409b90b20aec497809b10c2250c5fe892b0e25250e38582af0a1611fc65883bf0cca278a15dc2bb10b33c0442c42bb925e0054285809b10c211fc15782bb1256315c1be8b6085771c2c658904d077e208c41388190ff60aec4ec892b06fa26ca497c09b10c20054285892f17e22f1c4f6811f12562d541be8c411f9e3c042df8ebf1846254c3df88052192250c5a28c1292a70c9c4f683bf069208c41bd82f314ae40d4155494388461502497c09b10c21c2c1578015104a142c23f894313ba0efc49589b712922c245a186110d462fbc56d892e9287218415780150a162f344a183bf13e5250e398870b08fe212c4a487fb0d461b6427c8423094124ae1e883fa90c32c5c580801510c22c82434c4e5092d2186157847f209a208c41388190ff62bd415dc4290575216636e86d709ca3eb2429c7bf0f82201439a86e10a7d20865888b09161d026e1578015104a142c23f88530e16218442982af002a142c23f809b10d20edc1df89cf139241342148823104e20643fd82bba36e1294118808905e5026e04d852d10a60abc00a882508fe0aec42c87028577026c296885305760abc00a88250a1611fc410857f0ae615d489286f90dda46541d389258b5a1cf2464cbcb0b1e2f02410c859104123063988b6a904320843858731136e212c37288050a7a047c5b348b7870e2e2a04dc8530e160abc00a88250a1611fc04d8861919228b443088b917fd21863858bf116122fbc4db89490c221a8c56d899a8137214c285895b10a61c2c15780150a1611fc04d8fcf0b7e21842bf8fc910de22e445b858d181122de2c08c3090df21bc5848c130b02308a437cc210b023042430c2af10c222e44fd88b9023e2f5c214854110061fe4433c4a109f21b72430cc43055e27cc3e8c7310e16047c5b5409b90a60abc23f809b0e0722e45da88b91255181e85285408137214c157850b010e11fc38185bf0fa221842bf86090c0e03f4272809b10dd218641087310e1621845cd89cf0a3e258a430c861023e250a430c7310e160e1c60a885b8a3e374a381c70310432ea41c38c408e071c2c157873116ce047c3818b9b1c122e82381c2af070e1c0a3e8c7d11041216638c859f0ae50b964cf89a7134610a4826851f0b0a0b9242bc70915b22b8456f899d15c610a4826858f1962208c41388010ff615040d184a490a7142c23f82af10a5215619a90e690a727444608b208b132b645708add15c610a4826851f0b120b92412c41509da125a410c5b70dfe) (ReplayFast.packedGroup 6 0x5434e869b007e02344cc427d92a62072046c27d08fe005439d87030852027c172808d077e047c34e8077072a22bc21487310e1201643a28cb110960c0c40d88050e8d09f638180150d3a1a6c01f809f0b66034c39d873713120efc08f87310e120aec23f8cb110960abc3c488a10302069413e84af14fe0df47808a9c84fb07ac13e82dd0c12169454e4703802a1a7434d809f0b661cec069873705761c0c2578a8106fa3c0455647038e061c7c42a872b155921561c38a908b6721542d94747a36e14fc11a8f910a42148c3a348558d3a194c5594827866a43541e8871b0a360dba2d9c69d155d027e00a869d0d3600fc04f847f162e209c4d787310b65209e34d8af48b670f042d644af8e3e021c42b90d50b6621e488a88550061027e00a869d14f900fe39d80ad1205005601f85c31f9e00fc00a88271602027c2e184af13c6272c1be892b1369027e00a809f1601209e23f801516022ffc5fb870b077e209a429c3350cf71c7c1b9450b8e12364200ac50b0cf600fc2e1801510a612bc7e789f890a7170c25785c310a6217443383bd0e1211fc413c82700b1219e7e7899690bb3f3c4d64853895e3f3c4f847f78e8a206c4a2450b90a6142c33d803f002a170c33284af139e1cf43fb892090a70e1c285c67b0cca142c4d34847a1ea1ff604c8b948cf700fc2448015108e19ec2e18ba30b861ff41c38bb50e7a1bc437985b703221c94476840107f6082c1e990f48ffb170c1c387fd176919ee3988015007e211c1df87090b8611fc429867b00b221243518819100221bc08f8fcf10b919ee33d85c30912021c7e7894b129a0fec20083d307aa3c9233dc47f0cf61cc41df87091092200440c80590d46047c433886f847a2512433c8df10bb109c2a0858d0daa1424553467b98921c6c33d4853807e211c42986650e62047c1df87090b86236c39e86f10b6e060439a878b1c160692429c665002a00fc42385c30ffa30ba423cb170b8619947e78b24904f1a8c36b47f7a1aa0f443fb48218a36472a3fed0d507a21cf43fbc51b0dda472a3e8c4a5225618a22c7c08f0b1d1c0e54083791521067e1c08ae0807f00fc115819f13ca067c5ff819f002a1c0a389c04d01551c0e23f8b010e161cc41df884b0ff62efc5528bf7011e0164250c4a30d4613e436d419f807e08ac0cf89fb002a00fc115819f094226641de873108fe276c2d689f2894311fc25089aa8cef1be439544a1933e269c21486150dae1b7435184f90cee41fc25045ad88521c24425884919621fec40c84a505b246da115c5c511fd067e00a819f0456047c1df847f156a2f5c0478c430b1f1c2411e842910a612941a487f90dc61d12115c70908fe251c5788a790782023c42587fb084612920cfc19f007e005411542e5823e0efc25287f70ffa20043c5853f20ca14740c085b68457047c1df847f05ca163c2d68703075608ac37c867b8e5631222c7c58f0e620efc08f867b0e071c2430846e98e3e190a308c7310e6a1f045ed8bcd11be1c0a2c7c3bf08fe2a7c557822b8e1208aa172c7090e620efc42588050e6a1f0408f847f06fa0b942d683ab066a163c30b8b5a8b1f1c2430842e58e121cc41df87350f82047c1be884b100a11fc17286170b1e435459d867b9142023c4b3458f877e047c38487310e6a1f0442588050c2e1fec3c5847f116e023c59984a30356060427c81eb0b6e42ec305851d0a7a16142c78c068c2f08f41a486e90c2d0b9638483bf06fa0b9486a8611950208ac53f42e5877e1c2416e838704562a4216ec387151509f654d81ef151508ae214822a833f005423f8709162e2bd4214819f04571cc442580590ff61a8c4ad84a0833f0f0453e40e187820eec53740ad90ee21e4056851b010e1a040c681bb01b2035c2488ee50b6e06f41d4822b0dee05841008906807f0054056803f01c2067c13e89df0b8a06340dd8fcf17fa0804521427d855e11fc285898b13ba0ef445c41a3876e0ef4546419f93422bec2e28fcf0cca2bfa070c03f002a03845ff870b0a360abc412847f033d038623f8015055e00fc070419f8e620efc45c8b090cf62fbc351864681c329cc1e088be807f005428d82af104a11fc070850b007e27ec285819f03461c2413e904d1172209c1de87fb131246b4433427d931e0ef44db8949161218443518adb13d5068e4ec89f10e26265a0cfc709133e26044d38429209a208c41388190ff646dc25282dd0fa100fe01f850b01c2005428d882513f60abc23f819f034616b42e28857124222e41de837d1305068e384873d0de21bb437785b7031a068c45c83bd0ca219244c841a3931e0ef45848949108e27aa0cfc2af033e171417289a70ca226a4323871d04fa19220cfc73d0de21bb437785b7031a269c32886491351038601f801510ee21e405682af104a065c09f80e1033e068c08f83bf0e12315c6218fcf0b5a215c5eb842910a6162655a858916c1068e157847f03451c0e54f8b3f0b1308f4193834883471cc408f83bf0e1232c442589b71292201437286a30a7e14f40d185bf084618444648adb2265068e7e7873d155a2f2c0478c7e833f11fc4a385ab0e12209423f858908fe0f0448f8a7714e23f3c82684290b7e16b4411882714ea20043fd84a50942067c0d18dd50bde15022c4c949136e32c4351861110422b6c58a40e1855e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7a40ec40f092d201e2d1872e8ff70edc1de8a988fbf1c7c3ef47d18e363c9a3e0c4eb0a311e2e1e889648b13026c1be8387165d0ea6324864506ef13d4226422b81aa07a41d4418f8f16063c1de8ab4831f1744618818f17fe063427f822b091216dc37f83a703560c3401087fd225e43d40dc83d507ba046c1bb90c9100e310c3e085888f171714056822a89470cd438d84a2894b023c644418f8b821c3c00a84a5031e1b56350873c831f1704387818e894b170429384a50da91c0e1e883fc8dc7314c3308c408dab150c2d18c5689631bdc79344a5802a31520c7c4b10e79008e39d86d4802b0054381802281a71a6c7e74023802a170429385b703021f64011870f08fe034c39e869d094a26ac5788a79031e251c1e087fa894b1c3c2e0873d0d3a1f6425283bf077a264a252c7d913f6170429385b703021c3c2e0873d0d3a149c23f8bd70e162ad4621808f047a1b8c08d8549084212943e887f90dbe1d12371c70b03521e143c587bd0e6a1b8c1a4475f877a2a3a011c01500461c0e06985a3012512be1de8996894720841d24439876e0ef454b42bb8e3e187438041b187ce0ea204dc09b1749038637d86f701c106ae1d583a7061a0b2a0d3c96115d104761df83bd131d03962e7812f0a910386136864c81a7005404fc70f0d363ff202cc47708e2119475540238e620054387847f0a4e17043ec85b703021cf434e869b00b2008c0c789ad15e629ec48f87fa8047016400a85270b82008c387873d0d3a1f64398847f0e16027c4cb89f1077a08f430a88491172034c157832721aa26e204fc059002a027c38785c10e7a1a7455c409f802a01642e0870f0e7a1a6c04f870b08fe069c5ed40d38f7a20641a4886f0c51027e1df870b0b821c3c39e869b0d3a1cc45568bcb011e2f2c23f80930b42309427e891c80b300543ec8059135e016400a85270b8216dc387873d0d361a740c0873108fe19943828a7710ce2bbc1e080e080b3005402c87d90cca27ca02cc023002a0efc38285270b8216dc387873d0d36034c34e818105761cc423f80e5013e12bc382847f0356016204fc70f0e7a1a6c34e83bf0e0a027c15790d5023a06ae25181a7877e1cc40d5411d8ca22f4a072cbcd0ff62aba070c7450e6a1fe43c5887681271704293843880b30df459f4023802a1f6442e85270b8216dc0d880e10e061c2c398847f034e008c04989d5132e08f442480590ca619a440c86a313ea25f41bc90f71372108413585430c8e16647704093977211fc2e087d90a4e16dc43c84990e061c2c0c08731072a024c553823d1092039440c88a10a850396385847f00b21a8c329866906f230ac5288b4f04d6191c770856510a5024e38587311092212c02c88b910321e24181905110be046c08e85450a9215fc21089a521ee039411e8f910ebe024a011c1a7002a1f6442e85270b8216dc0d880e10e061c2c398802313b2265c11e88491032109487b4023802a149c2e087d90b6e069c30a885d0362038423f8023171a215454b4023802a149c2e087d90b6e008c0d3861510ba06c4070847f103a2a9c5e18855847a023c21287d0903b149c2e085b703022152373c3791505069e0d88c4881c30604398847f031e29ec070881d10f226b458a8ae7031e1cc4585884910961b9c0f788190f1206940d3811b05b21524450c42121ed20764d68ae70302008c5798b0b011e212c3c490508f531c7438041b183621ea221cc543213e103c21c47fb9096023c3c487fb10ed1ea600a87d9135e217400a87d901c2149c2e085b7072a1ea457485c1103a2c3443cc50923d92076382873110961e2429385c10b6e060415d870f010e217c08d8549085a0e0433288c31586196419a881d161d1ea6070870503021cc4364847f0046212442588190f121fec450887920a2217c433811b00b222e42a487cf06061084267865121ee1ab43d48f9090f32b6443c8a6e804722bc24b802f004600742d088cc915f13948f648a194ea2bb443cc08f10ef12940d4886f8842046c2a4486795de023c53b485d8d3a005442bc5c113dd2156398870b076e212c3c4885f023615142bf89a509fa2f6a40ec71f234d1fde2e0852700aa01442a447ad8d361b723c3c69b0db11d1e6e8881c81c303844c083b913391c0e1db83bf077a261a30bc37d16b51846214850a8b67103c56245ad87a216ae13587868b1f0ef411e87f689470df454244a1962e199459242e58cca2ee2171c38b142d0b7607a80a283631994617409f91722c2461f408d8dda1bbc321403f8cca2c5a00ac08d17fe005434e869b007e02344f2809f077e1cc43858015011a11fc5fb81b103561a6c5df41b18d3a2a920d5c08f0e8a01643fc84a0813f005434e869b007e0234539894715d626841e0808f15f61c1c34d8aeb08fe1d143fc91d2811b005434d869d08fe00fc04689fb0d361a74621809f156a2f5c1df811f0b1d027e4a385aa811b11fc398809f011a0ef416e85ad002a1a7434d803f13e60b7404f808d002a1a7434d803f036201dc39d808f023e0ef43988709057611fc3a2884b16661eb43fc87890302128c0d585b71142070c077841b055e146c43c849716120b84171813f099e45bc6ba42dd802a1a7434d803f05ba1a6c4ed42dd813e023400a869b0d3a2f3408f83bd0e621c24308884b109220143de8616811b) (ReplayFast.packedGroup 6 0x16da1e9c3d307fd128e211858d1d610ffe41083fe87a7233443042e187a63fea010c2e1004215fc06985cb0946142434045e98cc22ada251c0210e52128c070458b8b22162c5ef44bf8b162e3a256c4ad0e79128e010857f0a36128a056c71d0c89008617086650042034c2e584bf0bd202b2095c18d0b7502b6010870f015a04ac0698527031a06ac017878a815b038425f851b097e3c5c06980210b963f3c350870f031a02b23c5c5cb0fb242d42dd4787818a030c1f341f9956208f458d40ad81a6172c4a988c903f202b211dc23d04762822340c2030c1d17a637f90688a371be478344bf81a6168401044b5881a1142161c653189900863328020837b14243d641b18ebe0d32056c1bd0375008601080ad05c2034c2e586f30e7a04ac0d840ad804202b407041bd8b961cf425f913083630cd437f80d30b96063484085bb0bc6021c0d880c5040644b2056c0d30df2375a010c021037a0b0a044cab7047a2c8a010c08905c206341d584b512a6034c2e5818d0356006c49083a707560c3428d802f004222bc05682030bc2259c307849702ca16ec37b8372896b034c2e580d70bc61a043d742e19ede034a044c5e9096a0222103c5090f0d03863308c588113315c55c8c1f180a147c044869b22c62c9411e842701c1022655c8bb90772316418c80d30b9606341d383ab055e0c3410385e303f21ebc0dd847f011241343d582e08bd3128c25ac18d074e0f4c1ea82068947034c2e58fcf096a128c1ed83dd040f22bc069818d0356081c01080db091217843d740d38bd21e2c0698335065e236a3c5c87f0f1617a406990c711b7185c58b487f90fe034c2f48f1d118730bc58b487f8bd2034c423cbaf07022d6a415c8db10fd20a638e8701104f186c8d248238c3a099432444ff857600c2161c4ff05851ff621585488ff700bc12845e98cca034a27fc18d0a5a13fc2e283a7035616ec2f485e707b600840178847092d0b0e0c687fb09fd06f6457818d1dee06ac1d5851b0585034e0698f0d037a034a3fdc5e912a506f629381bc8ebf090c12580308e2b285c1be8a24834f069c1be83871671163e1f383150622191a115c3811731034e0698c4901a608ac55c42c3831a0eac116802f074e0f542e284ff0a5a179c2dd82c31dfa125a115c22b12c6034c38387ff164a163c62b46e7964a2ee41bc8b648347068c5c6455782de155a29dc7211e4109f6214827d236d147629790e68457034c602409b81362c2a0fbca970dce29ea0d1c92f15e5063e125835082571a6c76340e18a762e0c87b40d38256309c0958c311e1217140c686150e621c1c095870d01a6209c4ad873d0ff606f4350851d0df61bfc77e88af074e0eac0d583d507a60abc28d802101b612243d784f709e633cc11581a316a2303c58687151045034e2e2818d025606f40c786fb0dfe034c45783a7075606ac77b851b061a1ff40fb81b1058612243d784f709e6038461a864f185908ae4a68c3483ef06340de86ff07560abc45785c5105604ac3af81f7045606ec2dc808908fe413441487b1068e2aa2415c12b1e222c323fdc18d037a1bfc1d383d50e1a171439e88c313221ebc3fd85ea8e2b0c9c38a882a82573d5c09549918ba2034a3fdc201018e44b233cc12f0b4615120d1c6150cf104ae386818d0b8a04ac0c7871911de13fc29685e90bce16ec0d18825092e0cd400e81b112420314053859f0376155e0b08578831f17140c681bd0dee1bfc0d583ab0036146c49080ad119217ac4a980c7014e0dcc0b081ba825717140c6870d031e1c6447784ff0a5a174c82385570916068c095833c8347444c0d5418f8b8a06344c886f70dfe0eac28d818f1192254c856837302d205940dc418f831a264437f81ab0a4e171478887fd074e0eac15780210a3a16e4244912f037206ec08d8089031e068c3fd858d17ed068e2e2818d0b72046c23f904d10462004572904d10521ec458081a3068e2a923fdc731162e1c2c5fb853d100a1fec425418f831e2c82056c5c5031a02b42dc41bd8b8a063484085bb11922302095c12b013a06f225ac5c5031a22bc4a981f7045612d24c8c18d208e420424488c90bd512d62dc84b50375228621488a09313407422a498388463ac4757849d1b852606189914a92cf42a477581ba92cb031c2f5480981ae144a2fcc8090bf1258e19790c692c314bc380495b865e3bdc7734953875642dc1d3494d8d4a30b23ffc73118ad17de2fb88110ffe44824a5c4ef092d25262118ef8928f0de45cf4921837206f407a80a6887310e457383b914f52186490838110c12486505838b157524762c98bec920f16345a749038b262e4247fc8ff1616163457f48ff8b26164457c48ed8b222d02410c82106f20dec51b48cd870e0e241be8a189193032411548c3802a230627785ea917f020404380bf019a446a450c51f0a15161e450858d0b26161a161c021045e0b0c06d48a1917e164445048bf97ba162c5f548b9889a191a45bc06500c605ea457c083004e06aa450c5831819161e2c38be28963173c09785a30962151243cc5cf025e3c3c88c81bc90ef192432182690d850ffe1ff8ae690df076c0dc48679422284a171c2e315d117be2f78ea50bea38ea2f7c5f10bde38da42ece391d4617cc753433d86760cf40184855810602040de482194460e1459b475f876e)) (q (ReplayFast.packedGroup 6 0x24ee29c811b0e1a1c3c388872916062f8c08f89e70e1a24ec60a893d0afe1ce437786ed0e1e161c10186530cc218243078cb1182e30740f1904f04d21ae4322453992fa14e4522497d948a16444f8870d0afe29143888a15023e25f408d858d14a2080c6cb49f18cd227c26cbc739037e0a040bf4d958d721b5a4f8c57f148a046c39c870d0e1e1c442c8858d08fa46cc58a8c25188a047c4f882032072183c1408509085e31ba522c70d0e1e2914334867117e92916386870f1482199452247a381e21e8a1cdc32905620e6a6c9c6990c321a32160c2c1058e09426c8c271044e0d326c7c55d1dc13636188914a85bf0ecc16f4d4f80363f4a4d9c9b300611ebe24787ae94e7078c5394d4d8b8616d269fc52501e71c840ab85788087010c0794d39809a42a2693c0530a85322627b8c888f5718643d54cf38b9e152265bc6b1207932d61ab8ca899631ce40dc4ca9860a097a483c6f7120d3296188827099370c3c1684c8f89ce114a145c29b052e0a2c7234c8d84d60a923a5c7090e95297e52f8e6f0c5a39da52fc6310c5e3ada336c0fb1d9600a406d83d707f1196e32d8a688ccf296c50a823d141108de11b82391629196e32d866714b2195452a46678ca2197c52f465b8cb6199c3368c3a94d3323452d866114d132363378669188930d601c8c3499130c543614c878f221ee2642c2851675316e014843298a744541644c4d838e37aa61ac29100d930c606180d70a292076272881c985f0654611c019184530b60f181948f470bf479989088433086416a87a28f4335e46b987a11aed308e0168432984307147c58f3c982701f417b82d51e692dae17b832090bb0d6c5b545ef8bde2172607c225061609c2606c4ed082a1152604c24f1e8e301e1968051069d2ffe0068011107d252e207894a97d7138c3574b2b8d3a0bba56cc48f208d2af656c8b2b070e2af256cc38106fa2b625efc3130d812f7654689a10a752f5e02a825497a71adc3224bc784d2036a5e1c9af0062048c1a74a8d8c3611243244a0f865a2a345074a8b8e222a2a5dfc13506a52ed630c8644976707ec1ec83f8974712542da4ba19d7e0a92564c05514651a063408ac906f60e1459c4ac995d20dfc5644b9d9dd6139c2b94b9583ae0652442c08501020bb44424b91843a09c25c7c35b20351d9607d806303d21d925c6c0850616036a116c2cd059208b43454b8b83a63f325c2c0fb0bfa267a5c1c68719092dce2e091a89127019c03182ab11252dbe07585fa96d70d647314b6786b20d5c6fa4b61823e15025a8c6fd0dea0dca5a2c69d0dad2d0605282f2933718fc4cd4b3f9e36094a42fc3bb10bd2a0e5b98b6e92130bf448448a5839a229244fc35b113d1eae34a8a82814302843d5412b8b8a04aa33cc5cf0cf100f6071803c87ff17141ff4b3d8b8242ca46cc71b1bad131e03f88d8898b131c39d84c4921b0bec3b4874912192cee3cd875500da001412e4b3380f63762597c5090d62125a58fc0471e292c6e123834c9623057c199834e961703f47bf4b098b4246d2580c2471dcd2bee06a80d70d852be634682090c992bd6040808709952bce04180870b75279644e89e51ac12bc60ad857913f615da4d9c9a113652bbe0a7837295db0a841b94aeb8d721b6a572c6f70df20462571c71f04d60ea256fc379164903ce07980a695af05cc0df4ac1983e160c6024a8f951e2e5a457c8af1d120fd471c45898b122b02569c6fd0dea0dc2566c263045d2b2e0a983e4957718f43804ab582e20aaa559c1e907c92aa6272851291b71c7c32445938b26236a553c5cf025e21524f7c9ef17712a9628986da953f14bc20f4a9b866a14ea4b0c72112c106b60d691c103b6254a547c583173d2a3610e853a95170cb487342df85620b7a25fc591097d2a16399873117092a0e358868c94ff1c745664a7d841202b253cc083010a0eaa519c087146529d60968f1e94e707a41d34a7189d217aa056c647015a3b821ffc18b07fd22e605688b894df3e642dc480981862022521c21f059d28ce2078030945b03641644a138206051a4b3c96717b5284618682d091db1bfc1a745938b2623b2468c70b11a1283e0ab853b21260c4413948c1918216ea505c3150d8d27ee279844e936b26d455c49f98aaa37624f7cb89078a2d92261c48b098527b61c583811449279622d8d6493bf405c80886da93bb252c2dd49a58dba269436b49db948a163452849d98e3e268438049d1881a453a4e6c40d135d272e5128a31078a28e24e4c93702e9271e194874c938b29341c28b9e93870e2451949c19d12396c16a8e7e936f044c38049b598ae0ac45c449b38e422b324d8c6910d6a0b22093c127006126be19883330061268619b89a093572a9c2c68aa29353079c0be49a589d6144a4d0c3390061267e2748512933b1b1c36d499b862609ca4c9c05f22f1264628986d885c70b8c64d8a6d070a2ee2464c8c9123b164448e4967884630124adc0a11b9d25360ab836c925f04b41a949078dfe0dba481c8ff119a0e1c1bc88db920e2d1a466c8cd172e16345d248cd8b22240a464cc050b1a30da457c3ed07de38c243fc5c5031216ea430c29f05360a2c69f482183ba17aa3ecc1ff173917de38485f685c70b8c59247ab8ba240ba3c5c5c50b691a0650b8ad314710ade10d82b6894713f425143ff8a6a) (ReplayFast.packedGroup 6 0x11b475c494f803624ee01784348f5314943d4408b811619944aa4919880209ac0b682aa90ab04b442a4789810e02147f141a590961e240d2408b811625ba47ec0cd0192021c0418a6e8117022c0148025002e009c780914e91cf25dc45648978df21bf432144a784d60aaa0ccc08f094d022e045819912de3c0406588df00d6009c13c82aa853f11a48c2419981160a7c44b408b811604140cc896e90e71be48e2419981960324042802701061cac39781730df21c5c0b5817123420eb413c81990ca6257a0ccc081010606dc4738873033223f2482c72f02e2229e85f872a87bf35cc3138d7c830717ac2df85ba820b237c4b7408b8116256c08288df12b10416045865311be253a045c95b12760f7c04586310e562562045c0cb004e09e406680c9010a020c69e8d3501161b1c47586fd234235041d683971209022e065802704f2021c6a284d9010234940418d35010a34f403080c9138a352c316895912ae1a3c34986990d2e1bf478388a712324684082808f0116060c6a04105810634d408281071a52059469543df8dea1be406580c9010a020c8d083ad07be25ac475c0cd0196021c0428dca87bf0f7c065802704f2033404286730d8e23ac4e2863112bd271669e86751a9523ae065802704f2021c6ab8d311a8a297c1af88ea938709ac32486fd06dd25de0428083213924ee49d895b9e0225ba49dc93b12b6194c4a7495b8e56033406580271cd21c6c36382791ad218bc6a1493b92b2032c01388df04f223ac6a180cb01920214041872b0df246841ab8d549253091c497475d805a14cc8238489985a16d21c4c4890bc216d21c2c24705dd0806773909900a20b0204ac201023610041c48095070e0d141be83850ca319945cd438588021cdc1c289e90dba336466f86d10ca10e163328b30812b0e241a2820102361ce4386870f0e6e1c441c28401173e2eb45cb89c3023e2e944ea81bf084e1d7402689291a1a429c21a802f012a256c21749298e1a100439b85030dba2eda3aec70d0e1e2e5c5d684270e7206fc66f8cdb009e322c2308cdc870b1d741c48385068a080449489c502ee25dc08d87390e1a1c3c4f48be3182a24ec52681bf084e01344fb864f08c628341fa8cd11e72334a506c70f19ea3ce467b49f78dda1bcc0b58aec93d31bb43798f2102ae05d41508c24938b33641fa8cce8ebb0e241bc82010e1a1cdc5a589c3169e24a428186dd16c50e263ae838893871ce47d5497799f60fd466b475d8eba0804200811b0e6e1c443328ae1070224a4561815702f21b742ce8b130a062c1a494ccd507ea33e2433c35b18411d763888b048c9f318c1fa8c6a854f1d7415343898e221c34592420184021bb4379870d0e6e1c4436e8867183a2c0c60a8389138a2e7c1bc8b4b0c9e32ec60b4867840205dc39b86dd10ce0d14376870d0de224a44bb817302ce346c67d857919c21b440238c45191628324bbc3450e6e1b744bb847b19be11d423d84691a1a2fe468a497792521c3463a8c6b18ca1b44622842708c231bc5fc8c7090cf1c343888976840319ac10087370e221b7432fc66516250806335838704021cdc36e86518cca2eaa100c9e907f6076c37686f30e6e082c1008be51e42055c0338d9502e61b7432c865f162a270c328811f13ed197e39b86dd0cb20d543888027010a005c040865f05e209ac12a8867068a2bda5f2c20b13d20fec53c8be499831ecc3f186ac97cb2c544e1837d19812c560ed86ef0dda460467380db08962c545f24ce78dde1bb418883150c89330632c866516a52f9637686f11f0929e63798a79115927a6100870f0e222c145f2811f13d132ee1358f7d06e52c5676f864295ef319466f8cbb053e03ac7fa81031e7e05224e1c7110cca1964587497796461c34388866116290e263868af71386047c4e28389040225da4e2c2011275270e4e28387138532f665e8ce706b6330265ec35906ae32f26cac6ed0de215dc2bc84f30e721bcc84483d715e6036a658cf9706412bde386870f0e2228fc5f1838915ed3096388804704a6087c127873705020bc25fcc05519152e7610781670af2161a528c2690545279e3a7806c935712ec217493b8e1a1c4449d41fd8e7207f42f2860892fb13dc36c493b96061c343878be3023e279a43ac87512fa1bb43788b9d01b523fe388870d0e1e23fc4d5823d17ea16346124539841610020bbc53912761ca40bb49f18e7223ba0bbc9f108ca11dc23e8471196215fc5288bf902ed32c63878d0d18ea3454498c0491e7105de498857f023605dc6ca8401196205e26cac7110e1a1c3c2bf897d0dda1bcc39b86f102ce15dc36b8edf06e20fec4814cb18e1a1c3c38881571205322e3878f3882ef25f439b817718de31c42738ed51b2a036a5fcc70f00e631bc63a850d085d294639b86dd0dda1c3c3788509085e31bc52881670c0215da528c73914a127c64f889290afe1c342c68c4912521ce438687110cc22c8c619811f13fa080c528c5df0c1124a6386870f125127c63878591191524a65fa88c78cc2300243ac6ed0de207740ec85768cbf046c39c88550e1e1c444948875023e231a328c70f0ca2195432f8bee8ca31c3c5f9865117f105de37686f102aa15dc0ee81769263046c39c870d0e1e1c4442a8e49126124f6379893c92fb1bb4378806500d215e249eca7907bd))) (q (q (ReplayFast.packedGroup 6 0xc1c23b84650f36360c6bf8ee91daa468c273840d0e3a22e42a686fb0dfa052408091a69c1f35f42388d349c1711dc6c14e0982e6361423b8d8308e20f8c6be48e184360be4143808b01f2018c0b38d6d06b6238412d80db0f360c543e48d7b1bf70fb44274df5803a01d26f3cde71bd735fc0b98ba49bcf018c07c81db01160c4406d84e71b0611dc69a4de59fca052a526d0af1b010f360e882fb07da05cc69180e905320f347b248e185ee07040ee81db03ae07646c38d7b1ade35b41f6839706b243ac1e387d71eb6220a18ec4f501f2018c042912f061e35ec06d8fb3060a07040ee81d71ada361c1af90eb11061ddc3ed87491e7646e46b9821f1af20a0c1f6825f078e18ac1ca86c505921b24169831c9107220c69a431f811618c43178d7f063e36222edc397030d03c66c486cf09ae03c431582f501b215342ed8d6d00ba07441308d75061635dc526911084c3074402e835f00163da47bb8f7b001e0982005c009001623822edc4490bb5378e03e821b22de456c6b9827b050a3fc469148259b12036406284d709c2138c26e8d831afe361c6c0855d1b0a20943d585df0a3120962ae88252216177c7e488c89bbf11e46914ddd8a32360a6edc1c5038e35b41b38d7a9bb3117c6c249b786ce057c08889b69baf118c6914dd59ae2374669e90f29b9f1dbc6e7835506ce052c6b64dcf97c2372e2348d7e9b93135c6c14dc783d21a1c0c145f580d217d46bc4761923635d22fac5f50eb316c46c045f59b8e0e842d784f303d243bc06e830d00ba31fc03f84d10ed61fcc2fa8d8510a215746be849b089a1014241802f0ce60b422fac0dd00ba134403f80bd0f220e8404285f50ec207d40cb83eb22021d6486c8019005a18644ec4dc780ba42bc4fd90dd1b0200b46c29101032e1d826e2c54d1b8618bc1834dc38f363ba41ad814a860f0c1c1ad825e973709ec07d8ff1173537061aa83671ea235b26ddc46308ce360c2fe8d848f33071c17d8814860301f41808f6880cb01943cc8d8508fa348a3ccc0651a46133c0ab87991b06134c6bf8db79fd636d62378d7c8f33019469180af0176133c0ab815313a635fc26f87991b0d274e1aa8c7f1fd6323c2268d7d0c561c7c80e803b06ca35d414489d280cb05ac0324db382d2119c6c24db185f235e26d6c4eb0f3317f42f5406582ae31fc0b387991b0601946bd836306d636b46bf84e11b5f2c7c18a8d889b5b4074765479982ae134c2688d7f1dc23602032c06501f605fa032c17f1ae2055c0a9806506aa133c6c283ef0cda35fc26c84df09c236046c38d89010e036c189830f1aea35dc6bc82830f3216c46b7466d8cda3b2c8d18c8f22a212fc7e48a8e9b5710448744da380ce31fc61a806d1ae600cc10e803b006210446be4d9f838a36760b58d6c9b2f0d9c6ba4d9587ea07d26b4c16b1b09281610e8d730452438a2b3cd771ae635e417682d5140908a663f801b005e08a41138d69044a08c406380f901f635e41768566940b0a4c5034567844a35dc16a8d851b0635c42fa802f18fe11342b3860d052628126b4cb4f089a031c03a4d57843a0a841394b1f89be2c7c6c34d4b9a7a360a6a2c00f04b534f6231845f1a4634d60b98d849a63458403a4d2b88b635f2694cf511add20fe02f876b107e1fcc00884869a4b01f48b94ce7838207240e28d871ada13a42fe85610bd5336e03e807f1aee360427290ee99b3097c41e87950002279a66ac287060e18cc27086a304b210ec323895d08ca36140b9816b1ae235b407681c506b620f240ec4a91039333e07681c9059932ee03180fb185b022c76f4b1f89b2134c6c08d83010e1d92354c4a91af90e7634d86d6859b1b34317828705f206ac03e807b001635dc6b788a304ba0e8418682d30f3e0b343ee86730d5106ae17c805f107e1da441b8215043620341698d770d52435c77d8673073a06aa181c41509da01a4366862f0d460a1c04582f918fe43bc6bb821b1ece228c3cd879f05aa3ba43ee8d730d5219cc41284a91afa11d46918ecb06063bb42a6852d1ada2c7c1ad81010291305e2b68ee097f311ec6914be5913e35b25f1cfa91ad92ed619083f51ae124de0c089371a4605ac5d2c4651b0924de035846708ba118c6c28d7d1b0605a449b8019005a044c21984a9208d2e7e26984e11b06362476f91370a1a40b25cdc27f1ae5176e18484d7089a113c2a6856d0aca18ac6c38d8503aa1ab4458880b10590c0e6c48ecb1d9a15342b685650c56361c6c284e3060635ec18481d50d5a20b440585db0be2059c6b843039b12079407d84e700ca43bc6bb83031d9615b46c384e30aca3614766862b0116036c1888d75117235e410d8619050e09743cf87dd0d5219d46c08825095211c46be4097812e06fa5cbcb971ac2118c7584b9788ae11746b5421184222c5a432c3b3065621921c2c69d07092dfe5d88b7f078a2d725b3cb5b175e0f145be4b4f8ac6156c38045678ace15ac7944b05960a09da58ac0e703e12c1636082ac95ef2e5c4ea811f15cd2bb62b8870082bb0574537c7210aed297e388821d04a510c600e844e809f013c3878430949b20343564a0d8e1e26aa09fc053027d27de386870f0a0e161a4f4c04900e927160278c8a92d71ac45da495f96ce37ea1d5c3ab03c20e924adc6fd0d0a46824acc8fd01b5255e08a819492ab) (ReplayFast.packedGroup 6 0x1e843f1c4751af91f2e88a82d08f433b8425488090b2a10ba31ec1071aea0a3406b80c3015e18f46c4878d1b0e137c26d8d7f1b02105423a90af1afa12a44048b2f0a291e360838d750382079c0f48d6d0c9635ea31ec0af0176041c6ba81c109c6361c0f381e917c635ea1bac73b0db9041e0838d7886cb035c0618518820f041c165c0ed01d2089e6b882971a45041e08383f507da35c40ed8d7a820f18f43b7810703820b2c3db87b90ea61e441b28d23052e0a846b88d7303ea0dd41138d7e86eb1e346bd86ad06ea361a356c1e703c635b4875883a86eb0a5c6b885f11b0a06a46ce42278bda041c31e87e3044e1f2c315863f0f4236241ba8d6d03ce361c27182fd0d591f2e06b80d504f21f26017844e8597089c083899b05961f246bf82ad043a19fc3748d888f930f24165c63d0ede089c083899b01aa0a5c1508d711ae61ba46c487c91aee08945f08d7f00c21e346bd8fbf05a60b2c3438d8100fe13643cc478d838207940f081e91ada43ac8c38d868c7b089c083899b03821d3c3c687b306ca348c14b82a11ae235e46b983f501da07d42f6863d1d7e35dc3e4c2f705aa22a231ec99b020e35e414b8d7107ea03b43748d8901aa18ac132863f0c7a35fc3d0883906462dac6bd82d31aee07940f482cb22be35b46c386731b0215543f247a181ae030c36486d11bb91ba617e87ca86cb35e4113810701ae03540748475186a35f423e84691ae636146bf86c10c7e3fac6c4856506ea35b2113c10704d6089c69184751afa11ec23483651b0510fe03680eb08ea11a46c18d7d06cb3b546bf430983b2075c6948d6c844f041c135835503820a5c15081531ae235cc6b683751b1205e411387771ea2052c6b7854d03c243f46bd81a91afd089e08383751b1235e41fa80ed1ae609ac131835513361f6c3a482271af610fc82091bb1aee0e5410442279af2035c1ee8fbd14161b2433983230f420b4c77d415988a635fa083c10702b2348c0a989e682b3056408381d91ae2039c0f28d7b1336035403687570e92089c1388c0f043a35dc6b991bb1af1089e0a9810682b3041c06a80cf019231fc01c803b1ae635f410e827304e21c7c1b281591b55041e08389e706aa0a5c6b882271b1235b44cd81c11af203b417e86cd0dd20fd40a583210e921dda113c8e10186006c03a81079ada348c08387c91ad9041e6b881db1af607746c381d71ade089c4708d8909c60c2408342279ae2076c6bd81d71ade266c06b80d5019e032463e8c81044e08946bb83ad072e1f640fd8973144e0eec5a446e983d605040bc89e70282153406a8c131afe15546c381e91af62b4c0d48d73043a355c47086e89827035c061919300e9279e06180d51a61266e14d8d7892130bf46bc48e1933623846bf48e98f9235c2470c3c9018627a469547e990161fa2441c4e109c613746bf884f9b0e363c6c0437584f60dd40ed884f1ae10dd613d81c11af60c2444182971ae235e41f886cd01da0d6419083750f6522e63a7876f1075220e6918d7b06121f246b881d703ba35bc6c384e3020f041c0748d78909f07840f48d6f1b0e01ec407c4e31af20bf436680ed07ea450c3a483208fbb0d646bd47d580f61d0a3e5c6cd06411f260f58783828205d2083c10700f607041ac8742863f205400289e6860701a404580db21de0bd41888d771aea35e410d831f04ba03a43cf87dd08f63fa46c1867506063602393c0751a451c6e31f840b89ea1152204c1e502bd0f262348d2286e30bdc6bc434382d235c21a0c4631afd09fe3678d7883e307c40d48d7b052e35c40e2827f1aea0d043cd8ee902963cf42a685550e3643aa1a0cdb1237109fe14b8d71038a31f464083111af20fd404587651b0e15540a587770ef21f2c3b18391071a1c9c1a083430cb2110c2058408835309fc6c181a903e30a3c6bc41a980c20a5c6b881c509a603bc1ac83ef06e21f543bb8f5b0fb61f2c3c78301071a07c41a181a900f61f220d4c1a90f063dcc40783c88fab0a5c6b881c500c23cf400487c9817a0bec6bc4371852e35c407781c518fa320477487910f923d440f8838d077e235213fc359052e35c40e283711aea085c13f830504b605143cd8d6f1dd2052c2a685550e37361c0f185fd14e10dc614b8d710786116c6be83e304f635e41fc8371087f03b417d835907de08c40e282d305da3efc15787b70f661ee47ad87c70faa1e447a8838d078e07c41a188e886e309ec1ac83ef06e22cc4330866510720e443e487b886e303b413d835907de0f0c0e2814104d610fc6bb8209072a0cd482083711e921c6c3dc9169107110fe03082d5182610fc549431d86b235b214bcdeb063a09ec07c82970f873fc46b9431d82ce05246f38d7b1ada0c746c3817309e636146bc87c306b237ea3e1c14900c603e40ee808b01b60c4c6c48d791bce35ec3e387b70f861dbc0ee81d106b20fb4484814b1b0615341e6c6010bd50c760a48de71af635b40e8831d1b120c241e68d790f860d641f683748acf37d4766431d863a1ddc3e583cd8292379c6bd8d7906b20fb41e6884f1b090f7e1ef8566863b05246f38d7b011603e4031831309ea036c0eb90eb06b2220a0a4cd351c160524183c4651afd05260a484eb1aea0c746bb88e11af10526704827b1aea022c0318c7f1b1218bc7078173009236140b38d6d06b6)) (q (ReplayFast.packedGroup 6 0xa1419086c9047235fc26c8d810d8a18ac7b38d770d0e0dd211ccc7f04710d0e63f84df1afe08e631a9010830b007c01280b301ba03ac06d84eb1b0500460878d6f039a0f0c1468d75022202ec080801f004a00ac0598d890022037407580db1b06139c27484e51afe361c6c086330472153c6c28185105a1fc45f587f503db19cc1ba8d76830b03ac6c184e91b0e02bc3bf880b030a17640f68342847344343f485dc802336240878d6f039a0a346ba805f00f602ec11c83a70ed202f47b48f3b10161f9c1b8854d087e35fc319844300221d9a21fc54d021e35bc0e6802d0ada15946c38d851162405c6c14371821e35bc03d80bb039a0a346ba805f074e1da4406802d087e361c1b8863308a235fa1b8c0bb17d619cc1b8443f851a35d40878d6f00f607341d3802d201a35fc3198107233d0e9e088810f09c6138426e8d871afe360477a8c0c847336241468d7500be043c016862b04721c741b883a709ae13846c18ecb1afd0e9e339862b1b1235bc0e6807b01761da440686ae86e3043c6b783c3051a35d4088802b06ea35dc1ab8370847318ac6c4810f1ade07341e1828d1aea044c08880bb003200ac63f87010c320dd46bb83ad04360e5c1d382b305a60f7c692827b04a235cc11c8b7c87bf0444087802d09c6135c2708d871b0635fc77a8eca874f04043d2877f030d0dd61d382d086e344f43cd8f4911490a360a78113022200ac63f8279051a35fc1b3c6390c821c02146c113022200ac13c8271021e35bc05d8c7f06ea0f246c484e100c209ec03d82971ae235e40e183f501da1da43a486e88177009417a801f01660dc44848d8900560a3405d82790d76036c1ef8d7f08c207c66c180fb079102ee4848d89051a31fc19c80bb0a6a0dd205dc33906aa24246c483df1afe0dc4339828d01760bd40168019003e00940158c7f04e635e417b82fb1aee35ec342868706ce0da43808d811ada14ac08b84071ade11a469182a11ae6370423287711b0a1fbc0f884350906126c6c143ef803e009407d877287bf0a3401689091b1218fc808437186e224246c4437186e213ac27a8d83072311846bf437185ea00ac1c882d106e235da1c8c02505ea007c146802d003231fc19e85350d8e0dd631b8aba861314d46e3430789e21a0c884430580ba017c6cb8d6c844f35c46b6816903bb11e46c241d781da35e20e0c07d05aa20da0a4c1c109d203ec0a48d850bfa14641ce8b848383018c27480fb0166022c06d81491b0a17f414b8d711b3e03bc6bf8313061e35d46bb85eb020e18c47b3854d0ac2370c6b64149860e03be077840d1afa05242368d8282970dd4307414981de105420b840d005a13cc14b8d7100c602cc63f81491b0a052c6b68fe10ada057c33690e707de0d8c6bd414b81de103420a8391029317f45c28ed10d36170c26540ef89e6018c05989fb089a15746c280ef1aea022c23b8d8301f62f1c03180b301f60f8c7f88b8d07bd03be0a480ef1b060a5c6b881071b6227ec31584f3089a15342b68d6d038a05146bd80eb1a4a2ccc6bb85f51add052614b8d7109e611342b68d6d038a15344fd862b0176041c1ad8de4828b0d7c8d78ca8820f0a1c6bc40ef852e35c4279844d0ada35b40e2854d13f618ac03180b301f603bc6c48cbb1af6022c1af80db02960c3c3bb8d771e7644f2077c2971ae235b40e28b9b1b8902ce0e081071aea05146c180eb03ba348c14b8d710166361c0f381e903c635b46bd8d6f21d60c141af807b0e8613ec0eb40b3828a360c0ee8d23052e35c42f984d501d6041c6ba805f038202cc6b681e503be35ec6b7830500f602f43c880ee816705146c184d503ba348c14b8d7101d605246bf81071aea035c11381e11af60c141af80b30c56114c857854d1b0201fc4de4227820e35d46d88d6f00f643ac0a28d8309aa03ac0838d7503820d6c3a141dd828a11ec6c141d787de3082077c3ef03e902ce0838d75028a360c07580b303820c140a48d7f06be098441e854d04f6304a059c1451b0603ac0a48d7f020e35d406b807f00f602cc6c08d6f082a077c0f08d6d1af609842a6844c81d703ac0778226829305146c18dd7029235b40b581451bb2360a0a4c1451b06134c0838d75038205246b880ef03ae15546c381e903c635ec6b790eb060a0d7c3ea41d7828a360c0a48d7101de134c0eb8d7b03c235bc1848b3283af05146c181491ae2134c07781071aea0c143188260829305146c184d3020e35d40a481d703ba076c6918d6f1b0e35ec0758555106905160a28d7887230a5c0a08178828b051469182971ae203b40838d75050e070406b80c30c7a14642f6843f0d5a1d4c6bd83f103ea1e3c3e38357196a19541c847538bda0a5c6b880ed020e35d40f281e11ada43ac1fa88668d5b0a5c6b880ed03821e6c3c88d948c7b1b2421fc1071aea05146918287052e35c407681071aea0be40e083f506421edc3dc8f5b1ef61e440fa843f1b0e17c46c2816b1ada0d6c6a28f3c887f07a43568d7a8613041c146cdb11ae905160838d75051a18f40738d7103b2075c0ed8d6d1ade35ec1af8309028a1ddc77480051e761d5421f862b195118f66e587a11b0201fc0838d75051a1e346c3863d03821d4c23a806d1afa001476a862b22b635e23a9c07f020e35d43a787530ede23ec6bd81e503c235b47ee8d6e8f43) (q (ReplayFast.packedGroup 6 0x17405d802d0efa1dfc7ad80bd099e039c6ba810f089e0c4c267802d104a1132087c4cf002235b4080802d003e009401580b301b6043c31f8d8909ae360c87983ef1ae211344198d22821f09e422a83550a9a4512073c7810fb61e9c3be8f7b04360d7c159825b062e3f2a008c011022636246bc83131aea0a0c18a8d7b061e35dc8018011022636240878d6f062a35ec1878d77072e039c08087970ef6061a089cd79002203640898111005a00ac63f81511aea060c6bf81cf06ce11540ad8274839f060c6bf81511aea004406c802d04d2113a0c1c10f1ade00440a88d75062235ec1858d77072e039c165807b0176060c691805b09c20f2a0c1c10f1ade00440a88d75062235ec1858d77072e04441d680c5003240146bd82971ae20fc416582191ae60a841fc8a2682a30044062801902a209ec142872682a30b2c073801101b2043c6b7807b017600b40c18d8709c605446918cd51afe3fcc1658d251aee0c348cf8d7a82a3039c02f810f1ade01ec05d87691e7605446bf831f22a5054600880d902a106ae23e8d8482a300b40a8844c830700b40c184d709c2360c1848d7e83070b2c07381831af6039c0878d6f00f6004406c802d1fb635fc319919e83070b2c16640e780220364062810f1ade007c01280b9039e070c0e68d871ae235ec76f8297062236246918d791aea0a140738db31afd039e05983028023043c6b7802d01ce060c6bf8011039e3f6c6c34011804a007c05980e701b60adc6b890f303ae36246bc86cf09ae08e406e80111af60a346ba810f1ade01ec18381aa856f075c6c483df056d0c262b68eca860f060c6bf80e7005a3fca15bc10f1ade070c07381831afe00b47f9828d1aea017c0878d6f00f602ec012801f0166039c06d80dd017a1dfc11c80111af6040441e81ed86aa0fa41ca81868307060c6c081d71b1208e4012801f0166039c06d80dd051a35d402f810f1ade01ec08980bb005a18cc2708dd11ae2070c3b483a7101a0dc433986ae8307075c6c484dd004a007c05980e701b603740088d7b051a35d402f810f1ade01ec08880bb020207b46bf818302b63bd41f48d87072a073c7a58898830707b46bf81d71b12137423f8239004a007c05980e701b603740088d7b051a35d40878d6f022602ec080802d08aa18ac1ba81831b0d07b60eb8d89051a35d4319840483af08e4012801f0166039c06d80111af60a346ba810f022604440168c7f03ae102c6c0843f03da0c1c380868512b635dc1aa815b1f5e1e5c3f782b683db039c21f86c50d9202cc0878111002235ec0eb8239004a007c06d80dd1ade02ec080836b03da0fa41f3839507d635e419087b50ef622646c3856f061110fe63f80b3021e044408980111af6075c2058d810c5618d42028d7e88171a0c34381ed0e01075e012801f0166039c06d80111af6044c088802d18fe282c361862b0c6a35fc2028d81092e14340eb44058472009400f80b301ce036c06e80111af60a346ba810f1ade02ec08084d906ea361c1d381c31ba90e9e03d883d06aa24da1bac05f00f6073c41e80bd06aa1dfc1f4839511310ade3398619090e102c2038d7e84730a340838d7483db0dac8d040e7851a35d408380e683af11846c140e7851a35d407382391aee133c02f810f1ade01ec05d81d71afe13cc27684f51b0e36046c481cf0cea1dac3f981ec83af0adc07382391aee133c06380111af60a346ba810f1ade02ec01284e71f8e13a46bf8d891b0e18cc0e78d2481cf03ac6c184e71afe075c69180e71b6635c20ebc29703ae35c211cc10f1ade08e40e781c31b0e35c427984e91a9635fa11cc23909da13946bf82b79b06118c22f8d691a4508e60878d6f00f602ec267828d1aea017c05e877f020200ac11c82d1072a22646c384f31afe053c49b42399b02133c03d80bb00be1dac3f9867303db133c0168019090e12142028499086635f2008c28d1aea017c0878d6f00f6044405d810100560f0c0e68011030a08e43bf82b7099e13d427b84f10ed635fc6c38d810fe62264203839703da121a15bc2390efe00440c2810f1ade07341e1828d1aea01ec0898111017600ac0598c7f056e18ac31a8d7f020e10fc6bb8375074e19cc3438d871b02137c41f443f839a04042ed43a786ea1a1434387010e3a060a15bc025003e02cc06d82390efe00440c2810f1ade07341e1828d1aea044c0888101005a00ac18383a71b020adc1ba85db1aed0e9e0168011074e0d0c6bf8185021e35bc03d80bb039a0a346ba805f0222044c012801f0166036c183876b0fe6101c3638673090d0e9e0088185021e35bc03d80bb039a0a346ba805f005a04440898025003e02cc06d83070ed61fcc11c877f078604040158c7f1b0e0e9c6c08899072e35dc1ba86850ce61c0424384071afe15c420543a79ade0adc1b8c4970b8616da15bc05f0ce61a1c15b8d76860f31fc1b88d8709be136c6bf8d8108160c1c5764371816631fc1a18d7f09a6360c1b884d91b010dc6362850d0a1e44dc380856f0bd50d0e2b6840a847300440c2810f1ade07341468d7500be01ec0898111017600b463f80bd0686361c11c84d309a235fc6c0856d0c6a303211cc02d0222044c008810f1ade073403d80bb051a35d402f8185017a009400f80b3099e036c3dc879b078600ac6c190f301f635c46bc8d2307e2) (ReplayFast.packedGroup 6 0x7c0128113038a35c408a814d9dd6352a08ac0d910d9044e0088d6d00ba35d41ad800d1b0e02f46b78113002206146b6405d801a361c08a830b1aee0c4c6c4807d017635e416580111ada01741888d7b03a21dac3f980bd1ade02bc6bf85b10fea360208ac2190229045e27b886c822b00346c380eb017a35bc0578d7f002235b402e80bb020200b400f8025005602cc6c18eeb09d235c406d81c501f6348c2d88d8100fe101c3a886eb0fde00ec01c84811afa35cc24c81f2822701fc3ac40eb803e009405980dd01d6036c2748d82801b075c05e8d6f022600341aa8f831aee01f40088d6d03a602bc6bf8555017604047ac400d829a35d40898311002235b40e980af1afe155405e8d6f022e045405d8101005631fc5c587790ec6075c7bb807d00fe00346bb8d8108860e84315887b04f21a241b487008227075c6bd80af1afe04040088d6d02262e2c3bc87631eb605346ba81d30aaa02f46b7811500ba02ec0158f77060200346bb8443061618ac13c9093128105360a68d78830702f46b7802b00fa01fc6bb81831b0105360088d6d03a602bc6bf855501760404165814d1a460a5c6b881c11b123d64015807d00fe35dc6c081930d0e326a0e0c2cb002235b40e980af1afe155405d8633050e043a0c9c0bd1ade02bc6bf80111ada04041ca83a11af60d7c5c58fb920810536165814c83071a1c0c982d0829b00446b680bb03a6246a087c7eb17fe110a05ec0af1afe00446b680bb00f635e416580bd1b0e039e26f89f8817b05346bd8025003e043c05e801103022b940578d7f01ce13646c08b9f0c91039e0a68d7b1af2039c05982cb002235b40e5807b00ba02ec08087510ef607b46bc82cb038105366bc80bd1aea00446b6835f0299043e0088d6d017a35d41ad8d7901ce02f46ba80af1afe00446b6801f004a02cc0a68d7b021e133c2698b1f01b643cc69188311ae1043e6bc814d1af60b2c0878d89002235b40e5807b015e35fc05d8101003e00940598f770a9a15542a98d871b0a3b7c7f6914d1b5a1a5436e414d81ce0b2c05e8d75038202bc6bf80111ada007c01280b3099e134c06d8d8301f643cc691917f1ae1039e0878d89017a35d40088d6d039602ec0808315061e35ec6bb839701ce061a087c0bd1aea00446b681cb015e35fc05d863309c205346bc82cb19aa073c691835f021e35ea0a6c0af1afe02f46ba8633002235b40c1835b0299060e0088d6d017a35d41ad81ce829b02bc6bf80111ada040400f80250166037407580db1b0613a42728d870f76360205ec1d7030205340f880111ada060c18880bd1af5060e0088181029a00ac0c141f1815e35fc008802b09c23624189818384f20ce408cc535023105360c08011015e053410c8d8303060c440578d7f003e009405984eb03e2036a10cc0af0721075e1658d78839f02bc6bf84e1038300446b6807b0396061608080bb0e85060e6bd8181015e35fc0088d6d003e0094059814d0626060c26784d301b6360c87980fb11d1060e00880af0302053418981851ada02f60e5807b00ba02ec08080bd1dd2044c79e414d95ca225c32186fb023102be0a680af022635ea057cc7f030608646ba80af04d205341aa802d0032007c01280b307d20cf429a8366815f05340088d6d015e0542087c30d1af235dc16582851a4902be0e08d23015e060c0a68355002235b402e802b0c7e303c1388d891af235dc18886cd05960a746bd81d1021e44441e2874916d507060a680111ada1f740088d6d052e35c40e280af030605341aa805d017602cc0e7827b03ae0fbc6c180eb043235d431f82a11b1235cc6bc827f07ea07043d18d7700f63e0c6b74219802235b41ad814c83af18ac0628269061a35e46ba8d770596378a0e7c14d06aa00446b68019005601d4062827102a102be0a680111ada1f740578d23099e060c016801f004a02cc0e780db21de0c544128d891d9637220e7c0fb01de360c26a8d86815f02bc0a3c29d1af102be05780b9099e060c31580111ada02ec080802d089a15340a38ee9167635d431f8d89110606aa0c1c02d089e05341aa80111ada00ac06c827902a30d6c6ba414d829a13cc6c380111ada133c0e984e71b0603ac08080bb09da360403f8742829b00446b680bb005a0064059844d089e153431581511b060534691829707de03ec6b88075038a09ec1348de51ae905366bc802d089a14c42a6844f002235b408081ab0aba361c0e9814d1dd20b2c31580111ada02ec63f8c851aea0d9c31f81151b1235bc2718b3282a300b422681511b0e15746c280ef1bbd056e6c3855d03b90546075802d089e18ac22685310a9a00446b680bb020231fc0e984d51eee01ec0058d6f1aea04541b3410f821e35e2089c0110639043e0088d6d03a201f402e80bb020200b40878d6f02a236040ad8d7506be060c08987d71ed20f1c82084d109b60fac6b88d831b0e062c1744183899e13cc27a91111b0e060c6c4415b821e35bc08b8115002235b40e8805d005631fc1b3815b01b2133c27984f504f244446c38d8906aa060e3ed914682b731fc0878d6f022a045c1b38fba82a3043c6b78117022a00b463f84ed02a235d41b3844e82a313b40088d6d03a202ec080802d06be044c3eb83ce82273d6c7bd814d1f4e44f2087c0111ada07440808187002235b40e882af00fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c3b181490596119c6c2806d000e339c2218d710a9a05a46b681d31b0e13a44364149822a35d43188d7905f2002c691828505960034059805d021e15340af835519b1043e08784d909be36040a48d86821f35e408a8d7505f2002c6918285059618c408741498022360c274800b1a4611746dd86a90a2501766bc81151aea002c02e4115829204546c1414982920c2c6bb83131b1235e4165800b1a460a7436681831ae60ad433986751b0220743f14183843a002c69181490196019c00684751afa01540a6c031081a372a077c0ef0f5620720a4c149028a35fa0a4c1151b06019c05984e70116036a0a2c00b079104560058bf881df12a428a40119bae002e0088d7f001603bc08a8d8281df00441c840eb936e35ea008c1450022362407780fb1b0613d4075844e828b00446c48d7901de03ec6c1808b00c60034315863f1aea0be414381450f6e3dec12e8215042e35cc023803101d710340754145802236246bc863f1aea0a1c17c80ef01f6360c368818481df00446c48d7909ea002c04582971ae2018c05980db05ea0c4c18783151aea35dc6bd8287043603bc315825d1ef61edc8dd87c281df0a5c6b880111b120c546bd81c7061e35dc03e8d79062635d4143805f05ea0b2c00580ef1b061b4441c87b70f663dec40a8faf09a213541af8d811b0e35b420a83428023002c008862b0c5e18b46ba8d7f029235cc6ab80c502890526008862d1afe18bc6ba862b00160524062822904e5052600580110c5618b46bf862f1aea051603a90e5086103be07d8566802303bc6c180111afe002c08ac3e31a5503be1c880118016004406384e71b0627a4075c46d1af900464cd8d79001600446ba8a05052e35c40758d8701de35ec0e383f10292360c26b86cd0d46002c6c186db111e22343d140ef8d9a1a8c005808b052e35c4188876504e2360c36d8ddb060a135c07740eb8d9a022c48486a300160a5c6b880630166138c0e480eb1af60c4406d827101f60c146c186db01df223c1fa87a281d7138c66088388023242414b8d7101de361c0e480eb1af635e416586cd002220e2075c4e3052e35c46678d788023017c0458063001a1edc3d98f7b209209748aa8d81042a35cc20a80470061002e6bc827b01160a5c6b8806301660b2c0058d8301f6004427380db05ea03ac6c48115054235d402f862f07ea053407786e91b0e1edc3a484e31ef6412c3b4411581d63624366808b00c6002c6c180fb0166004427380db05ea0b2c13d82971ae235cc08a8d75171a0c4413483f91aee0bb41fa814d00fa0b5415a889b106e1a9c54941158d9a0bd416582971ae218bc10b825d11463dec16a87b71aee20e41868d7a81d70a5c6b8808b00c6002c6c180fb0166004427380db062a35ec0e383f1062635d41878d7704360bd413d800d06ae3d8412d884d1ade1e6c0cb8f49016b03ac0ca40118016360c07d82cb04f6022c14b8d7100c602cc6bf80b50022362427580db06260c3c18a8d751aee35ec03e821b07e2071c8ad84d909be36046c385b11ec235ba008c0110016360c13d82971ae21b3417e81491b0e07240c28c87030500460058d831afe02d42f68010816b03ec0458063016618c43168d751b120c4c7bf40119afe00446b6800b1b0603ec13d808b00c602cc08a80b500fa01fc4ae8d771b02139406d8b8d061e191a08ac4df022902d614b8d71016a35ec1f882fb00c203ec16587990f66061437486c90f82362205ac06101f60b2c04582971ae2018c0598cdb1f8e362436682fd09c206143da87b30fde20540e481c31b0e35bc27485b121de36043fa8d7680230b2c14b8d7107ea00446bd83f9016a0a846b981a9174902d66bd8359052e35c40e2814104f635d41b6863111ae467c21e814480230a5c6b881c50016360c07d82cb04f6018c0598cdb002235d46d8863106b633546d7883c802302cc03180fb19b609ec04582971ae20c443b280db1b0e13ac4078d88801709ec14b8d71001635d41fa81c11ada07141c886d105960a5c6b880b503ea1e3c3c98f5b0e922dac41c83230dd235dc6bd82d31b1208945f090d7002102d614b8d710be602d2005c00b1ada07060b5819388ee36120c2c2cb052e2ed2005c391052e35c40e282f900be1b44165827b001611dc6c28f9d09a2135442740b581de361a005c07f1b0201ec6b7807d1aee02d414b8d71038a0be41658ee1215e1534315800b04c20d547c18d7a83070b2c6ca414d852e35c40e481158292361a089c1c91ae1040686e81dc81d70e5482040bd9ada07445f140bb9daa35f2057cd77220235ba02ecbe51a45007e28a85c90a3100466e08d6e801b02bc6bf80bd1ade003426f84d90eb2361a006c0111ada02ec080801f004a02cc0068d870226045402e8d89030613dc06d80eb21e635c48c58d7881d704540068d8700ba36240c180eb022600446b680bb020205346b881c51eb1017602e8d78829b02bc69e8d7e80bb02bc6bf805d1aea18cc0068d87022a03ac08980111ada02ec00f8025050e043c0e2814d1ae10456089805d1aea00346c380bd1ade00446b680bb020216c46c0807f03ae04546c483151af607447d2411583ae02f46b7800d1b0e16c46c0811300ba35d40578d7f002235b405d863304c21f946bd8675061a35da089c1d7015e35fc0088d6d0aa636142a6800d1b0e) (ReplayFast.packedGroup 6 0xbc16482cf061e466a060c02b0032094205ec69b181502ee292852915c502e634e86dc816f1ad47fc40b5980e403a059c32d02620d4203fc07100fe0a8a058c52f089215e2057c61b0892190a03fc051008e05ea03ec03102462cfa032c32d0a7501762e3860e80732e5c2378d6480671a7434f851480230ca41df823d07360ac41a3819d0691003e2cc908a801b0f044d1400b891e4022004c0310a5610ac679400781ee028a002c31521fd00060078d6d00161e0c4cd800721e6002c6918d790682000417d8d7b05ee35dc17e8d8905f235d405b800701ba031c05f800b1a46003463f863f17c20d841b489890a9a368c6e7874e8003003c6b6800701ba002c69180010172002400290f28013003c6b6800b11d100163b080051afe002c69184d509ae361c6c4863f020100160078d6d000e002c26990f311d100060058d23028e017400480011aea001400380dd0016348c02d8f31006600ec01c80b51af9001663f807d00fe01ec6bb8d811ade08941d090d710f61a644924001820e00240078d6d000e03740058d2300b631f46408d7900220fac000874f0eaa1d5c03287910e9235c418d81c5162a20541e0807b11a90006083800701ba002c691806d00ba000400240658f2a1dbc0078d6d000e002c691800d040a2e3c7ee80ae8023041c0048011000a0176003800f1ada07146b890f303a6361c0058d2308de35f469e84791afe21446c240059af2041c0078d6d000e0374063800b1a46016c7b48f3113263dec002854d04ba110431581588023003c6b6800701ba002c691807d00f602c46bb8d6f23121e72004cd790022002c691800905220a140598d73043a35d2004c00701ba002c691800f1ada35ec0e880090c9635d2004c00f1ada35ec0e8800b1a46016c00380dd001220543a7805d1afa01940198039016b35cc10e8007018202fc0058d23001a0532032c00f1ada35ec0e8800b1a46016c00380dd00123cc202ec00b1a4600ec0324009802235ec0078d6d00fa00040048d7700ba35cc10f80b311720192059c007018a002c691827b050a09c46ba4065800e0374005806d1a4501766bd800b1a4600240078d6d03a2001c06e8359016500466bd80111aea01740328d7d001a01f46bb822500fe360400380c1159235cc0048355001e35b40e880dd0016348c6bc80b39e7a3cfc61a40659af2017403d8d6f00120d540078d6d03a2001c0058d23001a02cc03290f31ae20fc479e8f8d0eee065c3ed80b480cb002c2378d2280bb003c6b681d10016348c1aa873f1af10046007825906d9003e00880070016348c0a28d7f0aca361423c800e8023002c6918dcb000e002c008816901fe0034059815f000e0374063800b1a4631fc4e98d791d96323c6d882fb0c361c7c0758d748023001c0058193001f43cc0bf40078016348c0038d7f0022360c007805d09e6361c0e481d3044d017602e80111b06001c6bf800b1b6e348a02ec00f0022360c0038d7f0016348c02e8d6d03a6056a02ec0111b06001c6bf800b1a4615940ee400f8022360c0058d231b6a01946bb80850022360c02e80071afe01a46bc81151aea0be40058d230596016c059840d001e3da403f8d8109da43bc06d8d7b061e02ec0788ee08177001c6bf807f1b0213b4769400f80ca35dc04280111b06001c6bf80691af202cc007844f21de036c2268d7b061e03c2007cf7b0016348c02d8d790596017408a8d7505f2001c6bf84ed1b0201fc3a8877b050a13cc6c391050f6600446c184f51b121b3c19083eb01b201946bb80b3017635ec1f3907906aa0e541d0825b1ade003c0c340bb9af204546ba82f90596002c691805b000e35fc2768d8109e6361c88287b30022360c27a8d890d9e248a032c0111b0601740038d7f1af204546ba82f90016348c14282cb00b63494888862b101a11bc6be840d215e40446c08d890cea1b3c355401180ba001c6bf80691af204546ba82f90016348c14282cb0166139c008808b01b60c3c6bb80651a4a18ac23a80ba80cb00440038d7f00d2139c059808b01b60c540324011802236046c480071afe139c02e8d79022a35d417c800b1a460a14165805b01661b343178303098e01966bd84e7016607440ea81c71ada361c6b8856d079900460038d7f215e18ac08a80071afe35e40328d7b00ba35d417c800b1a460b2c770854d04c200446b64065800e35fc20a84e700ba01a40058d231af204546ba82cb016643bc6bb8ecb215e18ac0778de31afa11cc6c285651b1e35b40e98d8680bb001c6bf805d1b06043c0898d8909ba293202ec0651b0e35e408a8d7505f20b2c0058d23050a017405e8d7b000e35fc03484d709a236246c080871dbd044e05980071afe01a40878d8909ba36047af84cf1af204546ba82f90596002c691828500ba02f46bd90ef104a3b82087c0651b0e35e408a8d7505f20b2c0058d23050a017405e8d7b000e35fc0348c2c80cb35e408a8d7505f20b2c0058d23050a017405e8d7b000e35fc03480b309aa138c26d8d831b12360418a8f5e80bb001c6bf800b1a460034059806502be00462b281aa800f0034059800701720174087854d00ca057a003c00b1a46003405984671b0a05240038355002235b40af856102d2044c6c34011800e04540a84007822a35d40088d830c62002c6918d79050a0be412f87950e9e)) (q (ReplayFast.packedGroup 6 0x8a60318228862f018c18b42cd80c60b3211cc06304710816031820480fb018c03e410d80c604322fdc063104d17d6031882880ff018c03f45f380c62f72083c063020d02de03180b68bcb018c7af45dd80c636aa002c0630009002603180088bb7018c4ec45d980c625622c4c063161515ee0318bc28ae3018c3ec456d80c628ca170c06305c1159e03189ae8aa7018c4d0454980c61d7a19ec063067914d6031912e8a57018c775451b80c63b7a27fc0630af5036e03180da8063018c01844fb80c614aa276c711065a0542270c7110179137e30c8af889bb09ac03244db89ee3e6226bc06307be2e8c01844d380c618ea268c5330b69133e2cc909e8997048c0d8c06303610f8e03182430ebe187c1f144c78d2e1322261c42b03ad049e0318137024d019e2138dee80c7224c033806310c112fe09d906b0dfe1512240c69b210d11562e0909a877f04ec4768cf2823b1c2442d40f590ba37da068c11d14ee0f044d340cf9e1643041a984811e360ccc07a875f01a2033c44840f5877e3c6c07a85a30b42430437f82bb08aa03d478d8f0b08020fec0fd8173055609a41f4449b8e760e9a22ac0eb08aa10040b982aa8907120c86086ff026a0d4c2e0849b0a9112ce259865d0cd230f2259ca5b0ca6298224dc055203d120e86086f91e4e04d41e28483168a0a82241c539093604d478d8353078a430407a85991e163fc41fd8111090605d224dc31507f5121e37e86f90dfe19244c08896890304d478d8f0b115903d609a8f1b116e239c09a835321821bfc2a3805500d215142e6873b1e1643141998b090df23c9c78d83bf0e1e2b242408487078a03d2243c6fd0df21bfc1d383fb0dfa1be437f8487191215cc088817b03ba192407544878c8603aa242cf5507f5120e0fd83e8874f1a2c348830f18a503d639d80550dfa094407a868b0d220e9c1fd830d1d8903d61fd8483080203d41784483861a0c0a240c4010416269223cc0d907d1117e18a83e8877f0cc48604307877e0c1a22ac279018a03641898aa4873b0e74289445182e6182a221c6cb0da23a521e6c661170d0f2633583008737315437142a194d219948d8867114b10776023821d0542297c03a839b018a355c1e4871f017e018c1e6832d203a0772220c45b12a910f61a38400860f2d8408f830687930a840238075079203146ab8637043a0e6c52f843d04a510fe25f8a8e887b1c7c05f8063065a0f8a1e4c21d008e0a841cd8075018a355c05f806307910e3607683f522da0a6c3c787c7071910c6064897707c9102e1c08a0088131c842bc91650dfe0fba203ca3b17b2198c5e544058e0e1c245fa43f18a5615221f7c9611365039e03d80e68797021c1e581dc87c71c041efc5350a6600c21e7c3cf16b228841c58b30879f0f3c52d837f17590f3e1c1838114690f3602382528797106c54543c98e3e087432182530c3607720e6c3b5076226b20e5c7331711071654a8c33183a160460041c38386072c0e281d11c19070e1e481c3039a37b21e4cc4d1bd10f161238352875b021447c439f83c20e7c4ab43a787f6100410580048743187c31082cc802b0054146439b80ea031413843978a5a15da1c8c583183d0e2630f84950d250dd675d86cd1d250dc683b885e86d71be437e8644857f0afc3108acc86c30544326435f807a3d8c7b6434781f23fc21a1c01718b505762f2815c8683240443e43238cca28d218fcb39070628e218ec6bd20790c5e120824900610c2e06583e481bf037c47941a18e962044384842309fa16340ac85fb0342449a0d1cabd03450c26619867d13f90c1e6c58348860b2c4c4318c4486071be437986ff0f950c064318b128223044420442f78dfa1be437f911510f6326c32242d5891216ea166c125026600c2102c0fd04090b2e38787a88587122c3ae421b8dde086a057c71d015d0aee2e687fc856f16fc1c442b584462f5a159c5991a7d0abe38e8a8c852f13c45c1428d8b8241ba143c695196d0a1638888ce84ff1a544d842738d3a0bca133c3bf20c9098600c892684bf170c261425d866e0aea12dc6651995096620684170a9108e6345869109ea23d207ac0f5208908a60288f14844f014412a42258dee470a01cc039172e119c22f84591abd00e601c822508e611ac6b142259d5611e46ae403980723ab210dc6f50dfa040210cc31104ed085e3848dd2842b1684862420589d6001201cc0391d7107d60e08ebf074907ce02a893b04a907c625981f1166a0e1c5b141f186f20df45db41a7834e1b9a0f6cc5118b21a9462b41dd816a2f0a0ebc5cd0a8507563028994839f0b1c11741c786520ec41a441c1862209e20d5c1e107cd06a628d834c833b0f4419a9088832714b484141879e36403c0988f46830b109c0ac4183884e10945dd415b82b6261c1d7898482b70ee41d989ba80d301a44e641598e12181a0a8d01d089905360298fee815303d4054414981d246741fa8cb0828f016c14282f91e61051605f80c9042504360868c82822b082c791411384ce0f5c4a6410f9f5a282c1d24107865a2a2c27f404b80960292080d01d08a103fe3328bcc80ff1c741358f2102ae1bfc37986fd0af2112403f89d88137162404d40f7878a3b043e683f681e3195c3308a5481d745a407586650cb230ea075d16901d63112077c6971ce903ae8b482c281bb) (ReplayFast.packedGroup 6 0x163a18fc9ed063d163e1dc899883570cbc773858f03563bda2c7c32f1dce415c1d245898d72191a23fc6e50c51034636583fb0ebe1b72006c72501a203ac33280d10cb2163c23f80b316a600342c48f6f0c79162633280d10cb230e40598b530b1e11fc555800d0e0a034c5bb832b0e9a3e04328447f8166096c0d0c385048e2e82006c00d0cb219942c780d101662d4c067863c801b06842c486590cca03443828bef13d62aac5e28591084630e439883c1178a0034285847f0a3e409460841a181a2162432c866517de27ac5558c39178a1da41e081a08ce300b42bd45898d36196433280d10166022c5a983810ed610041fd86d703f60c542c486dc8cd71dfc17746518cca034431ec3810ed5163e06886590cca02cc5a9837d161d0f263ac909e853f0a7c8b3410b8216254a1e1c1e30bd50346068830086470f0454843018166199442340d181a2033c3cf866507850bc631e859283431cc40d0422ba0b63bdc0f0858e81a31a1439480d0833f0bbc17886f3233225d2068c0d10cca1df4059872504561e8c0cf422b81660c8c59883870f422b0a068c665079203443448301078619ac4b1822b2132046c1c087050ca22a444e7851f0782374a335c66507920f0c0598b670e0a0e045488ba910ca2da232ac711218e04b432a892e8793034433886650d120c0433589632132046c1e48a071482292c341897a8cd702cc3ce83fa878702cc5ad40d18cca02cc41586650d1202cc382808b07863d5c1fd872d0a72100406882e103d61adc36d84f9108a2d341be86ac878719941fd83c301661c1433587a516421b0c53b47a58e0a02cc1be866a8f3f0df401f466b8f3e2b0a1e4c08b065e0d3484c8051024617ec1fd81b10f3214cc22384910d6e107c36b86db097210ba180c301079219940598725011619ac3d282a116ae091c5808353069a04c42b38381015e0abc5d58afb04d222423d2c3010792199405987250efa1e8e1e787a18e22091c580838505ee0d323cbc42317910f2618086650792230a0cfc37d033d0f26059877d07910c8e059867114410c0618083230166022c33e86650cd62d6c62387970f3b0f84200872d03f60fa406c86b90cd91e5e1fd8381175d0c063cb8665118619ac33283c301661c141808b1316422b0c53b879d0d87219436143018cd619941e180b30f421e7418047a181661c141be879f95022d544e38b268f3b022c29c82e10d6e02bc36b86cb0db61a6c43490328f2f199405983fb10550c8e3cb83228f3717ec32247978e4a0a8405987971e561e741e1872501661c1404586710cca1e6c52b8a0710ca28ac1e787998a720b82191c3fb0f320c8a3cbc79706a61c523cec6b70896191a3cbc0b30e2a04c43cb834c8f3702cc3328a208f3302cc4f647978e22022c24384490acd1c5605986710e291e0e29887828f2b0f7c2da47938e62299a28bcf030a2d178e2df85e28f1f0b3458445e38bc6182a3c6c50f0a0e402a3a4c97f077628e21eec15307ba0db21ecc3d90e9109be38f86b904de19123c1c72115e11e0640488428eff25d4178434782f60d1c0bc477d880202e60458b4501721dee10283fa8a0b143428280da8ef3031c06b82128ee70ee41dd898e8edf10a40ac476b8cb22e9a3b4c665137d1d9e1ef85bc8dcf16fc39e415b82b61b9c1da83c1150d1d96017801d04a102ce05986650cb230fa3b1cb7309de1d62116c22d0d1d1d860bc817d008a3b3a3afc205080101762d0820f00b91d7622a8c2f16e51d6629385c10eaf0b5408585ba8eab13ec380475393e62abc0478bcc8ea3030c4b2474f8e1e149c380474b8b6a1ce4380474982a60db23a1c2bd05dd1b8e1ed83dd01b51aa639b86dc827b04f435440b381661b8a39fc5cd0e4e15142a1842b05991c9e2e6852909f60b34216854a8dd7187437d861b059a1512374c2ef0c620bc2373c3bb02b51b8e338866514b91a1e6938544864719c419140b38d0a1a1c05946cb8e761b5a2b4c6fb0ad2236a343c26b0e3e022c0ab853b0be62534343885306d601c435c82a90d8b404c02881748d8719945684687894e3234023826b0e3e022c19c8687176601cc2fd83d717a6036a357c6450c8e186c7ef46ad8cca2c1a355c66517ed04e609781388d47149c35140b384d61c7c342808b06721a1c05983d907ae129c039807101b617ec5e940b38cca02ca343c26b0e3e022c1b789c306da0dac27a81530d72036c03984a68167230c135871f0672022c388832d01661a1a342c6650d091aa609480308d4f1c7c13583390e2202cc083433986722bba08cc18b02311a8e38787f71f451a263988c428d0f17ec46d901d15c51a163358c468167092c05946838a3e0f0410b467da1320cbc1a6824304961c4433ac10d024617d2339c52f0be9195619986548cdb1b5c36d869b13290e5e2ef83968cc7125434546558b96080c81c9199017a34e402189c90c15192e09681788c831a6c8b1463d8702233231dc42f083d18de2e491388c671aec35e80da8c630134129462fa22a0b3a241c05509f5033e09a80cf0905181e0628ed68b5f134c349413982720022146c093051902ee37d80ba86c31bec37f836087e3078443742158b9e085409785a1040618242d781b880c7018c1f843ad80c60eb2204c06308110f7e03183de87df018c1f743cb80c60f2a1d0c0630741))) (q (q (ReplayFast.packedGroup 6 0xfa2130c487069904a601a8483201e15241308a0f006a0f5c2888483201e3c6c05a854902520cb4388806506ce156c2314129865a1c84388901d0a4a04a41108229229e0d0c1b3867b0aca117a130c32d006a1c84388901d016a403c83a82430a56453c4fd80250a6209842a28a6e8a9300d42418721065a02d41eb85110e22033c80c829e89071eec24145458e222d3c20c857a87fb0ff42be44df869a04c42b344a3885e0a7a241c3d7019e120c25184df09db1f941a944df8a2210bc35682ab06220fe40b7845e8947120c47380cf07ae144401a84a306a60d3c125842f0ace112414f44a391ce00d438882ad00a20d2c121867489070f5c15043fd82ca15ca034c7c100d10f5e01a871108020fec1058483201e3c6c05a832d00ca055c1eb816f08f2102406688e3181209ac4d2873b07f9120e241840107f61c140ed83e9062a265436d44838802082c1fd803512ee1e6484c816f02c211e424184f50db5120e2f3857488f33f644cf857488131c841b9821d0812043480e836713bd11be02a87dc88c73bcc7ea845f83ca11f423884771abd115e4f2889d22ed02b622b80ad08ba11bc74f44579d36354c2318e96880b29fc33980308597186416543fda16226721eac1e1085e0d0c6a7813b080a120c2a2420589ce1e920f2c20508da11d46b541e18b9e174421741118ef6100205bc6b109bd02b66aa84571ab100d60678034813b3b840884035813a0d4c79b8034813b00d405b80ad013902e6043848d06e902b6482818f01d61cb448285870b4e063c039824704860774023862b0c3213b4473837507aa144421783fd1dc202b43198acf03c2079405c43fd8c321d6422383fb05c23bec349800508010f5630c8697091a466c18e90090c660b241ea8ace806b02dc15680b7013a1c4412184a30d2a42c4200872d0a72117c01a86d7134a1b7423c816f21fa12dc1fe44a3816e090c3b9809d055611e425187d511ce082c0fd837507f6187c18881c101b618cc22384930c86466c37b863a8947090c23c84a701d511e646f8f010f8510f628a84eb0bca03342d743fd8b0e2792088d0fd0d2502de21e80b6817302e4088847907fa0be425184571c423f9c70144a39c3e3f9c6ff44799d26381c71182f91fcd0446088828307fb3a3c22b8e9086d73af45ec8c01094630ca088c2831d2502e67398e6d08ae39e205bc0b70222100205bc36b006a048c098809d0d2a100410581fb01720ff405b802704a1117e34a86b1050e1fac36c43fda3560da2187c30f05910dae3dd82a086d31a34347808709a50816758847b1ac102763e6809d031f3cdc396840107f63c6c84c81fb11ce063c22f86da831f081423c866c813b027420082ad0223082c1a68331006a04c48078ee7115a15ec37c872b0dfe1c4412d8487088e0fec6c6800506d502763e68035024601441a587f10e5a0fec200824302de0aac3978587013a1f0c1b48111031e279204ec3fb05560c4420081fb048614e40288123094e239c2a4809d01b500d61a786f90e5600d40fd820f0b4e1f8a01ac03507f91fc63e6840102de1cbc02880b91e8e21843f7c00d14d91fae2558aa88fc73c6c3f142898fd60a0c1448d508fd7352414c8e5e86430c841ad83571bf10c868658e6680db0c847cb806c8fd343f420f443d887a44723f3c34d0fcb090c3e147d98fb20fe23f1cb1102f5162e2c58c568fbb1fec21a47db9e560fea3ecc70506ca3cb428c47d58e5a0fe42d3877e8f9b00343dd876d8f4e3162276cf1b065a1c7c3b64111865a1c44276901d1dc900d61a7811102e9000601b803500011f0e15581c107f51f06029805506a51eee397872b0df238141a747b98cae198461f47b78dfa107a3dacb7105622a823d4c2b115451e9e3308c488f4b2de4200470581b23b122edc65718710e5e390859d02ae0e5a2c2c5270e0a103c2dd4303866a0b0c2a94273a1ce17ec2ed40a58606029413941ff87da0b7a09bd029026d025e0ff809689970eec1dc84cb0b0a26323d1c5c7026a23b42a24743805e0c5c34e87428f43103c3c547058a4e27745b946558ace0d32181c69d018a0c0c17744cb87760ee44c542858e1a0a1225fc32f099512ce78e865484b7096c25942f78de60bda202c5cf097d0b0e2e182c286c71c14202411186c6044215dc529057501f603e82528be71c842f9405b80b63cc20a3c0e9028d041e3888106850b243c14241498532052207bc3af01ed1d8e07e88748b1f163c4eb83c115311d6620f86f70c91125e3ac849701ae42e43b1452b92323c6a04ec6b70d961b6c1ef84910a5616d202bc09d00ad063e388814d031e3fba218c0cb086114b6477852d0be91e7e28c84c48f3b04d44768b088983130481c444392ee19f209ec13d0a920d4a1bac5670f390af6221837484cb099415e479d8af600ac0d844cb899642623bfc90b03ca05f23b9c24b1d691da60b6860e857b0af411746518ca213ea3b3c08b0dee208c27d4651857a19420c8c1910ecd1d7e0c887290b721bfc5394729832216ea361c01b04822d02360c69d0efe2caa243c6f3090d1ab658282aa8d132dc45a18bf1154245ec5c943238ee60c8c4e74685855a0aac360831107f51a0e1cf81e1026f42e41a74127826e092c12181268ca309948ac4137869a0d4c09b8566824f159c093834e8c7b0e1c596458f8776) (ReplayFast.packedGroup 6 0x1f4c33083cd016a2edc8bd8b628047007c09b87a31f9218643b98711085e008c12185bf090a0d3c091852d02520dd477280bf089a0fe4307816d0071008e30c8022826f1864066c035003e16942d0857f02b6008c118809d0cca072a04ec66507d2121c372850b118d008e3b98353069a048c178401f819a008c00f869b0b863f3a00fc13d019a007c04e8c47006a2d9c3b98023031e3f2435f8a8502b60f8410b8a43028a309c39a87d30d12163409b8ea8842f0d4c1a68123066209720c7c023089e090c125814c828b1c2467887b517e104de0c78c42813b033478086530cc2313a011c0cd0e5e00d40668217013a1cac37c834f02e21c5c37a86f70b3e05141258243027a10bc00f80231012323c09b808b05aa15ea011cb67085e0f840114217819a15fc0a2801f027a00d40ad8a850e561c5c383884910321be41a7811b0462085a16ac41f00d21fac8a686ca804702b477090fd00461d5a10bc653042e21ac5fd409d8afe007c0a28713046204f401a815b07c20c7404e86bf05aa311c61f85db0d4a1d4c6df42d582b62a1416a431d950a2d9c16ac3e90dca1984312850b1805051616a80cc813b3c04066401f819a04f404e81310486092c00f80b90e561bd413f413186a60d3409886ff0df21bf40a2409d813a1cbc066409d819a027416a8243049615ec734872a813b03342cf813d085e00bc30f8f01013a1254299841e85e31bfc37c848285ab19dc1a642c397fa2f544508c1a845b2dec5ac8c410656117a094c61f005a00a424a83df02521c8c2314129805a186424a83df05aa1cec18e40cd880a08c401a813d02b60bc40668128829b097416180250af504a60e5836318ae21246248819128a3012066c2f1025210141258243019a02e413f861f12de15ea066c2f1006a27bc09e8129080a092c12183e1019a12440a640cd880a04f4217812906961a5401a82f113de092c12183e109021bf430f834f0af608b40b880bf019a144c0564481880a04a4125824304fe1e2424044918c3e022c2bd414d885e0d2c125824304fe1e2485783750926053402c8e9d08da3a8a178c035025200341a581b38cca19643b5838116a5053628980c500e61ab2094c76d006a101409e83e1001a0d0400f84910a2210bc1788e9d1d4619940d985030251007e12582430e2202e434b830f0dfa1bd430f834f029a007c2bd430f8d2e4024187868a892304f42d38035001a0d042178511092218640754491806a0f843888491069e2d3c0b880ac89231014006824b090b1bfc37c8333090510161a686fd0df20c9437f83530262048c08d8035027a056c1b1848513de072c248840518ae117c4648184892304c40918482890f10942138bbc890b0034241c71108c6021c240c49506e9118e24d82d488bf2dec3a68aac880b1014551444f86a605c415643418cca2d9a0a2c71101721a5c1d3413d806a0f8409a8bbf069e090c37f86f90666113c79389ef028a04f415d85c104fa0b5424887ce828b05141a0444f826a0d3c19986ff177e090c006891304fa04f210bc6df0dca184c10b8bfa888b077443943c187820ee44ea444388c2116c74d44099f8606aa202cbfd0e9a2dd218ec691063a0b221fccc310a2a0364164843c87df22bc1908b3687d31c1c33087450306206c31443d796fe194c5b3422d889e404485780d904590d2e3d58619050e1ac453e427f8d2a09fc345427d805a170424a82d484c3356c22e8ea0813b114c516809c838b07146008c4517b21dbc55b83c113f9097616185c311fa00c2128cc5717b6301413e8c488447123480442058c3e1a4a0c7c6a5187d01a646085b6808b01141a9404785da0bcc34c87ca806b01a401a8f371e3500d601a818f00d100d6034820503ba011c47380351e12088c1a78567055e03aa111cf3700d1081688e806883d314bc8a08701098a187c35040699eae01a20d9c79717e504a65f38423178101a63968068816b17a4556407d879a2dea034c0351e1206cc3be8069201e06cc12281290d3e41d401a8721065a02d438880cf1fde007c03e8a0e803f020400f88be80fb0cb4388851d00f906ce01a80690e420cb405a8f1b201e04a438881e9040a06cc200809f02de05847f784090052277c22b41b383d201a401a8721065a02d478d900f02521c4412180cf1fde06cc84a83d10d06088c0408087017e03343cf422387de04344a19046836700d4390832d0e2202d47f7900f04863c6c34b873d0366007c11183ee803f021c05f80cd003e1312111c61f06e908167a3806483d301a419680b5201e00d4388852b1e8e094433d856904b901a609480690d36120447380d080d307a40678223040a01a427682a080d301a40288f3904c101a64738035069a0cc403481310af611143d282619c0a117a111c12911ce07a401a844b044642641a7833300d20f5c22f85650aba05d45ca9106844700d40f4844b019e0fa40288f390f4a0d2c028826108921c4427f825104462d3c22f43e9806a112426f43d796f21f62130c711055a01441a58243080a18e415541e9825207a434d8d6683d30a8447381e90fce0cc43e141e9806a1c740f4826107d20d3c02883d70446087432443e9890e07a601a844303d2090c12583d7069e21cc134848487af1c441a5867483d300d4221871d06a60d3437f855707fa0a8c1fc826903d2)) (q (ReplayFast.packedGroup 6 0x229a011c01f025a021c093840f09e2008c02c8513132a01cc0bf4023803e021c093840f077e169c01a801f218e1be40968929010e049c207841b003a13c41f08023008e02b4854899522ad011e021817302d606dc2d8857c8067144422284a2803f00d43888773003e25dc5808f0b097e426408d8033013a011c20680a50b9213847e1800d0356031405184c5204a323c7808ac10ffe30143d3882f030a3112052c01f065e1c444bb84bf008e407420b809d00662c0401a80ab233606ac06a80a50b8615ac2da40ab808e007c4bb84bf065e1c4427a80ab14e643ec2f540ab803e25dc25f8047082e02746a68032808f0274019801f12ee12fc016832f006a011c2e484e1204a02ac0af85330b6a0adc05c80cd01b6043439780eb04d2191a086c501075a0e92066c073041a05f205cc033008e172404e801f12ee12fc01a85330b6a426408d8f0b16021dcc388857f0b4a17f47e1800d03561ffc06280a3098a108406640ab806a007c02380330b922c0438880d50811011e04e8033003e25dc25f802f16020cbc3b98035008e02945398190814b170c29985b50bd6036427b919b0355011e00f89770ee6426425f832f013a00cc08d8f0b160200d402386f50e322a7c21080a502e201cc0b180ab0aea254c2d4913b0bb202e4464800d0ffe0336602858f02b102e61628222814b00d43b9801f160225dc25f8033008e4264017810d013a02942e185b50ade05f430382dd05d2131c0d540ab94e6328a052c09d003e25dc25f80350ee62c040198047213200bc086855f1a990276019801f12ee122c25f404792ee4264017810d065e1c4420883fd0e0229cc30f8953035616a4062873d01461a6c76c81e8806700cc00f8b0112ee12fc785832f006a1c440528415203a02ac3978047204a1c8c14385bf001a259c77387ff06c608c4066843f0b1605143a2881b21ee30542c18bf4808f007c7858033014a02ac397832f0e2225dc25f901d082e105420c842f1dce08c484c8b01006a4094391863506ce111c155807302da1454023800d0ffe259c04e843f08ee3a341fa8e40813b02e415e809d188902ae01980a5003e0cbc3888977097e407420b909902e202ac1b382aa817320bc3308322815716742d28722814b007c785803312ee12fc017909916020cbc05590cd014a07d405c816d02c610bc2f6833f026e04a20a2c4cb077204f61dd8996826f11942388e6b1d1637f471f835b071904a62df80cda132046c77382310e2242c400682508173007c4bb84bf005e0cbc58080ab0252029601a80a50c8e09a436b8695035502ae00f8f0b085e00cc84c877312ee12fc016802f16021c44055845700e6016428a84e509d216fc26840ab82e20a7c301918d0bfa135c3504033803e25dc25f802f21320cbc019872b0e5e1c5c0b881288067007c785803316021dcc0558977097e00bc1978711019a07d405c90af203a1c8c2b182ab026e04c4464842f130603fe07f8bda82631aac60240b9803e3c2c2179099026205c409b88c9017104de00f909902c601cc0b88033019a25dc25f802d1dce2c041978773006a1c4423c85130e4603641f181aa8263007c4bb84bf005e0cbc01980cd025307d415540cd9dce25dc25f8f0b160200d433e85a7014a033420a8447050e06ac062851315d5033632386db03ba1e04404890a814b1ac435c81aa8067007c580877312ee12fc016802f21323c2c19780350e2200cc05280cd083242bc80e871908a6436c06c80c701ae06ac11c873b09ad033628884a302e21444217805980b202e62208eb108c23ab2052c0eb0067007c785909912ee12fc197871100661c5c7e4842f0a2240740b8829e8067007c4bb84bf0c3619f401a8b012132046c7738f0b065e1c4421785110b4e161c29981e503ba01cc0198ee10c6a111c15e8047001a1ffc0e240478a660e2434582c50e761ca406d40338c360cbc3ac8647092a0a5c115401f803e2c6c37c872b003e029431b801f048e00cc34e88588067029400f80eb16361be437f83c5048e1c4442c80330172011a019c73b018a0364528803302e21da205cd0350559029600f8b1b06621dcc0a6801f048e2efc58d83c5006a0f843b980b9001a02944f7842f0a22259c74d836b1d7a05bc1848e328173007c123869910b1008e1a089ee803f007c8668023003e1c4405e80b9006a03340d98c48819b00d400f879d085e02e43b980ab07c20f5c3328653090e36e45e88ab1011e27d205cc035003e1e741b180230696033421780b8819b00344f7822c817300d400689ef0ee6007c3ce83e1090e022c1ba802f059e39ec00689b48047007c01190cd01d500e63ce87730172066c09883750486187c1874023803e00e401a80230192003400f879d06c627bc116879d06c62a140ad8849103200344f780cd0462315c4a28661180503361b1834d064a0e6c1e6874d016903263b980b90c3204c4121830e8047007c8668022807316947e44023804600d44238c48804700e439780eb00721dcc055801f0f3a00d40ad80231f921c1c00687ff109220644f783e1085e121c6dc80c90462032e87b839a81931c441a68e570dfe1be43178e7b05b202d201cc01f0f3a00d42bf859d0b4a00e401180cd0ee61bf430f821b069e0dd40918171010a02fc06480cb087a128a01cc70702b600343ff82c30e6a) (q (ReplayFast.packedGroup 6 0x194413940e5954e04bc84f816b0cf60db411285531e321e8407240978b9e04bc04b42018b4208342e6826b0e3e0ce438786eb062e09fc153829f066a08043938700853f0f948098153053d0a9e06c831513c10a7e135867b02fa0a5e038855284ff09ac3ef8907066e1e3a055c42b233612343f440a182561c3c34b85d10156123c293887f074e028403440998d2e3b74345900901320eb213ec21f04a906360b8817321a504ae09586fb031904ae247812a831b174424780ef0f5e06343af84da84cb00bc64942619a9e2f5a128c2630a7506460c882f2849710a429f4247848e0df431e424795ba0e0455f4243847a129211cc6951b3108b611e808f1b410276120809c8457149c13e4223804e1d0a10dc5c10b09080630e8200842f00b43c1420d8a52130a102c3bb06e106160c28fa284030cec13241e98b3a24e20f2c56d0f29073e13181ce83c30f2484f8b3d081e125a0d5c5270b8206ac3a741c58b8222aa0dbc5eb14e225f2056c171015906ce1e88a1081e7055c0bd80f3009227420d8c733146106ae4ab806881bf0a9c06f41a183c6036a0cdc17f02f607640af419185de012c06282d0831f40c47c790b88317054c83c40b78d2a02da083c3df020d061600e87111fa102a605491bd0c1d060e2cc909082b70074100414d92f20ed451440b58816280a052c4fb1611007638880b5029a25dc197801d0e3e09ac33d8f1b201e042412185dd03620f2c80e80a4829b02d400e84dd016a00d4388801d065a1c7c135867b1702054c21883e50d4e036418a8360828b2364075413b9a0e0fb467e40b5803a237c05a813a827b1c1c7cf41299dc618a487b86131895049e38f826b12d5037600b80dc810b1a542e0808509ae125439486b30bd50376014843515e903266508ab30b6d02ae0558788810b0da404284d30cc600c205cc1dd02f502d6059801c81571bec579409381260f22053c3c1152e0f0409e40a38b8e42f43438f428143062c269409d8c3a0992043d057008f0e941d583e68047011c011826080fb12a404940479d2e354c2338e9c808726a4485402388e611646aa401f80e20a8a00ec01f004612cc00e832f218e007a01ccded06b638a200ec01f0046007445a8126803b00740238023003e1c4401c859b0a661b9c021807d078a0d3c35086f909163c1c3c580a10bfe130203ec12d003d010e04390db0f1500e602380ea803b007c86380470046007c37e88eb024e0074494812d040600e481c80a7008604a2023c01f12c6007c863803507c2008c7808047003e172c37f8929025a24bc45a8203024e40e40dc90df02ea05e40ee804310e6032406e8087081a00344f7878b0bfa0e6c03e80b5056239ec2368e7c808f007c863871d0046007c37f85cb15e640942ef8127082a2db2011c01f12c6008a019c0d912a1008e00f80b90066008c055804716360e1417b81a0808f007c019809d004602ac00680a3081a011c09dc1371891028e01782cf006a00341f083bf013a27bc62480a3015e04de3298c508147161c2d38e9d014639fa055c6950c3e02ac3458b1b0342105444b40a3884e028a055c01d005a00bc8cd869501560da424982c9018a2642019c01f0066027407540a397fa1ea45ba4033804600cc8cd800d1e021db2023c897218d00ce0238033081a007c1df803501460f8409b87b9188d04de28886610ca62f3c0c18c2909fa3a6a051c03507ad011e0198419081a007c1df8087004600d41f08449088e1444023800d1e02161c2d389ef06d63a8a023c01d005a00a4017868b040a1cec34c82c901aa17ac26b4033803e011c0198711014504a606286ac806700cc00f80a1218d033637b86f5083d028e0f0842f02760f1436a40a18dfe1eda019c023083a00ca023c01d0046187c023868b0d320814104802f05921cec00f80c5014e0aac05181731e81011e011861f006700cc56d840f0a2200d41f083d708863a5c2368e9e8067103c20d801f077e144425180590b4e05c486389290df2011a011c01f0046021c01985d110aa049c20680a10c82105c0944033803e02e400f8023010e00bc20684190cfe0efc066813700661cbc39586f9156a0d3a019c02f19360e1401a800d13de00bc64d8417081a00741f089671d3239ec0198449229a3f640538e9b1b723a1c24e82d7153904de494827e819b008c06684f51e023c2422940cd803e008c20b8087019a04a635f84490065033600f812d003a24a43888023010e106420b90c70df20e9c39d8921081a0efc075802909ea112435e85a721be15c43254087810e10540934023803e008c32080cc821b1d140ac850b103614da050c6970ba22bd405081270c3e037411140cd819a007c01185d10e223f0c35f90c70dfe1be437e878b09ee21da066c023003e021c2458126806717143c585bb09ee0f0a011c023003e431c37f86fd00660f540664033803e008c01990c70dfa24a419886ff025a0334217834303c23c3443c90df015a0aac0ba831304f21adc2b840cd883e02e604581268067007c01980a38a220f5402c4033803e24bc0968929218e008c3888033085e0d0c0f08f0d10f21cf486f86a1014602b60218ad68147028c0ba887304d21aec2b840338dfa1bfc20f8033024e23ac35f4033877e00ca055c61f04fd029630d875881471ab418982aa8047007c011809d825a) (ReplayFast.packedGroup 6 0x301460f81cb0a3e160c3088bda8043005446c80eb0166002400a807f0cc22364602801d0e0e015c60e80890b0600c200ac021002a237c059892b003a3d5c042406380c629ec1d98ad480c70ef41d88a88802b02cc0108009003a005446f807d0256025c031877d0125025e00e877d191a129c038825480fb02cc004801511be008403e8c050efa0074049c653012501f600e871f0efa09ac03e8c8c802b025c78480eb0cc202cc0048021012e3c240ce81130e42055c5f4826b07b204542bf80151809025e04b88df01d5025e01080090b5a3c0433080b3180a161c00ac01d1646015c0e5801480d308f401840218ca602cc00f802111be01a462840938e0e30ac0fc84270b1a00c2034c15704d617cc1578853129a2d44038827f04de1b12010c069084e0082034c0b30012007c46f85a70b0e04dc13d862b0e3e09ac253833900e201cc0c385fb0d6e1ae432480db1e72054c1ee8e6d1d1e37fc1b682f91fce328470f406391be3012010c00911be008202ecb25076e2ee202bc4271801007e46f801e8063043436f86e10e8e18a2010c0b31809007e33080b318b100563838159068a0432004c009002a3dbc02e40158012005405e800911b202cc01080ef052e0aac038801f0149008629380b3001200542d082150b8e02a446c801d0e0e2c2485e826101420ab40b6814b09f210844ff8ab922522f6a00fc2150b4201cc0b1802106d900560048015003e168439f812b11b20804075401f8012005400f81448043024c14685e10dc5007e2d085c70e3e01fc13586eb0672007c099809d00d2028c46d401f8b42171c584854b0a520c5c00f8432802b00240a28015026609ac38f870f094e058c5f48185054900562ca88d9002a0adc075401591b203ac58485290b42171c2a5826b003a10cc130801e8013002400a803100ae1df404b8bb3125642e40e285c10041015e018801500121f440758bb3024a04cc38f85ad017617ec0d54031802a00240188063013e015c34e83fb02ba14e436181b280af025c5d9892b00ae02b439d852708aa1d740108c231296122204bcbb3003a1c7c1358c8d053e01f619c82ab00e209542fd807c80c7005400487d101d61c7c13585ad06720f642e084cf032a0082018c0150012018c0184085839a2e22031c6950472027c02bcbb3125602b40db875c806300543e88009099e03ac38f826b0b5a18641ec81aa802b025c072805700c602140558253024a04cc004869f003a0c0c0648031002a10ac5398a7104bd032629385cd04ba090413180f305461bd40b1822f06da0ae406440ab84a60e8408b8529015502160318057012e00240728085038a007405988df02320cd400a869d0ea229cc335899f075a1b6a08cc707003a2a0c3ff88490f7a1a7408d8b25092e00bc5c481c704620642042c117024a04cc0e28529005e021411540e580c6039208bc12502660b3418b8553057d018e02b826b0176018c55a826c80c7002404b8057026604942fd809d0176045c031409d8e3e1c3c19a809d0ea9018e135871f00d217040f081ab02ca0354064836c8063088c0184057812e015c03180d391be032e059813680c71a7438f826b06720a94253831700e60aec4d24057812e018c2e6805680c7039405980d300120074541871f04d60ce404b870f0e0e149c84f84550842045c3ff821b0e8a206c0658231029e0aa41cf8062822f170438786990e7903ce1b7818f1e322dca072c7d101d5034e2d18fc8817704ac15984490599025e3e880b3012e04da056c12b0a4a16640c1821701e502864ff8b251572090c5ed40978e3e09ac00e86a3054901f60178ae280d314a405d406380e209ca010c52700d100267ab80090042173c02bc70f1db5008600480210482092427d8679012e015c075869d1349015e09785cf04920904031843304b2104c27d90c518463c34387871f04d6193417581bf022e0792010c4b10012008407585cf0e1e45c2010cf0d04d60392004cf57016601f400487d1025e08c400e84390e0e115401086a304a2108415a81cb0e3e002c094400980fa04bc15d80570aa61f44387852700420464139800901d501f600e807d0fa202cc05686ff0df6028406981cf09f601c415640a1815a028427d8071055203be1358136815b173c86280ad055902ee37f86fb0dee09ac5f487df054e2b2a02bc12f00e210b402b40a184c64564483818b044900260978455085a0aec2a981190012098c78680bb0a4e427c2e780a10dea03bc0c48f19029f33341b64119829e04620c4c12f057611542168553213e0ffc0048263045e0a8c12b816b06d903be0778ad921061acc35a81890ea21762050c12f08aa10b4293909f05763c3438780a10e02188c1318ccd06e501f6097826108a9017602e85a1041e1c0c59e807d079109463fb827c830f1c7c135879a80cb019409cc01d030d04ae19b8250804304ac01040bd8e1e02f205bc2871dc202da05dc12f05761c7c13580bb15c60ce430e813884db08342e6871f04d90ade2e4871f0b420834136c6eb075209b439f429784c63dc213fc53b052e0aa2129c5cd11550576200820b0d81005e013801704a501fe135859d02ae253454d8be902ba0c2c03f4115822a09fc2bc429f8226055c2cc82b3022a112c2e085d884ff112c06d40e5854609ac553870f0e3e0ce403880e5066a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c343878711021d06160c1872d0a2d060e386870f0e2208441d18429017506060258661042101ae035815d82ba460c638415d88b611a4637415788ea054e2368c74829f0284670414b8e1a101a0a3c9ef1a1105161ac8b3682771c3438880d282731c3438881f680a7014c79c41378efe470209ac5c901b904be0e9812e804b1c3c1108025044e151a03bc077028d016e03b805a826701dc486412f80ee3d62009c077002504ae03b8740825301dc40a4127822a29b2092cb911b21045e2e28a74822b049408a8383022e049c094812e824f04ac093412fa1a2032a095c125022e3c0401a865d0cde2c62092c125025300d4093c11506fe19a45d74125822a045c1c181251e022c92092c115022e0dfc13d8009024a08641fd8ae8824b045408b837f024a09ec3be824f051504963348ae08233430c793411786f60456004866916b5044e15588610efa195c535409385ce024a087c211084e0e8a03dc4e9034101de004810f00f601dc1c3838b11660074443410f80ee0e0403dc07b006a002403b866511ca0df4462407b80ee002403d88d711760e0c00e888880f701dc004837d11ad01de03d810f11a6007444a807706fe2442087c07b00ee0de4488407b801223c203bc077219a25b203cc3f101b501de03d807912da1c343978035021e2c3478485a3126a2fb403b8fcf11ba170c438891704ce3c144a4410f806a1c34089810f11ba2202089c0771f9e215c2e188d312661cbc2bf807b00f2047c1338785100215048648f0908462452087c03500ed01961978064821b32bc65386cf1971041e267813501a504163f682f281e7087431840ef96ba0dec53140e58ca62d6a012c055030900660af802b004a006433840e18cca3142069c009034d03460048680816f03f405b40cb8cbe2c8a064c73b01a1030600489028087166c2d288d90c1e18240218ecf0ec200640f3815e8137002404d40bd8c2a04f2054c0a9158d02ee00481a2816b1cf437983a48157002465283fa80bb017474f84691ab1012e00481f0806300c402580ab139602ec05a8d5a817700c400d804b0156272c7338e89017622bc51c40bb81d20be40b090211bf224b470e40b58062006c0b68163115e0c8450c40ab80360a2405580310036058c1908b38815700c400d828902da22ba025c0310036012c7448e5f06ae2894018804b1d12006c72f835721320a240b688af1671012e01891c10302426408d832f003602ac141804b07da04ec45783f507e6340c0b081ad064206944b8404ba1323b9c02880312382416c00d8a190642077c7fb804b214628da055d0991dce014401891c120b60e5419f801b1cce0fb417d80b5009602aa05ac725016a00c400d8e67064237cc0e883c70fae1f1c1c740b583be428c7fb40ab946e2cdc14481630641012e160800c8063006c3c383e10d023b9c0188ff1051100c634083e12132048c19790c71e16046c7738051046210c43c38033063e25fc3a48a4714da00c40559195009500c63848a3907c20354186831512a606040188793023a0814527859b14a500c638484d321da29740188a3c809714d47f8817c8037006c02581a90d01012e05e801b8182303c00d8b91238e0c4c0258d930fdd012e0608c0f07a602ec82d89cb00363a2473f80b505ae36f40268f4680370f4c49780c1181e02ec82d89cb1382006c13880c5016a0bb47e0804b06a502d605a8a088037221400d802f0ca90306060829b181e0f4c05d905b1d1227bc33283ce8183030414c8295017a3952060c0c11f9209d413b801b018a01d2060cd51051e34ec05ecfc9238d02ee1f08f2b1dcd0276780809c816f18044cf40ad85b6037a055c32f008d02a64dc811f168d029e00482471606251c5a540a58cfe00bc38d40a380120c1203ec07d14f5028633380a1046e08ec53d40a194b608dc556407f80fe247c4d6409d8e5e10040b98684812f00240af4031885200c2049c21f04aa00748d54085847a0ca41d882b121ee205c40f8f730f6207fc1cc4069895612b2032c01d181e011c188905a80bb11ec2308d54803f031480040159ed61c4c156400991be00240598c488013005402e8009201e09141268f1b01a6048c083400980ba019402e8f1d003e01a446f8711001202cc069871f010a08c40608765012642641148139044a29b40b188608127237c05980a700121c1c0e5809315721cd45c487b105be0a6c53640938e3e237c05980b718ad0216807805c80d300d402ec8df001202cc02e86691429017646f800905c624ac46f800905421df400488df054201a4059800911be19a4504805d145d01fe48f84ae80fb2a8c08f899680d3096c38f87ab041225aa02eca6506521c1c6cd40578b02291a010c7070061005605981048013022c00a872d0166007400a88d900ba00543968021002a015c004807d0d3a0cd436e86d70a0e143c371905d021d002600a88d900120074059839700d101f602b8145002901a6602842700d22c9202bc021002a09ac2d5885307b601f402b869d0f1a1b7203ec01500fe236400480b3180a01f421380698e0e0e440348ab880fb236400e8b248043005401088d901950086010801504d6015c34e8127037a1b5c25382970d6e1ae464d807301b6054c0cf867a80af005405988d901c100860598009002a008402b88d9026d015e46c807f037a) (ReplayFast.packedGroup 6 0xb6c53d8139068a10040b68cb2804f1c3c388884104aa10d40138d0f08da061c0888d1a805b0454001870d0e1e1cdc3888281184a1c5417989db029d005e001870f1261000e016847d005a005c386870f0e22051c0298c61000614240948c5f01e60302001c05318c200b400180170e1a1c3c2178c6f08b2259c6388fe1182e0a1c0064053828e0504016857f02fa002400187390e1a1c3c39b87110c0202dc2c380c10b2603743b183fb06b60642016c02d18ee014c0ae802d18ee000c3878fb700da31840f38561012d01b6016870f0e6e1ce421780dd18ee014c638806118d6000c00b86c90dba1b5c25484bb0a1a31cc62e851b09b2038c63681d1026501ae25d86a8805b1c3c016847500a633ec687842f138a103424c8c97158a0a740568ce080a7000c00b803d0bfa1aa201ec70d0e1e15742d3402d8e1e00b4217806a805b01ac24c870f0e2211a467b81470976324401680df05a60b6c0f98cdc805b33dc13d829101c23372001c003028e005c39b8009127a00b408886d6805b1c34388870f0746005c0a3802d000600f4029842f00da05a40b0809b9a1e32ac048c58302ed01b667a8d110e721c34387871119a207241fa806d1956059430480c11a1d01b6388870d0422045438780371ef2065c0a94053802e051c0168003007a1ce4378805319ea12a42da40538e1e1c343888147002e1424060850d005a000c01e811500a601b408481651a1e347c66b84bb027e07241fa8c97032e3cba036c147005a000c08a8711002e00f428685090e1e1c340608053001224f40bf85a70aca0554282806d006e000425d8caa80db0bd4364814908d2334a029c0e9093205a40ec81611a1e32cc10984bb006e465c0cb8091192d00f60c3803b001224f408a86c907d61004105811102d200f403682f505fa3ecc3b189f71a4100f62398cfa800700b40a380170d921bb4378803d0a9a15dc8c884e700a6000c01d811513e2061c1f583fb0802082c0fd819502de036c17a831100da32fc6728ca719de074c5098775171d01b6074806c8007051c01686ed0de200f42bb919100a6139c2a6809b19ea03a408a8009198a074c44f8ceb031e344c17e84e3025e000c02d409b807a4644386870f0e22103456282ad0e2a049a029c4e70e1e33fc08a8053093211d468889c5081a2b1464c80ad19c5014e387842f03aa014c688403d805a051c00b803d0136347c0528d190e1a1c3c2d3845d0a1210bc68840a58e1a1c3c27391a308a6169c7708d11050e14240068966813700f4016814708ce34648d184731a2100f60168147007a026c0528467198d02968d184731989026e01e8147002e026c664403d805a051c00b873703a600f42a885550012026c67d8d17113e33b405286d681371c3438785a70e1a1c3c38885090e5a18142178183042233d466883f505c900f60a3803d0e721bbc37686f30e1a1c3c38886f10012029c53c853907f610042d385b70e9605ec81084e505c100f6396870d0e22029a016c7390dda1c3438787110de231e40168c61007a31dc2bb85510b0e182410780a6807b051c01e80170e1a1c3c2d385090c0a10bc63780538802060a01ec02d18f2051c8c8859d09ce153463081d30e1a1c3c38889f100a6318c0b7899518be126450987710eee1d6c79d803d18de043c07e811507f607ec0ca80db18d20c448038c66807b31ac38789c5081a2b1462e803d18c9014e635870d0e1e1c440f583f5080205d45cc8211084e014c637402d98f2051c39c870d0e22052c63b802d0a9a05dc62f80f302c2318c30485f1013500b60a38c79005a317c079813a805b052c63b8009023605dc0cd854f005a3b2c638414b82ca05a4200814a82a7199457b414b8e221c34108870f0746193c62f87390cca109c57b8c6f135606fa0a3c6a9002d04a6386870f02ee15342c340f382c21002059cd1b1992347c26a81d30251005e07980b305461c3c0a3814b18de005c63a8ac5081a1184638414b802e054c0a3c01708f6051c0ab8d0c828f005c23d814b0e1e02cc079840d158a0a8a079c70d054102ce38680b30cb603cc156411382260c6402541138e1a1c440898bac81e7002410e80b30dde1bcc38687371d7e2f7c0e081f50f861a34006818b028d022633280888167005c0598c6b08f633e2059c017016603cc36686d11a3a18fc0a5c4691a2903ce0598017053a1c3c0ab846908f634546868f390c7e10bc4e280551a3a126464a80f319bd02ce00b870f18ea1b44059827b02ae11846378c71085e271479c863f0932317402a8c7b18ca03ce17e835e8167005c63a86d10e721cdc3888a6b0526319410e8a5f01e6093c02a84cd18ba1ba46378c0f093e02cc0a54017802e1c3415682a0832b03f429a41918622319a0c7c63f0f9219fa0c2c40102750606387891d11fd044e11e8ae6802f1c343888017022631bc03584e703120602089c10500aa322c39c870f0e6e10bc06e870d0e2202340888180820b1c3407540e180aa1c3c39b8711049e099481f84370976041200bc1850e22093c00b86ef0dda1c34004811505c61c543ed811114b6044c32280e0830b1c343878711030a043a0c5c6ef0e1a1cdc75f868d03d9061620083fb03b603f40c2800914f20aac10e831104f2023427380da83131cb43d2418588421ce439b84eb030a061c57a8110830f)) (q (ReplayFast.packedGroup 6 0x165c05580130cc2020429281d7005a1eb2007c0c90b2e029406e8083011a0074055804b001e09840b182ac81c7165c00986150e6202ac046801d00c6037c09e408d8b2e0232055c59700261984055807281c31b7400f86c70d95018e031807f014f3d5c05340df847a128206ec5250d0e222a06dc23d009d03462c1811c80f7128408f806680ab177c0f4402d805a004c024c66100e500b6046802d00920154156402d813e01ec29280d10116308c219802d015e1b4c2e0908480f7027c04680d123461d9c06d85c70a1e308c6a7856d0b7616d403d82690b11036e04f880914e2034404691a30ece308c6a7856d0b8216d2068c807014900ce3c380330a3103061bc8b1c8163170c24785b880630074018401b8012006a041c71d016101ee041807a8133045404c40b7803a29aa05ac7bd069208f400940ad81f602b4395872f0df205c47f8835101a102ce019839c815b2bf439740ab8efa041a054c03f01a5023608a808c814f258c06940a5814a194c009c013189100fe009803e80fb004c03e40a580263142031c01300c501fe009807e8147004c0e540a180261ffa04dc013119502660098392812f004c5ec4095802627f2048c01315fd02360098a6c810b004c551408180262ada03cc013152d01ce0098c5880e3004c60f406d802630da035c01316c901a60098b7480cf004c4ff4061802629ea02fc01313c5014e0098c56809f2ae4009c0090025005e34d80168097166480a403f803a049a001c00300d100f60018100805f000c0a8402d800617d2014c0032039009e00182ea802f000c39e40138602004c3328616802700d401f400d822a272a005c42908fe092a002c621058e002a001c00500061c343878737001a1b64009801700923ce404680ea80270034009857f00061ce4235818708023e1c0b68129195d005e0028737001a1b6438687111a1a344c67a80290d9e1cb4025400d8012004c2bf80030e1a1c3c38880fb001a005c273802f0182017c0c383a30b2202442c18053005a32ac0538cd102c607f41fa8cc5004e036c59b835b062233aa017c00d09ce001439b86d703110036009857f00061bb4386870f0de200340178187173a1002006c003000a1bbc376870d0e6e00340ee86450dae03aa006c013007a00342328cf6807b004c2328cdc805f004c2328d0a8053004c001870d0e1e1c4409480c11e6e32aa006c00900260014001870d0e1e1cdc3888049085e10d4506919b05e606043968207001a044c09c4013800a1cdc36b8013000605ac00280030dde1bb438687111a4200bc67d4013800a000c37786ed0e1a1c440098d2119f600a4017c0eb0d9a190c322801703ba343c6708627014500a600287370dad004e0098005011a1cdc36b81048027004c01e885121ba157427985ff0bfa3f7c01780290026001400186ed0d5e07740308281009d0186001807304d2178c06d4013800a1cdc36b80130dda000c377870d0e2206140b98d2119f61b34075804b0c86139c0c4405f830e33d2027c73705e61c343888009022a1c541718a451446296c05080ab00cd004e00280030e1a1cdc38886d9009e004c2a6817302e2100404a810d0095013e02786ed0dde1bcc37885771a2e3b843a5404f800a10ec8c8808d009e34846648d1f0aaa18b460c404f88764644009c0030e721c3438784510b4d0016002872d0602000c388870d000a1cb4171807300e21c3c1d1818700121ce437686f1005a004c101804f02e2058c30786090a36009c79c8a0d0af206ec053807b0b060c4c1f7404f800a004c101870d0e221c3c39683a3005a000c1718073030e1ce481c805f02d6013c30584eb141a009c18a8078809f000c02f816b000a004c1018739037240e438687110e1e1cb41d1802d05c601cc108818700121bbc39b84f70bfa146c0f1802701b60eb4217804f062602d40c68099197a2ca409c8b5f158e021459b405f800a004c10187390372002430481790bbe437a009c0050e1a1c44387872d074600b400182e300e601c400486ed0de2017c7db8f39027e004c0b981670af2029c2c18cb31a2e3324054855506b2347c28d8d0480271c3c388870d000a1cb4004801315ee02a4386871115bd004e38780030e221c34002872d05c601c402f843508063edc09f8f3900120e8c10881870bda329c64f8cad01da0fd40308b3715ce2754193806b0afe16740b58307014e327411f8235028645b43c8801280d71194659405f800a1c34388870f0e5a0e8c016800305c601cc0c3873919ea014c66883f515ee32ac0b881630c12146c0134053800605cc0b6809a805b1c3c39b8135116a0d0c14240058e1a0014001871102e61004069402780121c3467a8cd1198a34041fa8144800b002400186ed0e1a1c3c38886f1005a01cc002858701820fec2008a790a363ec2002c003005a01cc004870d0e22009c332821114f20012013c003005a01cc013808100a6001600183fb0222100428d816d02ce001468f8cb3199213d404a85551a2d014e386870f0e22061c1088d0f0cc210bc035804a804f33ec001802d00e21bbc376870d0e1e1cdc3888c9701c6009c17981dd19da017c17c8053030e084468786531e72192462840538e6e22f41698cfb000600b4039811507d60fec08884010636146c0b380b30f65009e67d800900061c34388802719c2) (ReplayFast.packedGroup 5 0x2fb408a80310b062922009c009006a000c1f0801d0025003e07c800d00de030c05f800902f2057c0158670801b03e40618171069e05c4004801d050200d400183e12052001447b811512fd00160018035001200740064003801600741978021002e0d3484c800305023fc408c812302e203ec02c894f227e003c23740038006002c84c872f02ca0092001c00b002e0084014872b00060334866832f069a4264028801712ee00d4004857b09fe087c002808720b6031418a80b3006500a600b84b9003f12dc843401780163c24005801f0012426400b802502e21cba00bd09902ca005a012c03500120194012802908c2351c00a8d328053008401a800900ca350c00a8d2e804b008401a800900ca11a423d8e711c0200561ad8014803f002c866800b065e0d3484c8051006a0024288801f1e02011c0ad80931f9e269406380e08043002c784800b065e0d3484c8051006a00240328977003a008438b845321fa323c0638ff110c21b6c07880b6804300a401e802f06ee035c085879a802f42640b1816121be04da00ac115001200745124013801a17ba005c0a90026012400a809f001500560528239002e1df40318013004203fc21280df002900863be804e802f033c005401181aa3c4a005c0130cc204c40058073015200fc3be80630026234421380170b0e008449f880510960104050400b8152002c016872d1191002e03980a90efa1534012800b1eae00fc031801311a20244042805f00d2212439a87bd0f621f4c0088053008308e4052402d8a9a008603980a90026109c3be80251eae00fc03183eb02b201f4010850b008208f411985210a46026c09587c501310096051800b00e1005e39680a8801f1a7c264400b814e0024016800f00d60c9c00b801301fe04c419f807f01b60cfc02a8429069225a43df88050015005e01285c3002d00960398009005a0cfc069804f004a0184025802c804b01840168025009e01b439880530dc20cfc03f800f0262019c46485030a7a17dc40185d30ff2064c07f842303310186016800f067e015603d81308097012c016870b067e01fc05a884880970c9c035402d807e1282012c5bf00a9003e2cc800e802b014c05080bc801f165c009866101161494046801d001e108421281d70a86025c06480ba801f165c004806b0156165c05280130cc2022c292800f00a60b2c00a85cd041a1a1c19e834b00e50056046801d0a4a02ac2cb80a50e3a009400986611e1a005402580cb012e02240408095045a023c0168da508ee369a025c597014a1ac405785c101b9003e046801d0156165c00986610116038c040806100960de400780788097))) (q (q (ReplayFast.packedGroup 4 0x740028035023200046f88029213237346f68115147228945188a4f148e0d742c0851f1bf205cc6968037005617e42ac402b875e175c2ea807707ee03dc3f082ff10262dbc02d40298016003c00080051bda007408a8119006a05bc0188057149d003e08a801d0042294a000c001003a00140f5800f06b633a400180158afe00340be4003801607ac010801d022a046401a8003001a05d408d812d002629245f6814d0239004e00e8a3903de25fa007c1151449000600e8115144a002c0098001023200d4002802106420d6c01c81731a8205bc3bc800306a60d3c43686ff0666003c2de85b31dc2398422e80f48027002c000801d022a04640028021002600e4005801d0042045408c8013006a1de4410895f0aa228fc2c68a488027287450f85811435000600e812d125e00042bf83468003007408a8a250042001408a812d002a040c86383330dfe065c19f832106b600e40b98d41000206bc0da8012800300040908da8802b00546f04025803a049200bc035002d0086866800a802f000c1f040138b7616dc27788211391003e8188b9502e9003600e800d01f6003a006c01d0502003449781171fe1003600e800d001f3fc40228074801b002c784800b01f2007400687510b7e010a006c00b001a03e408c801d001200d4306800f0026) (ReplayFast.packedGroup 3 0x46400f842e80271a6c36c80b10d8d004600784b5001a0014010836500b9003e780800a80070064000c00b006a0074000800f0036000c0b783531e02471a001c01d022a00040068c0f20b6000c002802102ea34dc09680251bda035406c82f500220c4c85c8e3b1c5e38f40e18e0d01d2138c073805b1c6a00ec7f58e32801f002c00e8001006a0014010857f001e009406280d50022004c10985ef015a05f2009c12d017224ba007c00b003a045408c80211492160c5f64003801607ac00e81150362008408c8035001a05d408d812d002629245f6814d01a1000600280011986003c001800f03d60052007c00b001e)) (q (ReplayFast.packedGroup 2 0x6004800b1e12005c007800121be04540028021001a004400180d703b2114c011816506a600541b288090d36458c009804d097a009c0034015801a0014007800301ae114c02e4013800a007447b897e8023002c08c800100223edc0af40118016003c08c800121be035406b81e7002210bc34d80130016) (q (ReplayFast.packedGroup 1 0xe0058f0100062ebc3298bb10007002c004809d000a0d5408a800f000603bc3298a5c800b04540048a248007002c00188df0139000e0008115142d) (ReplayFast.packedGroup 0 0x4800501ca000c1bc80050002194c58b40058006003c00080c116b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29605 : (runProg 6 (evenMask 217) (s29605,get4 s29605 0) p29605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h88 h94 h100 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z796 76),Z5058,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5786,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2489,Z7273,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R Z5216 u114 114),Z973,Z973⟩,⟨(R Z1893 u45 45),Z6031,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2755,Z7661,Z2755,Z2755⟩⟩,⟨⟨Z387,Z4416,Z387,Z387⟩,⟨(R u7 Z1143 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z6570,Z2044,Z2044⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨(R u28 Z1401 28),Z5581,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2243,Z6895,Z2243,Z2243⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5096 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5838 u114 114),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z7379,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z4215,Z293,Z293⟩,⟨Z999,(R Z5271 u114 114),Z999,Z999⟩,⟨(R (R Z1945 u46 46) u54 54),Z6111,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2821 u114 114),Z7778,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R Z461 u12 12),Z4562,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1207,(R (R Z5414 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u57 Z2091 57),Z6698,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z663,Z4942,Z663,Z663⟩,⟨Z1487,(R Z5632 u114 114),Z1487,Z1487⟩,⟨(R u76 Z2281 76),Z6951,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z891,(R Z5151 u114 114),Z891,Z891⟩,⟨(R u36 Z1773 36),(R Z5858 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2659,Z7463,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z4286,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,Z5320,Z1058,Z1058⟩,⟨Z1969,Z6198,Z1969,Z1969⟩,(R Z2873 u127 127)⟩,⟨⟨Z493,(R (R Z4619 u63 63) u127 127),Z493,Z493⟩,⟨(R u28 Z1290 28),Z5466,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2162 u46 46),Z6809,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3319⟩,⟨⟨Z705,(R Z4973 u114 114),Z705,Z705⟩,⟨(R u62 Z1520 62),(R Z5732 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7010,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5185,Z943,Z943⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5962,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7597,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4342,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1100 u54 54),(R Z5346 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1996 7),Z6386,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u76 Z573 76),Z4711,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1378,(R (R Z5505 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2222,Z6859,Z2222,Z2222⟩,Z3382⟩,⟨⟨(R u71 Z745 71),Z5018,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u127 127),Z5758,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u109 Z2429 109),Z7098,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,Z5071,Z800,Z800⟩,⟨(R u1 Z1674 1),Z5798,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2503 u128 128),Z7294,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z247,Z4139,Z247,Z247⟩,⟨(R u28 Z978 28),Z5233,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u109 Z1899 109),Z6047,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2764,(R Z7701 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R Z4447 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5399,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z6598,Z2070,Z2070⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u109 Z629 109),Z4926,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1409 28),(R (R Z5586 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2248,Z6900,Z2248,Z2248⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z5108,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5844,Z1729,Z1729⟩,⟨(R Z2585 u54 54),Z7414,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z297,Z4239,Z297,Z297⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5297 u63 63) u127 127),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1951,Z6134,Z1951,Z1951⟩,⟨Z2848,Z7793,Z2848,Z2848⟩⟩,⟨⟨Z476,Z4572,Z476,Z476⟩,⟨(R u57 Z1242 57),Z5429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6735,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R Z677 u46 46),Z4947,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5639 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2325 109),Z6962,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z902,Z5158,Z902,Z902⟩,⟨Z1805,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1805,Z1805⟩,⟨(R Z2663 u116 116),Z7493,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5326 u63 63) u127 127),Z1070,Z1070⟩,⟨Z1974,Z6218,Z1974,Z1974⟩,Z2878⟩,⟨⟨(R Z517 u12 12),(R Z4679 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1313,Z5477,Z1313,Z1313⟩,⟨Z2187,Z6814,Z2187,Z2187⟩,Z3326⟩,⟨⟨(R u7 Z714 7),Z4980,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1576 u63 63),(R Z5740 u114 114),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2388 126),Z7026,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4070,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z5190,Z950,Z950⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5982,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7602,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4350,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,(R (R Z5351 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6415,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z579 76),(R (R Z4719 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1385,(R Z5515 u114 114),Z1385,Z1385⟩,⟨Z2230,Z6868,Z2230,Z2230⟩,Z3388⟩,⟨⟨(R u71 Z751 71),(R (R Z5028 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),Z5771,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2440 109),Z7173,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,(R Z5082 u114 114),Z804,Z804⟩,⟨(R u65 Z1694 65),(R Z5802 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z7314,Z2507,Z2507⟩⟩,⟨⟨Z269,Z4184,Z269,Z269⟩,⟨Z982,(R Z5241 u114 114),Z982,Z982⟩,⟨(R u109 Z1908 109),Z6074,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2770 u125 125),(R Z7714 u88 88),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4467 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z5404 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u100 100),Z6618,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u109 Z641 109),Z4932,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5610,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u36 Z2256 36),Z6923,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R Z5114 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1760 u100 100),(R (R Z5849 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2623 52),(R Z7440 u88 88),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4251 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1032,Z5305,Z1032,Z1032⟩,⟨Z1956,Z6151,Z1956,Z1956⟩,⟨Z2852,Z7808,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z480 76),Z4584,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),(R Z5437 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6758,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z683,Z4952,Z683,Z683⟩,⟨(R u62 Z1507 62),(R (R Z5646 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2336 109),Z6976,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u114 114),Z5176,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1815 u100 100),(R (R Z5868 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 Z2668 52),Z7509,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4310 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,(R Z5334 u114 114),Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z6318,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1339 u94 94),(R (R Z5493 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2196,(R Z6835 u88 88),Z2196,Z2196⟩,Z3352⟩,⟨⟨(R u7 Z722 7),Z4987,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,Z5745,Z1580,Z1580⟩,⟨(R u126 Z2394 126),Z7056,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4095,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z964,Z5197,Z964,Z964⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6002,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7613,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4367 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5369,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u71 Z2019 71),Z6457,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z587 76),Z4906,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1390 u92 92),(R Z5545 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2235,Z6886,Z2235,Z2235⟩,Z3424⟩,⟨⟨(R Z779 u12 12),(R Z5045 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1614,(R Z5775 u114 114),Z1614,Z1614⟩,⟨Z2461,Z7218,Z2461,Z2461⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5089,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R (R Z5810 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z7337,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z288,Z4199,Z288,Z288⟩,⟨(R u28 Z987 28),(R (R Z5246 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1924,Z6090,Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z7770,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z436,Z4536,Z436,Z436⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨(R Z2081 u100 100),Z6642,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3047 121)⟩,⟨⟨Z653,(R (R Z4936 u63 63) u127 127),Z653,Z653⟩,⟨Z1469,(R (R Z5616 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u76 Z2272 76),Z6934,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,(R (R Z5126 u63 63) u127 127),Z877,Z877⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5853 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2655,Z7457,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z4262,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1050,(R (R Z5312 u63 63) u127 127),Z1050,Z1050⟩,⟨Z1962,Z6166,Z1962,Z1962⟩,⟨Z2858,Z7823,Z2858,Z2858⟩⟩,⟨⟨Z484,Z4607,Z484,Z484⟩,⟨(R u121 Z1277 121),(R (R Z5442 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z701 u94 94),Z4964,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1515 62),(R (R Z5652 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7001,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3548⟩⟩,⟨⟨⟨Z88,(R Z3951 u114 114),Z88,Z88⟩,⟨Z917,(R Z5180 u114 114),Z917,Z917⟩,⟨(R u36 Z1820 36),(R (R Z5872 u63 63) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7533,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4320,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z5341,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6358 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2928 u88 88) u128 128)⟩,⟨⟨Z531,Z4704,Z531,Z531⟩,⟨(R u28 Z1347 28),(R Z5497 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2212,Z6851,Z2212,Z2212⟩,Z3372⟩,⟨⟨(R u71 Z736 71),Z5010,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,Z5750,Z1585,Z1585⟩,⟨(R (R Z2425 u45 45) u63 63),Z7073,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4111,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5204,Z969,Z969⟩,⟨(R u36 Z1836 36),Z6018,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2741 u54 54),Z7623,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4383,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z6514 u88 88),Z2030,Z2030⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4914,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1395 28),(R Z5573 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2239,(R Z6890 u88 88),Z2239,Z2239⟩,Z3430⟩,⟨⟨Z788,Z5052,Z788,Z788⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5780,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7261,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),Z5060,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1659,(R (R Z5787 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2491,Z7274,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4123,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z975 28),Z5220,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1894,Z6034,Z1894,Z1894⟩,⟨Z2757,Z7673,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4419 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5388,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2047 36),Z6585,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2965⟩,⟨⟨Z620,Z4922,Z620,Z620⟩,⟨(R u28 Z1403 28),Z5582,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2244 36),Z6896,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5100,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1723 36),(R Z5839 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2556 u114 114),Z7388,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z294,Z4227,Z294,Z294⟩,⟨(R (R Z1017 u88 88) u92 92),Z5275,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6114,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z7787,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z469 76),Z4563,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1208,Z5415,Z1208,Z1208⟩,⟨(R u57 Z2093 57),Z6713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3069 u127 127)⟩,⟨⟨Z669,Z4943,Z669,Z669⟩,⟨Z1490,Z5634,Z1490,Z1490⟩,⟨(R u76 Z2284 76),Z6953,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z892,Z5153,Z892,Z892⟩,⟨Z1791,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z7464,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4290 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R Z5321 u114 114),Z1060,Z1060⟩,⟨Z1971,Z6199,Z1971,Z1971⟩,(R Z2875 u127 127)⟩,⟨⟨Z509,(R Z4651 u114 114),Z509,Z509⟩,⟨(R u28 Z1299 28),(R Z5467 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2183,Z6811,Z2183,Z2183⟩,Z3322⟩,⟨⟨(R u7 Z707 7),Z4975,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7012,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4062,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,(R (R Z5186 u63 63) u127 127),Z945,Z945⟩,⟨(R u36 Z1825 36),Z5970,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2679 52),Z7598,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4344,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1101 u54 54),Z5348,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1997 7),Z6390,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u76 Z574 76),Z4714,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,Z5506,Z1379,Z1379⟩,⟨Z2223,Z6864,Z2223,Z2223⟩,Z3384⟩,⟨⟨(R u71 Z746 71),Z5019,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u127 127),Z5759,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2431 109),Z7101,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),Z5073,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1675 1),Z5799,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2504 u128 128),Z7295,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z263,(R Z4167 u114 114),Z263,Z263⟩,⟨(R u52 (R u28 Z979 28) 52),Z5236,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u109 Z1902 109),Z6050,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2766 u125 125),(R Z7705 u88 88),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4454,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5401,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z6602,Z2071,Z2071⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u109 Z632 109),Z4927,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1412 28),(R Z5602 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u36 Z2250 36),Z6901,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z5109 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z5845,Z1743,Z1743⟩,⟨Z2613,Z7417,Z2613,Z2613⟩⟩,⟨⟨Z298,Z4243,Z298,Z298⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5298 u114 114),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z1952,Z6138,Z1952,Z1952⟩,⟨(R Z2849 u63 63),Z7798,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4574,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),Z5432,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6751,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨(R Z678 u46 46),Z4948,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5640 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2326 109),Z6965,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z904,(R Z5159 u114 114),Z904,Z904⟩,⟨Z1808,Z5864,Z1808,Z1808⟩,⟨(R Z2664 u116 116),Z7495,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4305,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z5327,Z1072,Z1072⟩,⟨Z1975,Z6247,Z1975,Z1975⟩,(R u52 Z2884 52)⟩,⟨⟨(R Z518 u12 12),(R Z4683 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1322,Z5479,Z1322,Z1322⟩,⟨Z2188,Z6817,Z2188,Z2188⟩,Z3331⟩,⟨⟨(R u7 Z716 7),Z4981,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u63 63),(R Z5741 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2390 126),Z7037,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3586⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨Z952,(R (R Z5191 u63 63) u127 127),Z952,Z952⟩,⟨(R u36 Z1829 36),(R Z5986 u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7605,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4352,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,Z5363,Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z6418,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u76 Z581 76),(R (R Z4720 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,Z5519,Z1386,Z1386⟩,⟨Z2232,Z6874,Z2232,Z2232⟩,Z3390⟩,⟨⟨Z758,(R Z5042 u114 114),Z758,Z758⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨(R Z2452 u127 127),Z7179,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,Z5085,Z808,Z808⟩,⟨(R u65 Z1695 65),(R Z5803 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z7326,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,(R (R Z4186 u63 63) u127 127),Z270,Z270⟩,⟨(R u52 Z983 52),Z5242,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1909,Z6079,Z1909,Z1909⟩,⟨(R Z2771 u125 125),(R Z7723 u88 88),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4468 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5405 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),Z6626,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u109 Z644 109),Z4933,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5611 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u36 Z2259 36),Z6925,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3473⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z871,Z5118,Z871,Z871⟩,⟨(R (R Z1761 u100 100) u114 114),Z5850,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2632,Z7453,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z309 7),Z4255,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,(R (R Z5306 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1957,Z6154,Z1957,Z1957⟩,⟨Z2854,Z7809,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4587 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),Z5439,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6759,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z689,Z4955,Z689,Z689⟩,⟨(R u62 Z1509 62),Z5648,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2339 109),Z6977,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z914 u114 114),(R (R Z5177 u63 63) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1816 u100 100),Z5869,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u52 (R u36 Z2669 36) 52),(R Z7516 u88 88),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4311 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5336,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6322,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2907⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5494 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2198,Z6848,Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u7 Z723 7),Z4988,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,(R (R Z5746 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2401,Z7059,Z2401,Z2401⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4100 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z966,Z5198,Z966,Z966⟩,⟨(R u36 Z1833 36),Z6006,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2719,Z7614,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4368 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5371,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2021 71),Z6471,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 Z590 76),Z4907,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1391 u92 92),Z5547,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2236,Z6887,Z2236,Z2236⟩,Z3425⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1617 28),(R Z5776 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2463,Z7223,Z2463,Z2463⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5092,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5812,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z7338,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z4201,Z289,Z289⟩,⟨(R u52 (R u28 Z988 28) 52),Z5261,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1925,Z6098,Z1925,Z1925⟩,⟨(R u126 Z2812 126),Z7771,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,Z4539,Z440,Z440⟩,⟨Z1203,Z5410,Z1203,Z1203⟩,⟨(R Z2082 u100 100),Z6674,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3048 121)⟩,⟨⟨Z654,Z4938,Z654,Z654⟩,⟨Z1472,(R Z5619 u114 114),Z1472,Z1472⟩,⟨Z2274,Z6937,Z2274,Z2274⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z879,Z5146,Z879,Z879⟩,⟨Z1765,(R Z5854 u114 114),Z1765,Z1765⟩,⟨Z2656,Z7458,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z4263,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,Z5314,Z1051,Z1051⟩,⟨Z1963,Z6178,Z1963,Z1963⟩,⟨Z2863,Z7845,Z2863,Z2863⟩⟩,⟨⟨Z485,Z4614,Z485,Z485⟩,⟨(R u121 Z1279 121),(R Z5458 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),Z6802,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z702 u94 94),Z4966,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1516 62),Z5714,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7003,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z5181 u114 114),Z938,Z938⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5883,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2675 52),Z7535,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4330,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5342,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6370,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z2929 u88 88) u116 116) u128 128)⟩,⟨⟨Z535,(R (R Z4706 u63 63) u127 127),Z535,Z535⟩,⟨(R u28 Z1349 28),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2217,Z6852,Z2217,Z2217⟩,Z3373⟩,⟨⟨(R u71 Z739 71),(R (R Z5011 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R (R Z5752 u63 63) u127 127),Z1590,Z1590⟩,⟨(R Z2426 u63 63),Z7077,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,Z5206,Z970,Z970⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6026,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2743 u54 54),Z7652,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4399 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5376 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2035 36),(R Z6518 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4915 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1396 28),(R Z5575 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2240,Z6892,Z2240,Z2240⟩,Z3443⟩,⟨⟨(R u76 Z790 76),(R (R Z5053 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R Z5782 u63 63) u127 127),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7262,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z5066,Z798,Z798⟩,⟨(R u1 Z1666 1),(R (R Z5788 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,Z7275,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4124,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,(R (R Z5221 u63 63) u127 127),Z976,Z976⟩,⟨(R Z1895 u45 45),Z6039,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2758,Z7675,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4420 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R Z5389 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,Z6586,Z2059,Z2059⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z621 u45 45),Z4923,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1405 28),(R (R Z5583 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2245,Z6897,Z2245,Z2245⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z5101 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1724 36),(R Z5841 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2563 52),Z7399,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z295,(R Z4231 u114 114),Z295,Z295⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z5276 u63 63) u127 127),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6118,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z7788,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z470 76),(R Z4566 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R (R Z5417 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6718,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071⟩,⟨⟨(R Z675 u46 46),Z4945,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5636,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2287 76),Z6954,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z5155,Z895,Z895⟩,⟨Z1802,(R Z5860 u114 114),Z1802,Z1802⟩,⟨(R Z2661 u116 116),Z7465,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4291 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,Z5324,Z1064,Z1064⟩,⟨Z1972,Z6202,Z1972,Z1972⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z514 u12 12),Z4658,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1302 28),Z5469,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2185,Z6812,Z2185,Z2185⟩,Z3323⟩,⟨⟨(R u7 Z710 7),Z4977,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R Z5738 u114 114),Z1554,Z1554⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7016,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z5188,Z947,Z947⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5974,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7599,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4347 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,Z5349,Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z6406 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z576 76),Z4716,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,(R (R Z5508 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2224,Z6865,Z2224,Z2224⟩,Z3385⟩,⟨⟨(R u71 Z748 71),(R (R Z5020 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),(R (R Z5760 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2434,Z7112,Z2434,Z2434⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),Z5074,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1689 65),Z5800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u128 128),Z7298,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z265,Z4177,Z265,Z265⟩,⟨(R u52 Z980 52),Z5237,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1903,(R Z6058 u88 88),Z1903,Z1903⟩,⟨(R Z2767 u125 125),(R Z7707 u88 88),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4455,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R (R Z5402 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2072,Z6610,Z2072,Z2072⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u109 Z635 109),Z4928,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5606,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u36 Z2253 36),Z6919,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5111,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,(R (R Z5846 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u52 Z2619 52),Z7428,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4248,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z5301 u114 114),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z1953,Z6142,Z1953,Z1953⟩,⟨(R Z2850 u63 63),Z7799,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z478 76),Z4575,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),Z5434,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6755,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z679,Z4950,Z679,Z679⟩,⟨(R Z1499 u125 125),(R Z5641 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2330 109),Z6974,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5163,Z907,Z907⟩,⟨(R Z1813 u100 100),Z5866,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z7506,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),Z4306,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,Z5330,Z1073,Z1073⟩,⟨Z1976,Z6271,Z1976,Z1976⟩,(R u52 Z2885 52)⟩,⟨⟨Z519,(R Z4686 u114 114),Z519,Z519⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5488 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2189,Z6823,Z2189,Z2189⟩,Z3341⟩,⟨⟨(R u7 Z719 7),Z4984,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),(R (R (R Z5742 u63 63) u114 114) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2391 126),Z7044,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4083,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R (R Z5192 u63 63) u127 127),Z958,Z958⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5994,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2684 52),Z7608,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4354,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5366,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2016 71),Z6434,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z583 76),(R (R Z4731 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u92 92),(R (R Z5520 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2233,Z6884,Z2233,Z2233⟩,Z3413⟩,⟨⟨Z773,(R Z5043 u114 114),Z773,Z773⟩,⟨(R u28 Z1611 28),(R (R Z5773 u63 63) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2454,Z7193,Z2454,Z2454⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z5086,Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5805 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z7335,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z284,(R (R Z4187 u63 63) u127 127),Z284,Z284⟩,⟨(R u28 Z984 28),Z5244,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1914 109),Z6082,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2800 126),(R Z7729 u88 88),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4519,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z5406 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u100 100),Z6634,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3034 57)⟩,⟨⟨Z646,Z4934,Z646,Z646⟩,⟨Z1447,Z5613,Z1447,Z1447⟩,⟨Z2269,Z6926,Z2269,Z2269⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R Z5121 u114 114),Z873,Z873⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5851 u63 63) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2651,Z7454,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z310 7),Z4256,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1046,(R (R Z5309 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1960,Z6158,Z1960,Z1960⟩,⟨Z2855,Z7812,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z482 76),Z4595,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1274 121),Z5440,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6766,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z693,Z4956,Z693,Z693⟩,⟨(R u62 Z1510 62),(R (R Z5649 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6983 u88 88),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z915 u114 114),(R Z5178 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1817,(R (R Z5870 u63 63) u127 127),Z1817,Z1817⟩,⟨(R u52 Z2671 52),(R Z7518 u88 88),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6330,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,(R Z5495 u114 114),Z1341,Z1341⟩,⟨Z2207,Z6849,Z2207,Z2207⟩,Z3355⟩,⟨⟨(R u7 Z725 7),Z4989,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,Z5748,Z1582,Z1582⟩,⟨Z2406,Z7065,Z2406,Z2406⟩,Z3606⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4104,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z967,Z5201,Z967,Z967⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6010,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2735,Z7615,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z4371,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R (R Z5372 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z6502 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4911,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5549,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2237,Z6888,Z2237,Z2237⟩,Z3427⟩,⟨⟨(R Z783 u12 12),Z5049,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u28 Z1623 28),(R Z5777 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2472,Z7224,Z2472,Z2472⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z5093,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5814,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7366,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z4203,Z291,Z291⟩,⟨(R u52 Z989 52),Z5266,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z7772,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z457,Z4543,Z457,Z457⟩,⟨Z1204,(R (R Z5411 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2083,Z6686,Z2083,Z2083⟩,(R u121 Z3058 121)⟩,⟨⟨Z657,Z4939,Z657,Z657⟩,⟨Z1484,Z5621,Z1484,Z1484⟩,⟨(R u76 Z2275 76),Z6940,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R (R Z5147 u63 63) u127 127),Z882,Z882⟩,⟨(R u36 Z1770 36),(R Z5855 u114 114),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2657,Z7460,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z4264,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z5316,Z1054,Z1054⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,Z2864⟩,⟨⟨Z486,Z4616,Z486,Z486⟩,⟨(R u121 Z1280 121),Z5462,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),Z6806,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z703 u94 94),Z4969,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1518 62),Z5715,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7005,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R (R Z5182 u63 63) u114 114) u127 127),Z940,Z940⟩,⟨(R u36 Z1822 36),Z5954,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),(R Z7582 u88 88),(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z334,Z4332,Z334,Z334⟩,⟨Z1093,Z5343,Z1093,Z1093⟩,⟨(R u7 Z1993 7),Z6374,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z2930 u88 88) u116 116) u128 128)⟩,⟨⟨Z538,(R (R Z4707 u63 63) u127 127),Z538,Z538⟩,⟨(R u28 Z1350 28),(R (R Z5502 u63 63) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2220,Z6856,Z2220,Z2220⟩,Z3375⟩,⟨⟨(R u71 Z740 71),(R Z5015 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,Z5754,Z1591,Z1591⟩,⟨(R (R Z2427 u45 45) u63 63),Z7079,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,(R (R Z5207 u63 63) u127 127),Z971,Z971⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6029,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R Z2744 u54 54),Z7655,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4400 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),Z5378,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2041 36),(R Z6519 u88 88),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4919,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1398 28),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2241,Z6893,Z2241,Z2241⟩,Z3445⟩,⟨⟨(R u76 Z791 76),Z5054,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5784,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2485,Z7265,Z2485,Z2485⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,(R Z5067 u114 114),Z799,Z799⟩,⟨(R u1 Z1672 1),(R Z5796 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u128 128),Z7283,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4131,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z977 52),Z5222,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1897 u45 45),Z6042,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2761,(R Z7697 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),(R Z4446 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5397 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z6587,Z2064,Z2064⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z625 u45 45),Z4924,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1407 28),Z5584,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2247 36),Z6898,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5102,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1726 36),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 Z2576 52),Z7405,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z296,Z4236,Z296,Z296⟩,⟨(R (R Z1019 u88 88) u116 116),Z5296,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6126 u88 88),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2837,Z7791,Z2837,Z2837⟩⟩,⟨⟨Z472,(R Z4567 u114 114),Z472,Z472⟩,⟨(R u57 Z1239 57),(R Z5425 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6725,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨(R Z676 u46 46),(R Z4946 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5638 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2289 u100 100),Z6955,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z901,(R (R Z5156 u63 63) u127 127),Z901,Z901⟩,⟨Z1803,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1803,Z1803⟩,⟨(R Z2662 u116 116),(R Z7490 u88 88),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4296,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z5325,Z1067,Z1067⟩,⟨Z1973,Z6206,Z1973,Z1973⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z515 u12 12),Z4659,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1305,Z5471,Z1305,Z1305⟩,⟨Z2186,Z6813,Z2186,Z2186⟩,Z3325⟩,⟨⟨(R u7 Z713 7),(R (R Z4978 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R Z5739 u114 114),Z1574,Z1574⟩,⟨(R u126 Z2386 126),Z7022,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4067,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z948,(R (R Z5189 u63 63) u127 127),Z948,Z948⟩,⟨(R u36 Z1827 36),Z5978,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2681 52),Z7601,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4348 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1109,Z5350,Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z6414,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z577 76),(R (R Z4718 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1384,Z5511,Z1384,Z1384⟩,⟨Z2226,Z6866,Z2226,Z2226⟩,Z3386⟩,⟨⟨(R u71 Z749 71),Z5027,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),(R Z5768 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2438 109),Z7164,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),Z5075,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1692 65),(R (R Z5801 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),Z7308,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z267,Z4179,Z267,Z267⟩,⟨(R u28 Z981 28),Z5240,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u109 Z1905 109),Z6066,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2769 u125 125),(R Z7708 u88 88),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4464,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5403 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,Z6614,Z2076,Z2076⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u109 Z638 109),(R Z4931 u114 114),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5608,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2254,Z6920,Z2254,Z2254⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5113,Z859,Z859⟩,⟨(R (R Z1759 u100 100) u114 114),Z5848,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u52 Z2620 52),(R Z7435 u88 88),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4249 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1023,Z1023⟩,⟨Z1954,Z6150,Z1954,Z1954⟩,⟨(R Z2851 u63 63),Z7804,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1268 121),Z5436,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6757,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨Z680,(R (R Z4951 u63 63) u127 127),Z680,Z680⟩,⟨(R u62 Z1504 62),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2334 109),Z6975,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z912 u114 114),(R (R Z5164 u63 63) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1814 u100 100),(R (R Z5867 u63 63) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2667 52),Z7507,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4308,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,Z5333,Z1074,Z1074⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,Z2888⟩,⟨⟨(R u76 Z522 76),(R Z4688 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5492,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2194,(R Z6833 u88 88),Z2194,Z2194⟩,Z3351⟩,⟨⟨(R u7 Z720 7),(R Z4985 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),Z5744,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2393 126),Z7055,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4094,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z961,Z5195,Z961,Z961⟩,⟨(R u36 Z1831 36),Z5998,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7612,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4364,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5367 u114 114),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u71 Z2018 71),(R Z6450 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z585 76),(R (R Z4732 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),Z5544,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2234,Z6885,Z2234,Z2234⟩,Z3422⟩,⟨⟨Z774,(R Z5044 u114 114),Z774,Z774⟩,⟨(R u28 Z1612 28),(R Z5774 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2459,Z7207,Z2459,Z2459⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z5087 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5809,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z7336,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,(R (R Z4188 u63 63) u127 127),Z287,Z287⟩,⟨(R u52 (R u28 Z985 28) 52),Z5245,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1920,Z6086,Z1920,Z1920⟩,⟨(R u126 Z2806 126),Z7769,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4527,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1193,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1193,Z1193⟩,⟨Z2080,Z6638,Z2080,Z2080⟩,(R u121 Z3046 121)⟩,⟨⟨Z652,Z4935,Z652,Z652⟩,⟨Z1461,Z5615,Z1461,Z1461⟩,⟨Z2271,Z6931,Z2271,Z2271⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z875,Z5125,Z875,Z875⟩,⟨(R Z1763 u114 114),(R (R Z5852 u63 63) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2652,Z7456,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z4259,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z5310,Z1049,Z1049⟩,⟨Z1961,Z6159,Z1961,Z1961⟩,⟨Z2857,Z7822,Z2857,Z2857⟩⟩,⟨⟨Z483,(R Z4599 u114 114),Z483,Z483⟩,⟨(R u121 Z1276 121),Z5441,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z6784,Z2145,Z2145⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z699 u94 94),(R Z4960 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1513 62),Z5650,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6986 u88 88),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,⟨(R Z916 u114 114),(R Z5179 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1819 36),(R (R Z5871 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7531,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4319,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R Z5339 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6334,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2926 u88 88) u116 116) u128 128)⟩,⟨⟨(R u76 Z529 76),Z4696,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1346 28),(R Z5496 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2210,Z6850,Z2210,Z2210⟩,Z3357⟩,⟨⟨(R u71 Z733 71),(R (R Z4990 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R (R Z5749 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2408,Z7070,Z2408,Z2408⟩,Z3609⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,⟨Z968,(R Z5202 u114 114),Z968,Z968⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6014,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R Z2740 u54 54),Z7622,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z364 71),Z4372,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5373,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z6506 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z594 76),Z4912,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,(R Z5572 u114 114),Z1393,Z1393⟩,⟨Z2238,Z6889,Z2238,Z2238⟩,Z3428⟩,⟨⟨(R u76 Z785 76),(R (R Z5050 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1630 u64 64),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7258,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5095,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R (R Z5816 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z7373,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,Z4211,Z292,Z292⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z5267 u63 63) u127 127),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z7777,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨Z1205,Z5413,Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6690,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z660,Z4941,Z660,Z660⟩,⟨Z1485,Z5623,Z1485,Z1485⟩,⟨(R u76 Z2278 76),Z6947,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,Z5148,Z884,Z884⟩,⟨(R u36 Z1771 36),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2658,Z7461,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z4274,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z5318,Z1056,Z1056⟩,⟨Z1966,(R Z6190 u88 88),Z1966,Z1966⟩,(R Z2872 u127 127)⟩,⟨⟨Z491,(R (R Z4618 u63 63) u127 127),Z491,Z491⟩,⟨Z1288,(R (R Z5463 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2161 u46 46),(R Z6807 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3318⟩,⟨⟨(R Z704 u94 94),Z4972,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1519 62),(R (R Z5716 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7008,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z5184,Z942,Z942⟩,⟨(R u36 Z1823 36),Z5958,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2677 52),(R Z7584 u88 88),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4334,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1098 u54 54),Z5345,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1995 7),Z6382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2942 57)⟩,⟨⟨Z545,(R (R Z4708 u63 63) u127 127),Z545,Z545⟩,⟨Z1358,Z5504,Z1358,Z1358⟩,⟨Z2221,Z6858,Z2221,Z2221⟩,Z3378⟩,⟨⟨(R u71 Z742 71),Z5017,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,Z5757,Z1600,Z1600⟩,⟨(R u109 Z2428 109),Z7089,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4118 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),Z5211,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2749,Z7656,Z2749,Z2749⟩⟩,⟨⟨(R Z386 u88 88),Z4407,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u7 Z1141 7),Z5380,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2042 36),(R Z6522 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4920 u63 63) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1399 28),(R (R Z5580 u63 63) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2242,Z6894,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R u76 Z795 76),(R (R Z5056 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5785 u63 63) u127 127),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2487,Z7268,Z2487,Z2487⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29605 ok29605)
