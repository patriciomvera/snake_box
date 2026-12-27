import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s12966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138001460822078) (lf 57349) (lf 57349)) (lf 7449731143) (lf 3375473) (lf 954857684640268332)) (node (node (lf 6375612447) (lf 972874282441244684) (lf 6375612447) (lf 6375612447)) (lf 105785658228184424664121374) (lf 117659824472116) (lf 105561572573248)) (node (lf 11812577444) (lf 69826438324303) (lf 131956697071716) (lf 1008922871206723668)) (node (lf 12953575611) (lf 3227913) (lf 123151745499164) (lf 137998775828502))) (node (node (node (lf 1122313) (lf 138003608305758) (lf 1122313) (lf 1122313)) (lf 1098997070630109332) (lf 3383707) (lf 954862082686779444)) (node (node (lf 125906229469349) (lf 118754235842586) (lf 125906229469349) (lf 125906229469349)) (lf 1603338648727339044) (lf 131953878499386) (lf 105561572851776)) (node (lf 62125695672361) (lf 811059) (lf 92365016858652) (lf 1117010363385987158)) (node (lf 125908377247941) (lf 3195163) (lf 774711503340535848) (lf 16844931098))) (node (node (node (lf 5436088337) (lf 7969741112153366380552) (lf 5436088337) (lf 5436088337)) (lf 53332287348809) (lf 16643981340) (lf 98964503085108)) (node (node (lf 26940786663433) (lf 891802893152731172) (lf 26940786663433) (lf 26940786663433)) (lf 62129454243941) (lf 15301640264) (lf 117656200593480)) (node (lf 3959857203) (lf 2023543) (lf 1008908577555300380) (lf 9150666049822886068324)) (node (lf 57729796874311) (lf 3178801) (lf 9150449844055423057960) (lf 1130500274499485732))) (node (node (node (lf 14496743572) (lf 972852293282758664) (lf 14496743572) (lf 14496743572)) (lf 52232909840411) (lf 98967589650476) (lf 1080966172667232314)) (node (node (lf 97318121808009) (lf 7305793455477668479024) (lf 97318121808009) (lf 97318121808009)) (lf 62129453998121) (lf 123159664394326) (lf 8855392030659290234956)) (node (lf 135252682260630) (lf 16712122612) (lf 1008918473160097820) (lf 137997836697608)) (node (lf 12175256455500821782594) (lf 3490121) (lf 954855488435683368) (lf 138003608223786)))) (node (node (node (node (lf 286739) (lf 1130525565549002822) (lf 286739) (lf 286739)) (lf 62128917192777) (lf 3482023) (lf 1008900880974168108)) (node (node (lf 4228112407) (lf 118754235842572) (lf 4228112407) (lf 4228112407)) (lf 1843297) (lf 131953475846196) (lf 954868680159297600)) (node (lf 3288719403) (lf 1966319) (lf 131956831289446) (lf 116556688998484)) (node (lf 4362592289) (lf 3195149) (lf 136347495645212) (lf 1130507970141470742))) (node (node (node (lf 1376393) (lf 74768938270728) (lf 1376393) (lf 1376393)) (lf 103367511432038939215151126) (lf 11543085084) (lf 98964502806580)) (node (node (lf 125356406538405) (lf 891820483057057824) (lf 125356406538405) (lf 125356406538405)) (lf 1099008066820260036) (lf 116561118134336) (lf 112156226453576)) (node (lf 91882494582086001678942224) (lf 2023635) (lf 918828887084204060) (lf 123152416637018)) (node (lf 98530627489893313900199942) (lf 3178785) (lf 8486313014205142695976) (lf 16845176858))) (node (node (node (lf 14295670933) (lf 7231916385199915925512) (lf 14295670933) (lf 14295670933)) (lf 66526963769429) (lf 105564391079976) (lf 864793391492759610)) (node (node (lf 57727112241161) (lf 972868785957175334) (lf 57727112241161) (lf 57727112241161)) (lf 62129454243913) (lf 116561923440716) (lf 1117015860944044104)) (node (lf 1532083) (lf 8523800679) (lf 105559156588572) (lf 1117019159881777254)) (node (lf 57729259986953) (lf 3178809) (lf 1026913080728682536) (lf 1130500274633703462))) (node (node (node (lf 50031738740763) (lf 1071938082556772364) (lf 50031738740763) (lf 50031738740763)) (lf 745501) (lf 11543461932) (lf 1026922976736215098)) (node (node (lf 58827831877675) (lf 972874283515314224) (lf 58827831877675) (lf 58827831877675)) (lf 16175177957) (lf 15033172058) (lf 1117004865827717196)) (node (lf 8120705065) (lf 2056429) (lf 1080976068271767580) (lf 1130534357481406472)) (node (lf 5436448843) (lf 3277151) (lf 1008898682622050344) (lf 1130512369932877872)))) (node (node (node (node (lf 1409359877) (lf 138003205521482) (lf 1409359877) (lf 1409359877)) (lf 15034097868) (lf 3424633) (lf 1116987273641803820)) (node (node (lf 10625756967207516225552) (lf 1071938082556821524) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 15101313232) (lf 105565599039546) (lf 1008911876090445888)) (node (lf 3154468903) (lf 62129856716849) (lf 1032298) (lf 1080980466318524500)) (node (lf 12953567408) (lf 3162383) (lf 1080987063388209180) (lf 1130534358420930582))) (node (node (node (lf 9961593105864873607174) (lf 882780298318970888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9076798002144061571270) (lf 13690830876) (lf 7896161325630509187124)) (node (node (lf 15503532199) (lf 130849266532384) (lf 15503532199) (lf 15503532199)) (lf 108203214782563847118798918) (lf 126456722931776) (lf 116555346772040)) (node (lf 132504104607917) (lf 2056371) (lf 864790088797028380) (lf 1080990361923141722)) (node (lf 1753287) (lf 3211559) (lf 837761896781660200) (lf 138000520839200))) (node (node (node (lf 10256777031044682629126) (lf 792708308187611144) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14564384981) (lf 123156577386536) (lf 102261695512634)) (node (node (lf 57727112224777) (lf 108858631045162) (lf 57727112224777) (lf 57727112224777)) (lf 66528037642341) (lf 136353133035596) (lf 1080990361923141704)) (node (lf 134152566751380) (lf 16712130775) (lf 1080969471201902620) (lf 1117024657439916144)) (node (lf 57729796874249) (lf 3359035) (lf 7822338313941447966760) (lf 1130522264866586662))) (node (node (node (lf 18143888236565) (lf 2818834444) (lf 18143888236565) (lf 18143888236565)) (lf 696397) (lf 131952938975276) (lf 1116994970223198266)) (node (node (lf 10994736881380318601250) (lf 936857581124190278) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 15906676909) (lf 16107044954) (lf 9150593979034708475980)) (node (lf 1414164371814629402) (lf 1720444884563640382) (lf 116554273030172) (lf 137999715434508)) (node (lf 15839371460) (lf 3391845) (lf 1116985074618548264) (lf 1130525564072607792)))) (node (node (node (node (lf 73735) (lf 1130525566220091472) (lf 73735) (lf 73735)) (lf 14430150867) (lf 3187075) (lf 864790089333997620)) (node (node (lf 55528894308389) (lf 972858890352525332) (lf 55528894308389) (lf 55528894308389)) (lf 7181492323) (lf 1008908577555300359) (lf 1035933474525855808)) (node (lf 7449468967) (lf 132507191877809) (lf 864783491727163420) (lf 1117010363385856086)) (node (lf 5033746499) (lf 3293455) (lf 126450951569436) (lf 16844668954))) (node (node (node (lf 2214731785) (lf 6493992579054663139336) (lf 2214731785) (lf 2214731785)) (lf 1777753) (lf 15301640220) (lf 1008905279020679220)) (node (node (lf 2751782949) (lf 972867685371428900) (lf 2751782949) (lf 2751782949)) (lf 1071983720075411622) (lf 13690830920) (lf 117653784674376)) (node (lf 131953275011240) (lf 2040053) (lf 1008905279020367900) (lf 1117015861346893920)) (node (lf 15436792007) (lf 3195179) (lf 7896071247040891846696) (lf 138002668584992))) (node (node (node (lf 10134659209) (lf 74773770616840) (lf 10134659209) (lf 10134659209)) (lf 16711950553) (lf 11275157544) (lf 963872580879171642)) (node (node (lf 7046766601) (lf 118754235842602) (lf 7046766601) (lf 7046766601)) (lf 66527500738601) (lf 125358553464916) (lf 954875277229064268)) (node (lf 104465551376534) (lf 2023639) (lf 136347495497756) (lf 137997836435464)) (node (lf 99135754527527676485861384) (lf 3227975) (lf 8265096200508301541416) (lf 138001997414442))) (node (node (node (lf 18143888187405) (lf 90166933094412) (lf 18143888187405) (lf 18143888187405)) (lf 53332690034775) (lf 105565196386356) (lf 963875879145504832)) (node (node (lf 24741897609229) (lf 972891875701358672) (lf 24741897609229) (lf 24741897609229)) (lf 62129856929895) (lf 136354475212896) (lf 963886875604074580)) (node (lf 1564735) (lf 3252619) (lf 1080980466318344220) (lf 138004682096652)) (node (lf 7449747535) (lf 3359079) (lf 7084387488397454164012) (lf 138001460576318))))) (node (node (node (node (node (lf 155653) (lf 1130534361105285182) (lf 155653) (lf 155653)) (lf 7449862223) (lf 3408241) (lf 963864884029227052)) (node (node (lf 2080595991) (lf 96764002959372) (lf 2080595991) (lf 2080595991)) (lf 15034212566) (lf 125356405981236) (lf 918839883140268096)) (node (lf 129754184655012) (lf 69826438324271) (lf 136354743648356) (lf 1026937269984641108)) (node (lf 12886466746) (lf 3260681) (lf 125351037190172) (lf 137998775877654))) (node (node (node (lf 9740061023700435124228) (lf 1130534363252768862) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1098995421161226388) (lf 3408255) (lf 963869282075738164)) (node (node (lf 125906229502117) (lf 130849266532378) (lf 125906229502117) (lf 125906229502117)) (lf 1603336999258325028) (lf 136351925076026) (lf 9150666030031676768320)) (node (lf 62126769446957) (lf 2056437) (lf 1008898681950502940) (lf 9150666042126304673878)) (node (lf 15302557893) (lf 3244315) (lf 810740296735686696) (lf 138002668584986))) (node (node (node (lf 1812127763) (lf 8191102041038283653128) (lf 1812127763) (lf 1812127763)) (lf 66526963769431) (lf 94569274638376) (lf 864793389076840506)) (node (node (lf 57727649128487) (lf 7969786164642314584102) (lf 57727649128487) (lf 57727649128487)) (lf 66527500755045) (lf 868424) (lf 7114276936)) (node (lf 3959840787) (lf 8523817079) (lf 918839882200645660) (lf 1117019159479009382)) (node (lf 44535120453641) (lf 3375413) (lf 864783495888109608) (lf 1130507971080994852))) (node (node (node (lf 14496743560) (lf 1071931485487693832) (lf 14496743560) (lf 14496743560)) (lf 794715) (lf 102266124582956) (lf 1116994970223067194)) (node (node (lf 96768366002312) (lf 7674728336952530599984) (lf 96768366002312) (lf 96768366002312)) (lf 66527500509225) (lf 125358687682646) (lf 954875279644983372)) (node (lf 4362510377) (lf 136905708437720) (lf 1026932871938015260) (lf 1130517864806744072)) (node (lf 12175328519692063703115) (lf 3195211) (lf 963862686348263464) (lf 16845176874)))) (node (node (node (node (lf 548883) (lf 138001997692998) (lf 548883) (lf 548883)) (lf 101553310987325458780586000) (lf 3252619) (lf 1026915280154820652)) (node (node (lf 6375596055) (lf 130849266532364) (lf 6375596055) (lf 6375596055)) (lf 53332689952801) (lf 136351522422836) (lf 8265096213702441074752)) (node (lf 3288719399) (lf 1958118) (lf 136354877866086) (lf 9150593983432754987092)) (node (lf 35738356162593) (lf 3244301) (lf 8456454172) (lf 1130512368188047382))) (node (node (node (lf 42334217805837) (lf 666607513386516488) (lf 42334217805837) (lf 42334217805837)) (lf 122610110881991) (lf 12482723868) (lf 7822338320538517733428)) (node (node (lf 125356406571173) (lf 936856480001851424) (lf 125356406571173) (lf 125356406571173)) (lf 1099008066820260004) (lf 117660629778496) (lf 963886874261880904)) (node (lf 91882494649641645491159056) (lf 2023603) (lf 954857684640038940) (lf 1117015860944044122)) (node (lf 98531217785703672605851654) (lf 3211553) (lf 7084387486198430908456) (lf 138004682096666))) (node (node (node (lf 14228553877) (lf 7305703361494888349704) (lf 14228553877) (lf 14228553877)) (lf 66526426865737) (lf 11274879016) (lf 954865381221662778)) (node (node (lf 26940786647049) (lf 972874282441244714) (lf 26940786647049) (lf 26940786647049)) (lf 62129454243881) (lf 13690945612) (lf 1035953265466703944)) (node (lf 1482805) (lf 8523800663) (lf 1008911876090232860) (lf 1117024657037197418)) (node (lf 44535120437257) (lf 3227961) (lf 1035920280117641256) (lf 1130507971215212582))) (node (node (node (lf 10404224882845128286226) (lf 91262015455244) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 794709) (lf 125355869110316) (lf 1035930175990972474)) (node (node (lf 58827831894059) (lf 1071953475720249392) (lf 58827831894059) (lf 58827831894059)) (lf 16175177933) (lf 15301640282) (lf 112158642487372)) (node (lf 171528109326376) (lf 16779215084) (lf 1117004865827602460) (lf 137998641561612)) (node (lf 44535388921869) (lf 3318163) (lf 8855464068462118993960) (lf 138000521052208)))) (node (node (node (node (lf 2483101701) (lf 138003608223818) (lf 2483101701) (lf 2483101701)) (lf 16107839692) (lf 3449251) (lf 94566456573996)) (node (node (lf 2886000675) (lf 747678904554356756) (lf 2886000675) (lf 2886000675)) (lf 15101264080) (lf 12482838586) (lf 105560230543424)) (node (lf 4228243499) (lf 1657386792662138960) (lf 136355548954736) (lf 1117009263874359380)) (node (lf 1581246) (lf 3211535) (lf 1117015860944044060) (lf 16844587034))) (node (node (node (lf 1140957193) (lf 891787497707929608) (lf 1140957193) (lf 1140957193)) (lf 9076798002144061571222) (lf 14227767324) (lf 954862083089530932)) (node (node (lf 15436415143) (lf 6494001601647080685604) (lf 15436415143) (lf 15436415143)) (lf 131407143297191) (lf 12885770304) (lf 1080980466318344264)) (node (lf 132504104607913) (lf 1859763) (lf 918833285130780700) (lf 131948912394330)) (node (lf 1884359) (lf 3227943) (lf 837761898123837480) (lf 138001460477984))) (node (node (node (lf 1252047977422446598) (lf 7674737322161552801800) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 15101272279) (lf 125355600674856) (lf 7822338323837052616762)) (node (node (lf 3288670217) (lf 1071965570347876394) (lf 3288670217) (lf 3288670217)) (lf 62129454227529) (lf 13691240524) (lf 1117019159478976584)) (node (lf 134152566636692) (lf 2040055) (lf 112155286896668) (lf 137997836189704)) (node (lf 57730333745161) (lf 3391803) (lf 918826689000734760) (lf 1130525563401519142))) (node (node (node (lf 18143888236557) (lf 6979584012) (lf 18143888236557) (lf 18143888236557)) (lf 696349) (lf 136350985551916) (lf 102263037968442)) (node (node (lf 1417261) (lf 972886378143219782) (lf 1417261) (lf 1417261)) (lf 15906480301) (lf 16643981402) (lf 1008918475173527628)) (node (lf 1414164371814563866) (lf 1720444884563509310) (lf 1008922871206674460) (lf 16844668940)) (node (lf 5436465227) (lf 3424613) (lf 92367433318440) (lf 138000521297968)))) (node (node (node (node (lf 188423) (lf 138002668781648) (lf 188423) (lf 188423)) (lf 14363033811) (lf 3219847) (lf 7822284277342989189172)) (node (node (lf 55528894341157) (lf 82470351667222) (lf 55528894341157) (lf 55528894341157)) (lf 15504023779) (lf 126456320278586) (lf 8855473088855513284672)) (node (lf 7449600047) (lf 132507124990128) (lf 92363808899100) (lf 117656200626262)) (node (lf 1613893) (lf 3162391) (lf 131948912394268) (lf 138000520839194))) (node (node (node (lf 3288473609) (lf 8191093033839028895752) (lf 3288473609) (lf 3288473609)) (lf 53332287348821) (lf 15435874332) (lf 1026919678201331764)) (node (node (lf 22542605918217) (lf 90166933143588) (lf 22542605918217) (lf 22542605918217)) (lf 1108012517094375590) (lf 14227767368) (lf 1008923970718318664)) (node (lf 131954281685164) (lf 2007269) (lf 98963160465436) (lf 8855473108646722584676)) (node (lf 44535120453701) (lf 3244331) (lf 8265006128515753967656) (lf 138003608223776))) (node (node (node (lf 14563860629) (lf 7969930263337716285448) (lf 14563860629) (lf 14563860629)) (lf 1117015867454570708) (lf 131952670539816) (lf 8265105217603160948794)) (node (node (lf 97318121824421) (lf 122052770775082) (lf 97318121824421) (lf 97318121824421)) (lf 57731139051561) (lf 131955623329876) (lf 8265096220299510841420)) (node (lf 135252682358950) (lf 2039929) (lf 954875276826345500) (lf 1130500272620437512)) (node (lf 58829979623499) (lf 3293511) (lf 8486457129393218813992) (lf 16844931114))) (node (node (node (lf 2214846491) (lf 4966400012) (lf 2214846491) (lf 2214846491)) (lf 69825498701915) (lf 12080185396) (lf 1035933474257174592)) (node (node (lf 26941055082509) (lf 1071975465952804952) (lf 26941055082509) (lf 26941055082509)) (lf 69826572574827) (lf 15033417824) (lf 8855401042256591503444)) (node (lf 69823350956091) (lf 3318163) (lf 1117009263874179100) (lf 137998641610772)) (node (lf 5302214727) (lf 3457383) (lf 837764095804915756) (lf 1130517868430622782))))) (node (node (node (node (node (lf 286725) (lf 138001997447238) (lf 286725) (lf 286725)) (lf 1712209) (lf 3441009) (lf 7822338316140471222316)) (node (node (lf 4228112411) (lf 104460584468492) (lf 4228112411) (lf 4228112411)) (lf 1835231) (lf 126455917625396) (lf 8265060184905422045248)) (node (lf 15839133869) (lf 16108085478) (lf 15301853284) (lf 1080980466318393428)) (node (lf 1581121) (lf 3293449) (lf 126450683035676) (lf 137998775959574))) (node (node (node (lf 9740205138888510980100) (lf 666607512983797768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1761367) (lf 3473791) (lf 1035926877187407924)) (node (node (lf 98967590600869) (lf 972874282441244704) (lf 98967590600869) (lf 98967590600869)) (lf 1603338648727093284) (lf 12885491776) (lf 1080969472141819968)) (node (lf 62126769446953) (lf 2056439) (lf 1080956277062172700) (lf 1117010363788755030)) (node (lf 1630279) (lf 3277083) (lf 7822230227550390878248) (lf 138003205521434))) (node (node (node (lf 1220629) (lf 747672311913824264) (lf 1220629) (lf 1220629)) (lf 66526426882121) (lf 98967321215016) (lf 864793390150582330)) (node (node (lf 2751782921) (lf 792724800862027814) (lf 2751782921) (lf 2751782921)) (lf 57731273498697) (lf 16107044936) (lf 131948912263240)) (node (lf 1482931) (lf 8121147495) (lf 954868679756480540) (lf 126452293779558)) (node (lf 57730333745223) (lf 3391797) (lf 954855485617012776) (lf 137999715991588))) (node (node (node (lf 14496727176) (lf 747678904554258444) (lf 14496727176) (lf 14496727176)) (lf 745557) (lf 105564659515436) (lf 102263037837370)) (node (node (lf 32438747504683) (lf 7674737344151785357360) (lf 32438747504683) (lf 32438747504683)) (lf 61030076604459) (lf 136353804124246) (lf 963882476483821644)) (node (lf 8120705077) (lf 16712106200) (lf 1035940071326973980) (lf 1130525561388253192)) (node (lf 12175328519692063694914) (lf 3178833) (lf 1008898681950912552) (lf 138004682096682)))) (node (node (node (node (lf 548899) (lf 1130534361642156102) (lf 548899) (lf 548899)) (lf 101553901350691461298454544) (lf 3375481) (lf 1035922479409578028)) (node (node (lf 6375858207) (lf 747678904554307604) (lf 6375858207) (lf 6375858207)) (lf 123710025179345) (lf 12080627764) (lf 963875879414054976)) (node (lf 4228259887) (lf 1974385) (lf 16107044970) (lf 1026937270387376212)) (node (lf 4362477601) (lf 3260685) (lf 1035951066443415580) (lf 137998776221718))) (node (node (node (lf 9887652997286160605188) (lf 666607513789169672) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 122610110881943) (lf 12885426204) (lf 918833286070501428)) (node (node (lf 10846892702916925472774) (lf 936857579513495584) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1892455) (lf 12885639232) (lf 116554273030216)) (node (lf 106114751766697) (lf 2056419) (lf 94564040146972) (lf 123153758814298)) (node (lf 98531217821735768226848774) (lf 3244321) (lf 7822257249148155150376) (lf 137999849668640))) (node (node (node (lf 1237015) (lf 7674638242969750470664) (lf 1237015) (lf 1237015)) (lf 66526963769417) (lf 117659019165736) (lf 963872580610621498)) (node (node (lf 57727649128485) (lf 96764002959402) (lf 57727649128485) (lf 57727649128485)) (lf 66527500755017) (lf 123158993305676) (lf 1080989262411497544)) (node (lf 1387137825643986964) (lf 7986798679) (lf 1035933474257109020) (lf 131949851967594)) (node (lf 57730333810761) (lf 3277113) (lf 1080956277062434856) (lf 137999849963558))) (node (node (node (lf 10404369013426501156891) (lf 2818785292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 794701) (lf 126455380754476) (lf 8855473085556978401338)) (node (node (lf 10994520702001000833058) (lf 972881980096708670) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 16175177901) (lf 15435874394) (lf 1008918473831350348)) (node (lf 34638576050203) (lf 69826438225983) (lf 112158642372636) (lf 16844537868)) (node (lf 13960323268) (lf 3514795) (lf 9150611973642008690728) (lf 1130517867491098672)))) (node (node (node (node (lf 1409392645) (lf 16845176906) (lf 1409392645) (lf 1409392645)) (lf 16107962577) (lf 3473785) (lf 9150666019036560490540)) (node (node (lf 1351717) (lf 81366679289876) (lf 1351717) (lf 1351717)) (lf 6913040483) (lf 112162668904506) (lf 105561572720704)) (node (lf 7449468971) (lf 1657386792662138928) (lf 16644030584) (lf 116556689129556)) (node (lf 12953567408) (lf 3244303) (lf 123153758814236) (lf 137999715434522))) (node (node (node (lf 2214731789) (lf 936823494652723208) (lf 2214731789) (lf 2214731789)) (lf 9076770979996205891734) (lf 737308) (lf 8265096207105371308084)) (node (node (lf 1384489) (lf 8191102056431446442020) (lf 1384489) (lf 1384489)) (lf 1108016365720846534) (lf 131954281152576) (lf 1117009263874179144)) (node (lf 105564995944616) (lf 1728691) (lf 954862082686615580) (lf 131949851967578)) (node (lf 15436792007) (lf 3260711) (lf 864783492264230952) (lf 138001997414432))) (node (node (node (lf 10256777031044682629126) (lf 7969885227341442498568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711885015) (lf 126455112319016) (lf 7896161328929044070458)) (node (node (lf 7046832169) (lf 1071971067906097194) (lf 7046832169) (lf 7046832169)) (lf 62129454227497) (lf 14227816532) (lf 136347495776328)) (node (lf 12819259543) (lf 16577781975) (lf 116553870278684) (lf 137997836304392)) (node (lf 99135754527527676485877828) (lf 3547567) (lf 7896161319033439420456) (lf 138000520839210))) (node (node (node (lf 15944730714125) (lf 90162772344844) (lf 15944730714125) (lf 15944730714125)) (lf 630813) (lf 11543756844) (lf 9150666026733141884986)) (node (node (lf 26941055131685) (lf 118754235842634) (lf 26941055131685) (lf 26941055131685)) (lf 1080994217999302828) (lf 1032282) (lf 963886874530332756)) (node (lf 16778772667) (lf 3187075) (lf 1026937269984591900) (lf 138000520839180)) (node (lf 5436465223) (lf 3457381) (lf 9150666016837537234984) (lf 1130534360165761072)))) (node (node (node (node (lf 319495) (lf 1130534362313244752) (lf 319495) (lf 319495)) (lf 119311307530437) (lf 3416479) (lf 7896071253637961613364)) (node (node (lf 99517413531813) (lf 91262015504410) (lf 99517413531813) (lf 99517413531813)) (lf 1876069) (lf 102261695397895) (lf 1080969471202246720)) (node (lf 1450033) (lf 1085498367919390896) (lf 918826688060915740) (lf 9150593984532266614870)) (node (lf 55530505183301) (lf 3227927) (lf 8456585244) (lf 138001460477978))) (node (node (node (lf 5435957257) (lf 738665112659066888) (lf 5435957257) (lf 5435957257)) (lf 48934106603593) (lf 868380) (lf 1035926877456089140)) (node (node (lf 57727112241189) (lf 7969786163542802956324) (lf 57727112241189) (lf 57727112241189)) (lf 1108016365720617126) (lf 737352) (lf 117654858416200)) (node (lf 131954281685160) (lf 2007253) (lf 954865381221548060) (lf 9150621013826612281444)) (node (lf 40136939708425) (lf 3309867) (lf 8486367057400671240232) (lf 138004682096672))) (node (node (node (lf 14563860617) (lf 936823496263729160) (lf 14563860617) (lf 14563860617)) (lf 6376087579) (lf 136350717116456) (lf 1008908577555562554)) (node (node (lf 92919941079177) (lf 7969849220534656024624) (lf 92919941079177) (lf 92919941079177)) (lf 66528037642313) (lf 136353669906516) (lf 8412670172889455689804)) (node (lf 135252682358934) (lf 8121147481) (lf 963882476215304220) (lf 1130507969201946632)) (node (lf 58829979639883) (lf 3408201) (lf 8855392010868080934952) (lf 138002668585002))) (node (node (node (lf 2214846487) (lf 118753161723916) (lf 2214846487) (lf 2214846487)) (lf 69825498701911) (lf 112162266251316) (lf 105560230395968)) (node (node (lf 1351106279510458404) (lf 1071978764487688286) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 69826572574823) (lf 126459138850916) (lf 9150548947436481200212)) (node (lf 69823216705583) (lf 3482023) (lf 116556688949276) (lf 137998641659924)) (node (lf 6375989323) (lf 3391851) (lf 864785693569187884) (lf 1130522266477199422))))) (node (node (node (node (node (lf 548869) (lf 1130517868967493702) (lf 548869) (lf 548869)) (lf 62127843418185) (lf 3457393) (lf 7896161321232462676012)) (node (node (lf 6375596059) (lf 108858631045132) (lf 6375596059) (lf 6375596059)) (lf 1827030) (lf 12080463924) (lf 7896161332227578953792)) (node (lf 15839109284) (lf 16108085478) (lf 15435907174) (lf 1117009263874228308)) (node (lf 4362592305) (lf 3178765) (lf 131948912263196) (lf 1130500273559961622))) (node (node (node (lf 79791760605864921497911300) (lf 74768535617544) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 52232641372183) (lf 11274616860) (lf 1080962874132201524)) (node (node (lf 125355869667493) (lf 972881979022753824) (lf 125355869667493) (lf 125355869667493)) (lf 125909316706469) (lf 112163071557696) (lf 954875276826345544)) (node (lf 91880723694654925561987088) (lf 2023651) (lf 1116985074618007580) (lf 1035951066443415642)) (node (lf 56630687899719) (lf 3293467) (lf 7896017203845363302440) (lf 138003608223770))) (node (node (node (lf 46732801187861) (lf 74773770354696) (lf 46732801187861) (lf 46732801187861)) (lf 53332287332425) (lf 102265856147496) (lf 9150449853951027707962)) (node (node (lf 7046766631) (lf 8191327237512327004198) (lf 7046766631) (lf 7046766631)) (lf 66528037642343) (lf 16643981384) (lf 8456454216)) (node (lf 12550840499) (lf 8121147479) (lf 963875879145439260) (lf 9150666050922397696102)) (node (lf 48933166964745) (lf 3473717) (lf 963862685005971496) (lf 137999849701414))) (node (node (node (lf 50031738724379) (lf 81366679191564) (lf 50031738724379) (lf 50031738724379)) (lf 745549) (lf 11543314476) (lf 1008908579568877626)) (node (node (lf 58827026571307) (lf 8191327243009885143088) (lf 58827026571307) (lf 58827026571307)) (lf 1630363545429098538) (lf 14362329174) (lf 1035940071327088716)) (node (lf 8120606761) (lf 2056379) (lf 112157300195356) (lf 137997836943368)) (node (lf 1679437) (lf 3359063) (lf 92366091010088) (lf 1130507971886301232)))) (node (node (node (node (lf 872488965) (lf 138002668585034) (lf 872488965) (lf 872488965)) (lf 132506252353741) (lf 3408249) (lf 1080958476085968940)) (node (node (lf 10625612834976808796176) (lf 81366679240724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15101313240) (lf 864793387331960839) (lf 8486466149786613104704)) (node (lf 7449485359) (lf 62129856913457) (lf 16643981418) (lf 1035944469642133588)) (node (lf 12953567408) (lf 3293453) (lf 123152416636956) (lf 1130525562327777302))) (node (node (node (lf 9887797121270329483268) (lf 74768938385416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 122609976533143) (lf 589852) (lf 8265060178308352278580)) (node (node (lf 88859811084653856798556166) (lf 118754235842592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 61029808136231) (lf 125357211287616) (lf 1008922871206674504)) (node (lf 132503030833321) (lf 2056403) (lf 1008900880973791260) (lf 126450951569498)) (node (lf 98531217821735768159698950) (lf 3162407) (lf 837761895707918376) (lf 16844668960))) (node (node (node (lf 1252017190627065862) (lf 7969786148149640167432) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 123709622509781) (lf 11275026472) (lf 102260621770810)) (node (node (lf 2751766537) (lf 104460584468522) (lf 2751766537) (lf 2751766537)) (lf 66527500754985) (lf 131955086458956) (lf 1117018059967332424)) (node (lf 134152566751396) (lf 16712130791) (lf 105560230330396) (lf 136347898544234)) (node (lf 48933703852041) (lf 3309881) (lf 1116985074618269736) (lf 1130517866820010022))) (node (node (node (lf 10404369013426501148690) (lf 91262015504396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 794653) (lf 11543593004) (lf 1035930177333149754)) (node (node (lf 10994736874783114616866) (lf 7969930297422576746566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906676941) (lf 868442) (lf 8855446073854818779212)) (node (lf 1414164371814629418) (lf 1720444884563640414) (lf 963886874261880860) (lf 16844587020)) (node (lf 15839396045) (lf 3375461) (lf 1035920281728499752) (lf 1130522265537675312)))) (node (node (node (node (lf 2483134469) (lf 138004682096714) (lf 2483134469) (lf 2483134469)) (lf 1728595) (lf 3506553) (lf 837768493851426868)) (node (node (lf 29140078370853) (lf 1071938082556870676) (lf 29140078370853) (lf 29140078370853)) (lf 7181475939) (lf 12482986042) (lf 1026926275271098432)) (node (lf 4228243495) (lf 1657386792259289136) (lf 810740295393411100) (lf 117654858448982)) (node (lf 1581232) (lf 3260687) (lf 125351439925276) (lf 137999849668634))) (node (node (node (lf 3288473613) (lf 6125057697579801018376) (lf 3288473613) (lf 3288473613)) (lf 9076798001593970114710) (lf 15033171996) (lf 8486466143189543338036)) (node (node (lf 26940786663461) (lf 747687705076613156) (lf 26940786663461) (lf 26940786663461)) (lf 1108016365720846502) (lf 136352327729216) (lf 116556688949320)) (node (lf 1080969475564863656) (lf 9224480056518695862450) (lf 98962086723612) (lf 136347898544218)) (node (lf 15436792007) (lf 3309863) (lf 7822284270745919422504) (lf 16844931104))) (node (node (node (lf 1761431) (lf 891787499989942280) (lf 1761431) (lf 1761431)) (lf 15101272277) (lf 92366090600455) (lf 954865381624414266)) (node (node (lf 57727649128457) (lf 999917870841004074) (lf 57727649128457) (lf 57727649128457)) (lf 66527500738633) (lf 123159530176596) (lf 1117024657037197384)) (node (lf 12819161239) (lf 2023655) (lf 117653516124188) (lf 137997836353544)) (node (lf 99135754491495030974873608) (lf 3162439) (lf 954855486019764264) (lf 138001460477994))) (node (node (node (lf 1946378261) (lf 972867685371379724) (lf 1946378261) (lf 1946378261)) (lf 1826911) (lf 102266661453876) (lf 954868679756546112)) (node (node (lf 26941055131661) (lf 122052770775114) (lf 26941055131661) (lf 26941055131661)) (lf 1957999) (lf 125359358771296) (lf 8265105231896812109908)) (node (lf 16778748082) (lf 3219847) (lf 116555346771996) (lf 16844931084)) (node (lf 6376005711) (lf 3539301) (lf 1080956278002286632) (lf 1130512370872401982)))) (node (node (node (node (lf 581639) (lf 1130534362850115672) (lf 581639) (lf 581639)) (lf 1098997070630109380) (lf 3359103) (lf 8486367063997741006900)) (node (node (lf 125905692598437) (lf 2818834458) (lf 125905692598437) (lf 125905692598437)) (lf 1603338648727339076) (lf 12483117114) (lf 1116998268758081600)) (node (lf 35737416605737) (lf 132506990543024) (lf 954855485616750620) (lf 1035945570495938646)) (node (lf 55531042054213) (lf 3293463) (lf 9150359772062875484200) (lf 138001997414426))) (node (node (node (lf 3288604689) (lf 6494001586253917896712) (lf 3288604689) (lf 3288604689)) (lf 66526426882133) (lf 16107044892) (lf 1116991671688314932)) (node (node (lf 3288670247) (lf 792723701350400036) (lf 3288670247) (lf 3288670247)) (lf 9076870067985174806694) (lf 15033172040) (lf 1117010363385823304)) (node (lf 1466419) (lf 2007221) (lf 102260621656092) (lf 125352782151780)) (node (lf 48933703852103) (lf 3522861) (lf 864783494545932328) (lf 137999715483684))) (node (node (node (lf 10067542152) (lf 8191327221019652587528) (lf 10067542152) (lf 10067542152)) (lf 6107521051) (lf 11275321384) (lf 102261695660090)) (node (node (lf 97318121824393) (lf 855780693203468336) (lf 97318121824393) (lf 97318121824393)) (lf 66528037642281) (lf 14362034262) (lf 954875278302806092)) (node (lf 135251876954262) (lf 1693419988264484952) (lf 112156226453532) (lf 1130512367248523272)) (node (lf 58829979607107) (lf 3457353) (lf 9150539916047970631720) (lf 138003205521450))) (node (node (node (lf 4228128799) (lf 6979665932) (lf 4228128799) (lf 4228128799)) (lf 69825364451415) (lf 116560312827956) (lf 1080969471201968192)) (node (lf 130304007577765) (lf 69826438324327) (lf 15301689444) (lf 963886876946251860)) (node (lf 69823216705567) (lf 3178761) (lf 117653784674332) (lf 1130534358286712852)) (node (lf 7449731147) (lf 3285391) (lf 9150449846254446313516) (lf 1130525565012131902))))))
set_option maxRecDepth 524288 in
private def p12966 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xacc1dd45f98fb607fc3f245e78776179a2f8c3770f1d17a618482b3063220240fb88068bcf1f5c08a88028027006405a80db00261f122f1c0110f7e1eaa0f2c2e503c90eee08983ba8b7f044c3d745b1844a1276021805087030a2c1c041df85ca097c32f40f1822605b4005800d00de077c078437981ae072400c837886f70dec40681fb102d115e0c5816d0bf110761de810d0fad0e7e0188129072210641e0839f0fae03d43e143d38f32024c1e9441183fa1e82203c16d0cb90fae172865e87a7248405743d185ca1f5a1e7c40b073a0dda009c01300450f26112828905050f0e156830a877b044c08487e685670acc18543bb82361f921dbc369061a0c6c15987d90fd21ed43fb811300760e7e0c5812a87370a2c106438580320e141f583b7015a00240028924870b00641c2839f0ef1080e101840687330a2c018891701210e3e1f583bc87171eac0b687e4870300c4106890b07210dce3ea816d0fcd0d8e1e4808e84ab0e041c5414382da03b203ec41d07a5013e00c803900fa023c027869d0759004600880b50052050c3aa4171844a0a0c3d3414382861ea20a7c3bd07d60e3a0a1c0d90021050618c830881df104c208401186ce00442d885f3028205e40bd80ee82831e4c0a080110bce17cc3c080570bc609fc14387a682831e741b38141030a060a0a0c07d0022053c211841d07a60d9c00885b108ae05c40a181410735053e2f385f3029e17c442d827704f609fc2f485e304a60a3a0a7c5f306460c941b1825504b2178c02c85e881df064c2df40e1828205c2008c0e100220da4082846e81cb0cc4192815a81c3004407280e106460c940a7812d0266183c3cc80ef01620d843d4860d058e1842077c797022203bc15682fd060a00020a7c011123e0382072c0e106ce184c096818281c303841918331065a0c941b4879d01ca04bc0a7817b0e9a056c06d80b10f520aac3a282c10e7d053e072812d025e0cc4192814f02e702c40ad414f860a19bc3d540e58f3a03841918331065a0c941b4861302f617f4099860f02b6036c05887a905561834160860a81c30d9c2fd812d0c8a247c0b9401181c20d9c008849d0f3203943cb8111012603c41cc83ba81cb0c8c198832d06d20d9c06d8795029e0aac072861682e70c8c198832506ce056c06d814f06c2185c0b2867081cb026c33440e1802200541b3879d0f3606440c3864480231e6400880f90ed901661a5827d06e500460b9879901ca01641e8842107860d9c3ca863b0306055c3cb801d12360edc1f58385002a03843c9875500720f3c01181410022053231dc331064a057c06d801482e705cc3ce453b8ff207fc401405980b205ce0bc817302f614ec19883250c76036c0ad463b86460cc4192819102b602c434c83610f521a7c166867c8a770c8c198832d064a0da43ca814f02b602c41b087a9055614ec31d863d058618fa29dc09b03261a5a0b9c17302f20cc4192815b01b61e6c0c881870d4105ce1918331065a0da43ca88530c82026c155873e80b305c40b9814101ca24643ce875506460cc402c81510d3614ea491c0f50f290166198832506ce060c0cb80df00b2057a48cc79d06ce060c1e7c019030a065c3c9803902d60f3c1e683eb07fe0e141da80231236004c3cb80db0f291efe3cc82e50f411df648487548ef70c7c18447718086006a3b5c32d064a0aec185469b8d361dc43b580710ed91dc603c80730ef51a6e3be879300ea1dba1f7c3ef0f0201ec3c143db8d360f6c3b9469b81f603dc3df43c9875a0e0620583808037006c02ac03107920152337c6990d360bf435043ef80fa020c3c943db81ea1dc21d8c7cd055e2012094c91902510ebe47f83ee81df0074049892301de0ec420d83b887570d9c33782fb0cd50dee0ff820110090dd61d783b706ea0dec1bf83db07550de60188391072a0dd41bc837f07b20eae1d58026924f00c40d5839508160f62491c093015d247611782868f2307fc3f5477f803600ec069803107220e541ba837906fe0e743bcc0230006013a352c3c900611a76205839c8d371a9434e82ff0d3510a60c687b487930e7420583948757001c0d5439b82d6013c1e4841907350e961ff83a487330de41d9891a87130e6401843778086013a00ac3671229000621487bd0ef203cc1b38183030a000403987aa800300d448e808f07520eac1ba837707360e24016800100060054007804f0efe1da402c8790885710641eb44298f7a249c214439992460e62214c7e508520d9c21e80e90855245e48b83a8924f1eac0398778924b013c011839b08320dfa214c7bd0ef21eac0398428924702b41bd83b687fb10741fe4921876e00c41bd8398923f0d9c0c1491d80f61eaa48dc0930159049e093891980620f0448bc4190721101e0fe881686fb0df42034915832e060a480c34306e224041af491386160c6a488c05702bd216e1a18372878b10741e24857867e05140a8435186a20ce412a836290ab0ce41a7836087cf10841f3441f86de0c4c20f84210801214e19f814e838b071442d81c110a907160df885d038a214a0e6c3af08320f020bbc36702ed06fe0e681bf10ad0d9619c8364921f0384014490d87ae242e20c83e492131d841308764920f103c1f8c41d07e12416179836a92070cd419480b102bd240620688ff8842107a0eac1a703a9) (ReplayFast.packedGroup 6 0x5f20fbc5bf0f6505f61b3865d0e5a1ca4075817d0fad024e198832501ca057c0498069021e1dac48e81f6821f000410181ff06f624744094069840a01a4087409381ca001c04983890f9e05043e6800109de0b943e3438981ca0c94198815f000e0cb41e88001073201ec1c48287045e1ed415f82af09d90e66072800707a20e6400043d186ce0f440c1409381ca001c10280690522024c3d687d3080f0a2c274409387120d9c0c18179000e024c32083d1861204cc062844e815b00640564399803204640188391072a1064205837f076602b60628023000a02b2049c119003200c41ca840b07660f441b38183030a0e6404987e087a30064062891b0f5d0e6600c811907310e2604386668633044448d425d8f5e08b6145809084171fe41e884ee83ef0c2418c881903fa203a036c0f100da09d40f041e985f60f9410641e388360f8a012c06f00060092087c1f703e6204a041c2e503d2078a02ac16d0c9d01461028291000e0d9c41187bd0fca0a2c20340078b620d9c04189150106082c00380510fee1f9c159841d0a760152041c20b0106001c12e8285050e00840878157045a0a34031422d8cde201a087c11d000e082c041860d00a214ec087420b84ba0a1c19883251221020e028825d050e0a140038083011e19040fc8205044a082c0ab865104570a4c11587d90f1604543b8420b80a209741438285000e020c047864103f2043e1dd8054811f0c9419782b30fee055c12982348107081412e8069850a0a1c1988325052608b40af4055800e0974143822500a200643fb891d0f12010c041805480270da43bd400784ba0a1c112828500a200640098069011e0e24320801504021f9c10587b3021e071c03d803107220e5420c840b06fe0f64012800703510e260d2825d050a0a1c028832506d20cbc184830b07ae0ab418f828d0ca208d41c487e7077a200431e87f887630664407420b8ff60a343fe4013834a0974142828700a20064192832f011e01a4105864106f60f5c08a86510062004c3fc83b1101d194603d83ef02ae1eca009c199044a00641c883950832102c1bf83d9035206bc0e482ad002602ca1ebc285050e0c9419787dd0fae0ec614681570469082e184831904a60a4a034c08f04ba0a141448287044a014400c81f503860eac32080690ff21f6c08a87b702ae01ec3b8878c80d3014400c825d050e0894142828903860eac32081f506ce06640d483d707b2106420583e5072a082c0f581db076200c40348650876304543b943ab83ea0c24185830d07470ab4339408f80a206943b586410402023c334801904ba0eac1ec840b072a00c4034807b07461eba1d5c201034a0a1c112828500320eac0cc83b10e8a06b2334c11502321f1a1d5c201050e08941428019035206bc0e382af0d39023e02881a50ed619043348699003209741438225050a0a2402881a50ed619040e186690cda0804192832d057e06b41d583d700d2019c20c80310752023a34cc1a507610eae10083ab0ce706b4486820c8cdb08040d2839508160f641d881ac8cd3070c02881a50ed619041008325065a0afc12e828505120a1c1128019033206a41eb83d90832102c1d483e5072a083410581db0c7601a40338031011f0464047463b861a0d9c33982fd06ce0eac336405180a216c601c80330edd0e8e0d2832d064a0d9c3b582bf0f6e1ef43d682e50cd1014634c816d010a097400c85b1050e089431d873f100a24743c6804300a20e7420583a300d61dde3db80730eed1cfe34c85b102da0d9c0ee849e8c7705b40d281fb03ea0dec31d880e8b631a64089808504ba0064018839508160e7439f825f100a24742d8878c876f0a1414482b306120c2c3a687e91016035c1db474d823a18341598309061a08340e8880a8e7f1a640898085003200c41ca840b07b20e4c20d816d04ba097c1438285044a1d1439f81a88e8b071c0e18811051a203a39fc3a1001609a403546a180320a1c1428225035206bc0e382ad06162074146881e8d33097433885f90d32046c042825d003200c41ca840b07b20e743ed867d0fb224742d887848cfb066400c8287050a08940d481c7038619f22d8c5b1050d1a7e00c80530f0d1a763e8828d0f9d1a6612e86710fc91a5e14682848ce3021400c8285051219c415983090fb21a7418686970fc60f5c1ec81c90832102c1f28395041a00c4086860a8ce3021433881170d321a7448e87c70faa1e1406083848d3b1f640fd87da822f043408b87c88d33021400c8031072a102c1ec86970fb20a1c1128085123a1dc43c24697850e089400c87db03320f0c0d7467d8fba0a343ef4671850e0a14196832506120c2c18c82bb0cdf08ac149466b90460454100801900620e54205839d0cd61f4c0ab85f08cd7045410080928cd30abc335409380321eec03d80928ccf01ec3dd408f86ce1f2c0c18185011e1eb2320c001100500be007802e8c7f203c1b382910f6e0a2c333463d807607ec1bc425d84ba097c40941cd818204ac0e6891a8c770c2418c87eb06d20d9c3bb810501ee118a30bc777020a184e07b84568c2307dc01e80190386083413c81ac87130cb4192830b02ae0aea049c093018a0e22306c30905661fa418c88068c171f5418c87dc8bfb05b403745fb8fb20acc2fc43bb8776044c08a87f70566200a1ddc7d70fb2)) (q (ReplayFast.packedGroup 6 0x8bc3c080890709004e00087990f3600ec00987a70822009202ac00b00021e6c3d0810d06160ab43d4863d00fe1e4a028c3bd083a1f52005c00b009f00042f1400b828200043d1800b028200041b4876d03de07ac3d0400b80021e740a080010f460004027800b007b0acc3cf400b8282002c18582ad007a044c000801100320da41b387970f421ea40f781f303b6032424a84d302fe0f4a027c14100160c24186830b055a00f40898001003207d41c4801300620e441ca841908160f941ec86110f4d010e215837e807b00043cc4013811a1e9a000c5b10001002e01e80390f7100060098000800f00640e640018016000400383670086013c028805502da197c3328301032a1ef40c5864280ab002c29d804f8086002c07282b3009e1fdc0fd87f88087002c02185f880a31e443fa404380161f5c3ed81fd0ce21f82005c001002a001c028800b0106082a005c051008600640058001083a00c41c884190782001c3f287d7083a06440c380d30d261a5417d812a80a3010c005800101ca1074028804f06160acc15687f706f22002028c30b05660ab43ec83790fc5009600c8031072a102c1d980248087021403d87b2804b030448d400b8016004e00080148017000400c87e7010a010c3fa811b00620e54205839d00261fa43f38085000e01543f8800b0fa9004e00087e7010a006402187f5023600c41c9841b07c6004c3f680070faa009400581c707561a5c3f7404380021f9c0428013008618343ea802503921fca021c0010fce02140038019022e00c41c9841b07420ee41f187eb0faa0dcc03640138002081402181f903e6004c40b404380020054102800106d2045418e8043000e00641b380510bce024c0428031072a102c1ce808f0622079433081a902da0ddc143408f822a179c00c8007040a00041b4831d00a2024c04280310726106c1f183b907420e4420c837f06ce023a049c6410fae0c44049408f902e1f941c580f1011e198410381e083cb0c441b6873480a308140008369022a0c74003805080ab0a1c11782250d3d010e0008015040a00041b48115063a070c003801900a2015404280870c820a1c14283110086089414483a280870c440214115840a00040094025803200041de80310726106c1d0839108320dfc00383730049024e3fc82e50e65023e003801906ce01bc33080030012009c09080ec80a30d9c1b987f50cbe199417d866080871cd439982ff0e61002e3f3801b0fe90006003811d0126000400580430bf61834027864109ea0c04277404f800e020a021c00b034a07ec407814106f5002e0fa81f903e6205c15988048003024c10180510126047400383670016010c0c1818502ae1834000804f09de0b943bb84348087002c0288093023a001c00c860d077600c41ca840b073a082c1e7804301070d9c1db40438fca1f5c1b684f480370d9c0b6836d0cc9002e0288093000e0694005817902ae078c000808f0086020c1e8828707ae089408a801a83c70d9c0c18309028204cc1cc881a81070694192832f04ee08dc041408f8016024c0ab800700321e1408a878d006207940f183928107010c11387170e360c0c00d400b80a2001c00c808f0bce00c41c983950836102c1f183d90702020c00583ab050a07fc3a2819903ca1a82041c01900a2023c2f38031000e0d9c1db8082811f047400c83090616050430582ad0ff60ec440d81130392249a041c39707fe0fa41c9841b07c6001c3f2836d05021f6c0cc826d03c101460498203040a024c028817902ae020c0f4808f000208b41438285044a08aa116c0190fc2097408a86a4811f0acc4048287011e0a120f4c08300a2024c1b38157030606140bc8205000e09dc11682910c820acc20387b4810701440038019038613b404183eb000219ac08a828500620a241c884190d8607a436343eb86ce060c1848389026620841ccc0d9089d020e02884ed034a024c1b38157030606140bc8205000e0c941978277045a0a4411b864107320c2409884ef01d211a2028c093000e006402a83bb00620e441ca841908160f041f2839d00a2020c1e7820b841619021e7c00706ce06a41438377076f05b424b4377844a00643ec822f093a1e120d4c3670fc2208c0b683eb1025020e15983b71011014600c809300aa0eec018839308360f8c1c8841907ca001c0d48051010506a604982b30e9a0a2c3da4055800e00640e1837700aa179c018839308360f8c1c0800b872a102c1ec839308360f8c1d0800700320eac1438225035207fc00585fc8757001c41187e103ca204a02ac1c3071201543ff4389838600641438285044a0a241d54055800e0d9c02a87e086ef001c00c83770bce00c41c9841b07c601441c0c7d70c8207943fc4051872e0ffc1f48277000e0d9c1c4805086ef070c003801906120c341bb83810f6507ae0f584ca870309dc0be838086ef09dc0e18205000e0d9c148840700aa1eba12ec0190be108b600c825d022a00c41c883950832102c1d4839d06ee08b212ec01904ba1e141e783ac83cb06640f244ed81260d9c0ab8183030a013e3d787850086013c039877287a319ac3f0422d845a1e0a1ccc3670cca197413e865881071f5c32080830ff10e261b68665050205b414587ae8407021432841ff872a102c1ec867d0fb5021e04280870ffd05f6102828b0522) (ReplayFast.packedGroup 6 0x6600c882900ea20ba00cc07900e2209a006c09b0549001600680050031007e05b8850803b0a6c15d4009803e0072001c16d01ee00b40358003001203b2016c3a7074a0e3c1c68143000a00b2076c10901d907061a2835e837f0a5c14f41af86860d7a0c8c191023a0c52043c0870809028e17880a3020d06b61f38228815f02bc0f641ab84d6137203dc26b09a9004603d8010835306a4274827d09e906a613c827f09f50666175818a832b09d413484ca80bb01741e340e5849e03920c5c20f03dd060614b82a082ff03a40bac17502fe01cc03a889482ff05d4433807110e1008e16a82a0801f003c011417d888209a4279417590da227c03c888e82e3243c0cb416184d210da0acc21503dd054e02b8219036608d20a8c34906e1053e0a78851018a23120a7c0d5017e034c422414785ae0b443684131858e0b3416186cc82570a5c1514129862a049e1be841481db03dc016814f01d9046e1ab8336822f060400b411584b20d92089c2950541044617e837080370d4c00d410f85f60dc2085c2e9063d03c60a3817681d7015c1ac823681bf051406f40e782660c6a072c2190081037e1ac805702b9037619f836a811304cc0cb40438262065a00cc0890086006201ec2190079024e0a288528023003c039801080a3024c02840af83460bbc0f740ad86720daa049c3b500a605aa047c15906560582003c10b000d007e00f8374800300043be408d839e06fa013c0011211006600c8026804700640114089803e06aa00ec01d015d021e20983f28107102c1e5407f87aa0efa037c3ed07c101b620483fa80d310241ef405d88120fd202ac42107f1014e1ff83cc802300e400c801080a3007418c404f86760aaa020c33d044100fe19d82a8807b0cf410f4035867a088a018c33f02a1009619f815280370ce41b0401786ce05d200ac0010ec9004e000876680230d8c011400b81ca002c3d085e305661e7c0fd819900221e6c159879f003e1e743cc811300021d543c9807f007e062c00980b501ba248c09340138f3a1e4c03f82b30f3e007c3cc81130f3600fc018839508160f641c884190752062c000875506620c94059815d055a024402e81ab035e09043d2401180161e8407285e305661e7c0cc81fb0f3a1e6408981410f461ea40e08793003e01fc0208031072a102c1ec83c30355002e0728001001600443ae87f90fae004c32082e5005219043eb87e700021d741b480dd063620043e18103061e03d430740138fce1ecc01f807b00021d7402882b300261fdc00f8309061a00a405a80dd073d00460058195002201543db4011801606540728053002200a405881b2802303940058051032a014c00b801b06f605b4042832d064a00a405a80dd056a00540088369020a0d9c3fa87bd07b6115a00dc1950faa1ebc0c587af00d21dca008c01105ca18ea00bc0e500160654029830b016200a2008c011002e1ec401b876e802f00fc01a8774802b0d9c00f848f08521fa2008c031072210641c380110f621f043ba8073002e03e4016401187b604a2005c0e50002006c0728001001600943b0400b81ca002c012800106ce1da401e875880170394000801b01ca002c18582ad06120c341598141010a00443ed880f002a201440a8113003e07d40e0803107220e5420c840b07ca0f6410683c90359004604280e506160ab415981410022009606f8028802300043ac80110ec61d7c3b3811303e6007c0cc81c1124d002e07280010016006e3ae80df0049002e072836700161edc40987db02da006c40b836d03260624324401b80021d8440987b7064a0d9c197814105660a44407863f0516197413f865b0462017411b400b8016064c00d87bb0fc205b40c4806c80370984027816d003601b40c487bc809f1f943d7836d03121a52005c08701ca0c8c19283670282013c15980830112023406f8193026a04f4079830d06c201bc00580410f5e1eec0b682610cc6190c0b485ae80df0d9c3dc88190fba09840b681890c85002e018839508160f641c9841b07720e841c8841907ca0c8c192836106ce002c3dd87e1104220240b680f10382062432381ab059e16aa005c26100de1ebc3ec800b0fc501be0b68143001201ba046c11303ee1f843ee826102f902260fd85e881070a441b3801f0fb2202440387b502da0a2c24c404f80021d640b6804e80db0d9c321864504c20b94411406980e6097c2a4405386d20414000875900a61d6a02ac7db0fd60da41b3861680a700041b387570c261d4a027c29100020d9c3be87650ec61d5c145865c807b05b40ef4025800200a43ae4015901e01043db401180021d5c0208762801707041cd4001801600040ab83ef00210006008800106620c940af879301021e9c48e876b009d00462d8801506ce002c0c180010022013c3cc810901d6039c3cd83090262118a00ac00b002a055c00087a1009e1e04012879b0efe07ec01e402580160d9c0c18185000200640a087930f4607cc0188391072a106420583a9073a02440298289051605c200ac5b1002a00043cb81110f310056012801500150096005800100220064198832502be1e843cb8025006201a40ee81e3021d00961c883950832102c1bf83b30159002e000800b0f39004e0fd82b30fed002e027800100aa00f402a800b022e00043cd879f0f2e00ec0608013050e))) (q (q (ReplayFast.packedGroup 6 0x45c0334195832a10ba027c0d705c60b3416e845b009e1422192c0d706460c6c16e816509110c6618c84648647012442b432188c20594232431b82ca11ea168c2d101ae0b5c16e850085a3035c26282d1098101ee18d831f033213a403d80d7034213ac16b84bc863f065421a41a98352137a18dc31b01ad0c76052823c83d705942544047808e07aa18dc4f105ba12f20bfc427088605fc22c42c58876141c0bf846c80cf11c41628067099d068617781a082eb10fc1628174863310b425984ad094e12440edc0e900cf00ac43d886d03b6019c24f4311862209cc13a826f0992066426b4311886609c41358431033210da187c26704c612e40cc84be860709bc1348195033213a20d0c1a103e10c0613284ba85d30b9c266826309950b9e133826d09d10b1e16380a885bf13ac16dc26908710b1e09780aa81af006c0be4017858e005a064c0c901ae034445942d985de0562086c2e902190b4e03a886e859f11742458163096d0b2e27b826309d50b1e0c18149829205da080c459020203a422342c588e2143407484a0804714c42a880230a310b0e345826f0a890af611881be83fb07f42bd42bb857609a4132853c857714fc139865685530aa432e826f0a7d0aa613482630a8109562c5826f0e5908be117826f04d21a42120c53304e214d2017c255005d08d6137870a839f01dc070410f82ca1202030c05700c1032e12585c68183090408740bb8592073a00fc0bb003e20f205dc0cb018202ec45f40cb916e032c4624201843201e61ac80570469013e178804e80e301e4038886a800b08040024225844a219214fc2a908e5089644680731125063e16d874082af055c0c740e785d2039a0c8c05700c5026617e811301320fc40bc84030321021e1898087053d0096024802483c30b440cf824b054a241c0f0408f8162023a111c0a101250436099823d1225026608683af013104ae17d8343032605e4087842506fa04aa080c1010885057e199832702bd027e1118224809f027c027404184ae010215cc257051d092614d80d586ae02c412e403781aa23740c688a6800700dc00141898492062439542af8292097a0e4c1c9055d08ee15c816904750ae630c81670b6903f607480fc85470a8c11f824b0cf10ade15b88cb110203e445e42b7856e03d407d887c856f21dc07b88b882df03a40b742b5866a00c2003c85f11ae239c00388c68567213447181bd11c90ac61ab82b0847705942d141e5847618740b385b881db03b40f2861a8477059411d418984fa1c620a7c057011d0366125864c81ab061c0c488a4818f053c06c80d5018e20fa158c18302b5042608485cd0da20b3c36b42af868a1c7a156c2fb083d083e107829284c3098434042ab8496099436242a98552092c11f86028553181c122860083d307a435882450df10a8e33b82450d0d0a5e14b824b047e1ae214bc6f5048a1ab2145c355056d09ee162874683a70b5c16c82d10b9904a617d8129035d073e17c81d28257073c18a405d81360174095404d809a023a0d6c1ad081909860b2862884bf0d644884241875e0602119c27b04c1078e142823280ab0154200412784be049c0f1423d85d2013a08dc33b0536046a076c16502ce16da046c23d01da0234120423d852e0a2c11e42978dee1c2c12286ae851708fc12586ba847b1b2411e871c84831bf412086b485030a6417c82e684ff0d5c058829b056d098613e868c82e70d5c0b9425f85fa0b1c189425d83620aea12cc25904de09b42b342598dda09d42c7424d86420532124c27f04f61c72123c2470e5609a42c9424784c609bc2c4423b82d2169a11bc2370a7209a431c423784c609bc29b4231920e0d7a117c54904c6152a01fc2e9007d00d60cd8045006908b6116856b04da164a116c27504de1bc2115c22b0d0a09d42a5422b84da09bc2a1422984521bcc13a8594845309b4137856c844f089c31782750a71089e136826f0a650896112826304d215ca112c70104de15c2111c27304ca09ac2c0422184ea181210fc2710acd08361398528841709f41b7420785320bfc0e9420384de18d20ffc14906ae057a0fec26b0b2507ee135853883f309d436e41f784ea18aa0fac2710ac507ce0f981f50ab609b42b941f584de09d436d41f384e209ac139856080bb01740a641d982ca0762081c12f013e040a0f5c891112e01cc43441e9847e092c35e41e582d216920f1c2c70381078616e835e83bf0bf4163890083bb0a6c1a782b4811b090c12686aa80df01bc04641d982d2145a0e9c1a70561074617d890082a308f436a410d85fa0542076c247049208ec35f4003821a000a01dc25101d9001e01d8006828f0b0c0a340998582044a017c033005d001615780048047026401141cf823a065a004c33502bd00160028008839b099413982710abd07261a6834706961d220b6c2d302d9071616982c905ba1cf2084c109058e0b7c2e541098b9e0b2c369406f80de0712046c06f10ba0234430406f821201ba0e3c16d0d9e0b7c2e4416d85c20b742f6415385820b4c16886d282631b3c09886ca828720c441a81bb106500fe14d803e8213071c0e181c911f103b61ac8152816f22a40e188aa80df01bc0e781d111e501be47781d311e1013e14d804e803f007c422406b83b201bc20b402d857a0c9c15c4019803220b441280731055) (ReplayFast.packedGroup 6 0x724016821e818b068c0f8405186460ad40a2817700220144060c12501bd0146008804f018a074c0e48093012a0a8c0f482a700a203040bd82ba818b0c8c07881450022031405882b0818b004402782bb0142031405f82a502f6077c39782690b3102fe17c8273017d03161718206816f050c05b81cb031d02fe132858a81730b1c38382690af5028608c82a0813b233c46f80f7110902662b582690dd1022e0c4815d041609e4392401384b2022c1168129045100460098081059a0042041c12905a90206191809e80e30bcc0ac401980320314038403191ea00c446c400391d2228446c88ed1132000c44440338396070c470401186460042016c02d06bd001601980c50009016e05c884280230c440084053898612e42498467085e076c25e4039807202fc062884e8073210406988c28023004c0498039012a0284008805b056a014a031c1e90e420544389405b8b3609cc3884053813209cc1274039819a024a018c2e511f500b620a806d01e90046008801382e2024a008c093005a0044027814b01ba004c0318039006204ac028c2ab060100e60ab80e2806302d40c280db00a1004e06e809d00220ad405a835b04b6064c018805b009e004c0c2814b060a00e405782f4807305ac029838301060eb4144828d063e020401c40cd832e033409c40dd814e03360cb804f01b900460088092807300e419740918bbe09cc2934011802200b60518197014204e2008c091030a03fc05a8197121e036c184802d019a08c4458888b10c600444514039801e00e443940ff82e2065c048816d014e037600980ff01b900c6018815500bd06ee42481bb1095024608a809e807300e404842f585ea0372197c859108e0b94431431f91fa236c17288f6858f09cc132858881331c3c38680990e29093e2cb859d01321662103c70504d215e207ac19501ea0c7c163832d049e081c134856c865b1b94134855c863f099c13a858b0afe081c2c242c7858e159206bc0d7063d093e37586a9040e1b9a112c24f044a156a17cc57d04d21c22110c2210a550b4e17c827505a503d61a380f504d2099c2ae431386261a0c134854286570cac29b82650a690cae13982690c650ca629082650a3d0a862a282690d11074e0e982a0864f16341348726864b148c13485e4827b0d141a3868e820b04f4082411984e6046205ec2ed017a0412189c27504ce1522187c30f04960914318430f8c4608fc31043038c96091432a428186b615bc122828086031bec12286b285f314cc1338536823309942a440fd841203f2002c119000902ee1a680ba85a709a431642b585a6022415a42d7833e067432942d3828a02c412f802d861200b2095c04f02560a9a15ac35701620514092815a854f0a9c360823f0d6d04ae09581e8854f091412586fe84ab095413182690b29010602482b50081014646c805111910a960bd81d084831a1c1398546844b09a436c41f7848209cc0fb421f844a087c2bb422584e609d436f41f9854e0a92038c22500e20b4c44e41f583ea07e42ba42d585aa15f4138856c85ab09cc13a86e283eb09cc0fa425d85ae09cc16a407b84ba01ec2ec42e384e609942c342a784e609c42b4425d84e609ac291421d86760a9c10e4203853609720fdc1fb040614d216bc5d104ea147a16ac2710a390b361298190858f09a413a86e685870594113421d843a0cda0dec1bd0cf50b060b2863685431c0c1348574853300a4031424f84ea099c2b8402d836200b20fdc27303f5074e13982650b0506060c081d2807b093c01e42818aaa156411f855683a70a8435341c7850219fa0c0c27304e2154a070c17901c101fe03f8180837b0594312407f80fe0fda04cc2c1013102ee14c80ba819f033c06288b4831f06f445640ad85e202b207ec2f9062501fe03f80fc82db05b40e981c70d9a0b8c2f5416d82da1b5c0c785f482db05b40e382d50b9d04960788182823f047c0928614854b15e40e682750dc1048e2fa859f02461702140c1650c4d022e140856904de1bba040c0810116226a150c27504e21552118c235046101d60148190800701d4001400f8066003a140c26d04ea164213dc2c304e609ac2a5420b83121cda042c34b0415000e04280028403094410041c986b60d0c0e4410385e2040a004c329001106b60d6835e836b06d4479424d84ae0a4a11ac2350e8e0bfc3a5423585f60bf43a142318e921d4417c874e810f0bf404341fd81360fc41e2824d05410716074828082bb062439c40cd819a07140ae82d7059a1cea0aec1c50e820a740e2827a828f051c16b823081eb0d0c27a40d181a2220c43c80f510fd054e194833502b9021e1608295010d04b60968196828f0b5c152413183fa09cc11a40fb86660c9c0ad40d181a2233407c88be81a303ec07b88ba819b04c40a381530dad03264828212818717840bd85ac817b0b1c083407b84d609bc28f401f803e02f4064807b003e02f40648838817b007c06680d1017a20fa03dc0c3106d019e0b28444809f019c027807b03420c4216ec183029d01ee02780d700f50b6e23e8165094d07ae0f5847e81af0c0c133843080cf035c03382d7009e0c3c03d42d18906035c0b3845280cf0b6c03d404f85a2019c02784db04ca01ea033c04f00f6035c16e8300809f013c0d08194809f0c940d0807b01ae0b7402784b5087e)) (q (ReplayFast.packedGroup 6 0x42c0108053012a066c10281d707ba0f1403e814d090e11dc0b7846080c7018c03cc00d05bd01b601180b110aa0d5c027805104fe0bdc0368057029e240c0bc80ff03c608e405c8901017d01b602880638492008a028c00d0595008e0318023022e01b4031812d00360c2c08480e7009605d403b8051058a126a028c28700a208e4147405180a202bc05f8205024d01de025830b0916145426e8235008e1102036c063025a003427e80ab08d613040d9806d034e008c271406d809e234444380f91181018e031830b01ce015416c81f280c7006c00684fd0a06018c00684f701fe09ac26c4063801a13dc02784e30486070420688ff0a0a021417f84fe80b706cc075401f842a0c1c05980a5003e04e422c845508b6117c228844b02020bfc10488d4803f04e4052801e80ab0684174402f86be103447f841506fa01b420783fd005a030c01782730a36018c2924039860a04dc06d80910462015404f805a800f0a0c01c80070b7608cc2e1407586120772035c07b0261016602c824680c703d403181870a9a090405d854e80c70c5409482fd0b31008e01d802280b71b5c30a87230e8e19d43a581a700b501761ab831d0162080a007c2c9001d016e07488d280830104067805a805f168401785f680ab0c1411888ea801b006c006817c8083033c41d403d84a6015c0d9814700f100d627c81b3040206aa011c02d0105003e07e805501750036007804f053a003405380350126008c03a81990272034201ac00d053a003c053809300b1008e221816708c1003601a800f005a008c08b804f06b601041ae800d00960184031829f061e03640cb809b023a01fa006c29d005a02ac03a804104720a3c13b8293040a0664027810900ae0864072803d007601140cd80b1011e097c0bc813f001a11c423782ad08e9003602e885b08460fc400681bf090d0176246805d0a21010614e802d015601d40cc8117009e010402580af00c205d41028197023a0c5c20280ef035e04641af4041853a00b405580750332042402b803b01620c240af828a806b00d4007802d053a02ac03a81a303da0c4410a4035801e008c07f803500d60104270406b848605842744035822e00b411b803504a9008e14e800f005a02ac027806b00ee07ac011824b00e1008e0f58321053a02ac03a819902760adc12980bd00e20d1c0cf802280ef01dc0a9803a80ef095c016832100ea066409d82b7017a0914038c31b094901ae016814a80b3034c0b38236808309bc13182430afd00d602781af081e01f41f880890552026c00681fd0226085c19a8035086e0c9c03b80e102e500d602781af081a23fc13782630afe16140588040801b0fc40fe80350019013607b823f01950106027805904fa05e402680de80470d7c20783f1057a0034243400f801e0044011800f005a01041798199020901060078011001e01041ad80988083008c020800e80470204007c00f00ea0bcc083400f853a02a40968067001e02c40a8800f016203540a4818301f5003e007803b0141003e007806b03ca01c4027823b036e09140d388f304ae0282007c00f025e0bb4489400f819a01c4027800f03ca08ec122835f081e0fc40358295034e008c043827301d9021e12b81b480d704f40b281690b51003e066807101e6013c14e80b5023e079c17980c503e207bc12b819b040a02f400781c704c2021c0de400f848a22241af800f00d502f608784aa80e301c414e80bc80e301c4095402383b2008a03dc07b02ce07ea0a9c0b102a3053c1578182829708bc0b28236828f060c0a940a186560594050414384f605940fd402f8bde00bc2d940b78656059c05b40d3864a09bc06940898112098c134852e81131824137852c80eb024c08f82e90112050c15c828704ae01d20a1c08902aa059c12e4089802602240a8810903ea02240a8810902aa04b408b804f032605e40a382390285051e0a582d503f2060404d8343035e07840a3840f033a0b5c03e81fd039e156a0aac09303ed054604980610246012a0a5c22104e2083206cc303047e036209ec5bd02ce187a095c2c30455004e0098093023d019e095816900cd04ae23c81670891047e189816505a503361a38345058204f2017c1c50be5004e00980cd023e03fc017411f819a04ac08f40cd819a07ca0a1c2130525033600980930472020c143828e8107012c0304013819a065c11e811d009e0d6c0098083019a04ae11e812384260932041c0cd047a065c08e804f043e020c0fc412180ae094c14c40cd832e014408f811d009e0d6c0098093032e014408f81330199047e01d810882330d1c273411184ba059c0fb40cd844e059c0664109850e0ae207fc21904a20d6402b81e280c3094c030402f85ce00ba07bc5c5048a175207ac1d103be1662017c32d048a0652007c02f001d038e1518165061d030e2f085b70bb6030c08885dc81b7036c09140df868e06b204cc02d016e02840b4809881bb05fc22340db823e1a8c08f81210bfd034e1318520819b0c94131826d0ba502de194826904e6175a04fc2e1021100ce019818d016d00b600d802c80670acc01981ba805b00b405c802d0082091a04cc09904ea099c2c4402d844600b2028c1cd044900b615a832300a200b4175818b013d00b619180cd009e00b2066c011018100b601682970302092c1348280805b) (ReplayFast.packedGroup 5 0xc1b3800b0306004400183670016060c00083510025000600183670016060c143801d000204240cb82910096050434d85e30052009c21a400180060d9c0058183003a00a41438015000206a2001c009001e0304004802d001e001408a800d002e051400180070436046a003c003001200b4007800d000a045400b80a3024a0514059815b0682001c0cc80d6800f00b405981b1005204d4078804f0072031c026802e8007003c004802d001a001408a8017014604d409280f1009e01240d082570632014c001800702d209142264007809e1454251847302f60272002c009028a0014006802d001e001c00b811b06ae06c410d8009005a00a400780a3026a03c40a280250092068403282110632014c10e8032800f2154002c009001e04940a2802d001a02cc0ad8353005a005c0518135061606e40598125009e00a400c808d04b6001401b830d000d00660168017014603c402481a101ba006418c81690881005e22984af02d2140a007c01100130024007801706a200ac0a981490079005e1a8802b00ae005c05881ff05b9005e01d814306a200d2007c009001e0454015800d004609240068009001e045401180170172013c07180cd00e202f40f5835f082a01a413882db05de02bc0f882050336075424281650961005e08a800d0046068408f817c801f00240078017003600aa00bc00d0036008c081805d0036005c185808d009e096c01888a1111210f403988ae802f003400d80550045003e004800d001e008401581b100ea002400b800d0012003c0108029003e0bc4082402b80ce0b3a010c48308a6058c257400f801e0d5c0588203001a006c011400f8042006c0a1800e8047120c25781650a05008602a8050801f142c28784e50a2613e400784c68013006c0048013803a048407f806a8013007401080090046004c015804b00360c2401f811105360d5c19d80af005206c4064805f057e04e40ab403f8612012c245850f0a26110428a84dd05f6011a015c0230342048a011c0430639004e00d8013003a01aa009c0550041002600e80b30026015c0908009050a016a009c021003a045c01180430036029401f819900261344251848b0a1e11742208473005603a404b8874807f007401080b30086029401f801b00d500fe00d81a100260a1c014845d01160102011c01d0046045408480b700ed008e00e802300b10016014821504b62224464886111e623ec03780048047008400e8117005202b400f4021803a0034168401d822e013c0118357016201b4096807904fe00740d2806304a6018412f814f061206441078045027e05e40868133007e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12966 : (runProg 6 (evenMask 217) (s12966,get4 s12966 0) p12966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h69 h76 h80 h87 h91 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u78 := (R (R (R (R (R Z702 u70 70) u77 77) u80 80) u94 94) u110 110)
  have good : Claims4 f s12966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6596 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1996 7),Z3826,(R Z5248 u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z6988 u70 70),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2425,(R u69 Z4280 69),(R (R Z5597 u100 100) u127 127)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z2839,(R u69 Z4684 69),(R Z5761 u109 109)⟩,⟨(R u91 Z1580 91),Z3353,(R (R Z5029 u78 78) u109 109),(R Z6172 u77 77)⟩⟩,⟨⟨⟨Z141,(R Z6704 u116 116),Z141,Z141⟩,(R Z2185 u110 110),Z3881,(R Z5353 u100 100)⟩,⟨⟨Z905,(R (R Z7393 u77 77) u116 116),Z905,Z905⟩,(R (R Z2582 u54 54) u58 58),(R u69 Z4412 69),(R (R Z5649 u117 117) u127 127)⟩,⟨Z1195,(R u57 Z2946 57),(R (R Z4913 u78 78) u109 109),(R Z5812 u117 117)⟩,⟨Z1755,Z3443,(R Z5072 u127 127),(R (R Z6272 u77 77) u101 101)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6814,(R u7 Z343 7),(R u7 Z343 7)⟩,Z2247,(R (R u69 Z4116 69) u78 78),(R (R Z5414 u117 117) u127 127)⟩,⟨⟨Z976,(R Z7550 u116 116),Z976,Z976⟩,Z2667,(R (R u69 Z4492 69) u100 100),(R (R Z5679 u100 100) u127 127)⟩,⟨(R u57 Z1242 57),Z3018,(R Z4972 u78 78),Z5860⟩,⟨Z1824,Z3545,Z5125,Z6360⟩⟩,⟨⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z6879 u116 116),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,Z2310,(R u69 Z4192 69),(R Z5563 u109 109)⟩,⟨⟨Z1008,Z7705,Z1008,Z1008⟩,Z2685,(R u69 Z4596 69),Z5714⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z5005 u78 78),(R Z6008 u101 101)⟩,⟨(R Z1893 u5 5),Z3658,(R Z5156 u127 127),(R Z6484 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6644,(R u1 Z15 1),(R u1 Z15 1)⟩,Z2047,Z3830,(R Z5285 u109 109)⟩,⟨⟨(R u7 Z722 7),(R (R Z7032 u70 70) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2454,(R u69 Z4304 69),(R Z5609 u109 109)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R u69 Z4700 69),(R (R Z5767 u109 109) u127 127)⟩,⟨(R u28 Z1612 28),Z3373,(R (R Z5034 u78 78) u109 109),Z6200⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z6716 u70 70) u80 80),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z2212,(R (R u69 Z4056 69) u78 78),(R (R Z5362 u100 100) u127 127)⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z7461 u80 80),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,(R Z2607 u116 116),(R u69 Z4432 69),(R (R Z5655 u100 100) u109 109)⟩,⟨Z1205,(R u121 Z2956 121),(R Z4926 u78 78),(R (R Z5819 u109 109) u117 117)⟩,⟨Z1787,Z3469,Z5083,(R (R Z6288 u77 77) u116 116)⟩⟩,⟨⟨⟨(R u76 Z482 76),Z6831,(R u76 Z482 76),(R u76 Z482 76)⟩,Z2254,(R u69 Z4140 69),(R Z5520 u127 127)⟩,⟨⟨Z980,(R Z7628 u116 116),Z980,Z980⟩,Z2672,(R u69 Z4516 69),(R Z5691 u100 100)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u57 Z3029 57),(R (R Z4983 u78 78) u109 109),(R Z5868 u127 127)⟩,⟨Z1828,Z3581,(R Z5132 u100 100),Z6408⟩⟩,⟨⟨⟨Z615,(R Z6900 u70 70),Z615,Z615⟩,(R u62 (R u46 Z2358 46) 62),(R (R u69 Z4224 69) u109 109),(R Z5573 u117 117)⟩,⟨⟨Z1032,(R Z7728 u116 116),Z1032,Z1032⟩,(R u126 Z2809 126),(R (R u69 Z4624 69) u109 109),(R Z5730 u109 109)⟩,⟨(R u28 Z1412 28),(R u126 Z3197 126),(R Z5009 u78 78),Z6028⟩,⟨(R u46 Z1926 46),Z3754,(R Z5174 u117 117),Z6508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6660 u101 101),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3860,(R Z5308 u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z7067 u77 77),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R (R Z2504 u80 80) u110 110) u128 128),(R u69 Z4372 69),(R Z5625 u109 109)⟩,⟨(R u7 Z1141 7),Z2888,(R (R (R u69 Z4720 69) u117 117) u127 127),(R Z5783 u117 117)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z3382,(R Z5039 u78 78),Z6232⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z6785 u80 80),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z2236,(R (R u69 Z4080 69) u78 78),Z5373⟩,⟨⟨(R u91 Z952 91),(R (R Z7488 u80 80) u116 116),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2634,(R u69 Z4452 69),(R (R Z5668 u100 100) u117 117)⟩,⟨Z1223,(R u121 Z2960 121),(R Z4939 u78 78),(R Z5829 u109 109)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3500,(R Z5111 u117 117),(R Z6308 u80 80)⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z6837 u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u76 Z2272 76),(R u69 Z4164 69),(R (R Z5528 u100 100) u117 117)⟩,⟨⟨Z986,(R (R Z7671 u85 85) u116 116),Z986,Z986⟩,Z2677,(R u69 Z4548 69),(R Z5699 u100 100)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u121 Z3047 121),(R Z4988 u78 78),(R Z5872 u127 127)⟩,⟨Z1837,Z3589,Z5138,Z6436⟩⟩,⟨⟨⟨Z653,(R (R (R Z6934 u70 70) u80 80) u85 85),Z653,Z653⟩,(R u62 (R u46 Z2365 46) 62),(R u69 Z4244 69),(R Z5582 u117 117)⟩,⟨⟨(R Z1049 u5 5),(R Z7825 u116 116),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u126 Z2816 126),(R (R u69 Z4640 69) u109 109),Z5736⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z3233 u61 61) u64 64),(R (R Z5013 u78 78) u109 109),(R Z6048 u70 70)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u110 110),Z3776,(R Z5188 u117 117),Z6524⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6680,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z2112 121),Z3866,(R Z5340 u100 100)⟩,⟨⟨Z879,(R Z7168 u116 116),Z879,Z879⟩,(R u57 Z2518 57),Z4393,(R Z5643 u117 117)⟩,⟨(R u7 Z1148 7),Z2914,(R Z4908 u78 78),(R Z5794 u109 109)⟩,⟨(R u1 Z1672 1),Z3388,(R (R Z5047 u78 78) u117 117),(R (R Z6248 u77 77) u85 85)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6795,(R u7 Z339 7),(R u7 Z339 7)⟩,Z2242,(R (R u69 Z4100 69) u78 78),(R Z5390 u109 109)⟩,⟨⟨(R u28 Z972 28),(R Z7508 u85 85),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2662 u116 116),(R (R u69 Z4472 69) u100 100),(R (R Z5672 u100 100) u109 109)⟩,⟨(R (R Z1231 u72 72) u87 87),(R u126 (R u121 Z2992 121) 126),(R Z4945 u78 78),(R Z5852 u127 127)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3519,Z5118,(R Z6332 u80 80)⟩⟩,⟨⟨⟨(R u76 Z574 76),(R (R Z6872 u101 101) u116 116),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u76 Z2287 76),(R (R u69 Z4176 69) u117 117),(R Z5551 u109 109)⟩,⟨⟨(R u28 Z990 28),(R (R Z7683 u85 85) u116 116),(R u28 Z990 28),(R u28 Z990 28)⟩,Z2681,(R u69 Z4568 69),(R Z5709 u109 109)⟩,⟨(R (R u91 Z1388 91) u92 92),(R u121 (R u91 Z3060 91) 121),(R (R Z5000 u78 78) u100 100),(R Z5984 u85 85)⟩,⟨Z1844,Z3645,Z5150,(R Z6468 u85 85)⟩⟩,⟨⟨⟨Z663,(R (R Z6957 u70 70) u116 116),Z663,Z663⟩,Z2402,(R u69 Z4264 69),(R Z5589 u100 100)⟩,⟨⟨Z1082,(R Z7844 u116 116),Z1082,Z1082⟩,Z2826,(R u69 Z4668 69),(R Z5757 u117 117)⟩,⟨Z1553,Z3322,(R Z5018 u78 78),(R Z6100 u70 70)⟩,⟨(R u7 Z1987 7),Z3784,Z5222,(R Z6580 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6600,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1997 7),Z3827,(R Z5249 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z6990 u70 70) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),(R u69 Z4292 69),(R Z5600 u109 109)⟩,⟨(R (R Z1124 u85 85) u94 94),Z2840,(R u69 Z4688 69),(R Z5762 u109 109)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z3355,(R (R Z5030 u78 78) u109 109),(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6708,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z2187 u110 110),Z3882,(R Z5354 u100 100)⟩,⟨⟨Z908,(R (R Z7397 u77 77) u116 116),Z908,Z908⟩,(R (R Z2585 u54 54) u58 58),(R u69 Z4416 69),Z5650⟩,⟨Z1197,(R u121 Z2950 121),(R Z4914 u78 78),Z5814⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z3445,(R Z5076 u100 100),(R Z6276 u77 77)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6815,(R u1 Z398 1),(R u1 Z398 1)⟩,Z2248,(R u69 Z4124 69),(R Z5513 u109 109)⟩,⟨⟨Z977,Z7584,Z977,Z977⟩,Z2668,(R (R (R u69 Z4500 69) u100 100) u117 117),(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨(R u57 Z1254 57),(R u57 Z3019 57),(R Z4980 u78 78),(R Z5864 u117 117)⟩,⟨Z1825,Z3563,(R Z5126 u127 127),Z6368⟩⟩,⟨⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z6883 u116 116),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,(R u62 (R u46 Z2351 46) 62),(R u69 Z4200 69),(R Z5564 u109 109)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z7707,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2686,(R u69 Z4600 69),(R Z5716 u127 127)⟩,⟨(R u28 Z1405 28),(R (R Z3120 u92 92) u128 128),(R Z5006 u78 78),Z6012⟩,⟨(R Z1895 u5 5),Z3663,(R Z5161 u117 117),(R (R Z6488 u85 85) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6648 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,Z2052,Z3854,(R Z5299 u117 117)⟩,⟨⟨(R u7 Z723 7),(R (R Z7036 u70 70) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2463,(R u69 Z4308 69),Z5610⟩,⟨(R u7 Z1135 7),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R u69 Z4704 69),Z5772⟩,⟨Z1614,Z3375,(R (R (R Z5035 u78 78) u109 109) u127 127),Z6208⟩⟩,⟨⟨⟨Z267,(R Z6732 u77 77),Z267,Z267⟩,Z2220,(R (R u69 Z4068 69) u78 78),Z5363⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z7463 u80 80),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R Z2608 u116 116),(R u69 Z4436 69),(R Z5663 u100 100)⟩,⟨Z1207,(R u121 Z2957 121),(R Z4927 u78 78),(R Z5821 u109 109)⟩,⟨Z1788,Z3470,Z5102,(R Z6292 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z6832,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,Z2256,(R (R u69 Z4144 69) u100 100),(R Z5522 u100 100)⟩,⟨⟨Z982,(R Z7639 u85 85),Z982,Z982⟩,Z2673,(R (R u69 Z4524 69) u109 109),(R Z5693 u100 100)⟩,⟨Z1288,(R u57 Z3030 57),(R Z4984 u78 78),(R Z5869 u117 117)⟩,⟨Z1831,Z3583,(R Z5133 u100 100),Z6416⟩⟩,⟨⟨⟨(R Z620 u5 5),(R (R Z6919 u70 70) u77 77),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u62 (R u46 Z2360 46) 62),(R u69 Z4232 69),(R Z5577 u117 117)⟩,⟨⟨Z1038,(R Z7732 u116 116),Z1038,Z1038⟩,(R u126 Z2812 126),(R (R u69 Z4628 69) u109 109),(R (R Z5731 u109 109) u127 127)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z5010 u78 78),(R Z6032 u70 70)⟩,⟨Z1928,Z3756,Z5180,(R Z6512 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6664 u101 101),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3861,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7069 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R u69 Z4376 69) u100 100),(R (R Z5628 u109 109) u117 117)⟩,⟨(R u7 Z1143 7),(R (R Z2899 u54 54) u64 64),(R u69 Z4724 69),(R Z5784 u117 117)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z3384,(R Z5040 u78 78),(R (R Z6236 u77 77) u80 80)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6786 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,Z2238,(R (R u69 Z4084 69) u78 78),(R Z5374 u109 109)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z7490,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,Z2658,(R (R u69 Z4456 69) u117 117),(R Z5669 u100 100)⟩,⟨Z1226,(R u121 Z2962 121),(R Z4941 u78 78),(R (R Z5832 u109 109) u117 117)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3501,(R Z5114 u127 127),(R Z6316 u80 80)⟩⟩,⟨⟨⟨(R (R Z518 u12 12) u27 27),Z6864,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,(R u76 Z2275 76),(R u69 Z4168 69),Z5532⟩,⟨⟨(R u28 Z987 28),(R Z7672 u85 85),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2678,(R (R u69 Z4552 69) u127 127),(R Z5700 u100 100)⟩,⟨(R (R Z1340 u92 92) u94 94),(R u121 (R u91 Z3048 91) 121),(R (R Z4991 u78 78) u100 100),(R Z5956 u70 70)⟩,⟨Z1838,Z3591,(R Z5140 u109 109),Z6440⟩⟩,⟨⟨⟨Z654,(R (R (R Z6944 u70 70) u80 80) u116 116),Z654,Z654⟩,(R u62 (R u46 Z2367 46) 62),(R u69 Z4248 69),(R (R Z5583 u117 117) u127 127)⟩,⟨⟨Z1076,(R Z7828 u116 116),Z1076,Z1076⟩,(R u126 Z2818 126),(R (R u69 Z4644 69) u109 109),(R Z5737 u127 127)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z3234 u61 61) u64 64),(R Z5014 u78 78),(R (R Z6056 u70 70) u85 85)⟩,⟨(R u7 Z1981 7),Z3778,(R (R Z5189 u117 117) u127 127),(R Z6528 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6684 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z2131 u73 73) u97 97) u109 109),Z3868,Z5342⟩,⟨⟨Z882,(R (R Z7200 u80 80) u116 116),Z882,Z882⟩,(R u121 Z2535 121),(R u69 Z4404 69),Z5644⟩,⟨(R u7 Z1149 7),(R (R Z2926 u116 116) u128 128),(R (R Z4909 u78 78) u100 100),(R (R Z5795 u109 109) u127 127)⟩,⟨Z1712,Z3422,(R (R Z5051 u78 78) u117 117),(R Z6252 u77 77)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6803,(R u7 Z340 7),(R u7 Z340 7)⟩,Z2243,(R (R u69 Z4104 69) u78 78),(R Z5404 u117 117)⟩,⟨⟨Z973,(R (R Z7510 u85 85) u116 116),Z973,Z973⟩,(R Z2663 u116 116),(R (R u69 Z4476 69) u100 100),(R Z5673 u100 100)⟩,⟨(R (R Z1232 u72 72) u87 87),(R u126 (R u121 Z2996 121) 126),(R (R Z4948 u78 78) u117 117),Z5854⟩,⟨Z1819,Z3521,Z5120,(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u76 Z576 76),Z6874,(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z2289 u100 100),(R u69 Z4180 69),Z5552⟩,⟨⟨Z997,(R (R Z7685 u85 85) u116 116),Z997,Z997⟩,Z2682,(R u69 Z4580 69),Z5710⟩,⟨(R (R u91 Z1389 91) u92 92),Z3071,(R Z5002 u78 78),Z5988⟩,⟨Z1879,Z3649,Z5152,(R (R Z6472 u85 85) u101 101)⟩⟩,⟨⟨⟨(R u7 Z707 7),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2404,(R (R u69 Z4268 69) u100 100),(R Z5593 u100 100)⟩,⟨⟨Z1088,(R Z7851 u116 116),Z1088,Z1088⟩,Z2827,(R (R u69 Z4672 69) u127 127),Z5758⟩,⟨Z1557,Z3326,(R Z5019 u78 78),(R Z6108 u77 77)⟩,⟨(R u7 Z1990 7),Z3789,(R Z5231 u117 117),Z6584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6632 u101 101),(R u1 Z6 1),(R u1 Z6 1)⟩,Z2030,Z3828,Z5258⟩,⟨⟨(R u7 Z719 7),(R (R Z7007 u70 70) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R u69 Z4296 69),Z5601⟩,⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R u69 Z4692 69) u127 127),(R Z5765 u109 109)⟩,⟨Z1606,Z3357,(R (R Z5031 u78 78) u109 109),(R Z6188 u85 85)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6713 u70 70),(R Z163 u12 12),(R Z163 u12 12)⟩,Z2189,Z3884,(R Z5358 u100 100)⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R Z7440 u80 80),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,(R (R Z2586 u54 54) u58 58),(R (R u69 Z4424 69) u100 100),(R Z5651 u127 127)⟩,⟨Z1200,(R u121 Z2954 121),(R Z4918 u78 78),(R Z5816 u127 127)⟩,⟨Z1765,Z3446,Z5078,(R Z6280 u77 77)⟩⟩,⟨⟨⟨Z440,(R Z6816 u116 116),Z440,Z440⟩,Z2250,(R u69 Z4128 69),(R Z5517 u117 117)⟩,⟨⟨(R u28 Z978 28),(R Z7586 u116 116),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2669,(R (R u69 Z4504 69) u100 100),(R (R Z5684 u100 100) u109 109)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u57 Z3020 57),(R Z4981 u78 78),(R (R Z5865 u117 117) u127 127)⟩,⟨Z1826,Z3564,(R Z5128 u100 100),(R Z6396 u116 116)⟩⟩,⟨⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z6888 u70 70),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,(R u62 (R u46 Z2354 46) 62),(R u69 Z4204 69),(R (R Z5565 u109 109) u127 127)⟩,⟨⟨Z1025,Z7713,Z1025,Z1025⟩,Z2735,(R u69 Z4616 69),(R Z5717 u109 109)⟩,⟨(R u28 Z1407 28),(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z5007 u78 78),Z6020⟩,⟨(R Z1897 u5 5),Z3689,(R Z5165 u109 109),(R Z6492 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6652,(R u1 Z17 1),(R u1 Z17 1)⟩,Z2055,Z3858,(R Z5303 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z7055 u77 77),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2485,(R (R u69 Z4312 69) u127 127),(R Z5617 u109 109)⟩,⟨(R u7 Z1137 7),Z2878,(R (R u69 Z4712 69) u117 117),(R Z5775 u117 117)⟩,⟨(R u28 Z1623 28),Z3376,(R Z5037 u78 78),(R Z6212 u101 101)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6733 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,Z2222,(R (R u69 Z4072 69) u78 78),(R Z5365 u109 109)⟩,⟨⟨(R Z938 u27 27),(R Z7469 u80 80),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2613,(R (R u69 Z4440 69) u109 109),(R (R Z5664 u100 100) u109 109)⟩,⟨Z1219,(R u121 Z2958 121),(R (R Z4929 u78 78) u109 109),(R (R Z5822 u109 109) u127 127)⟩,⟨Z1790,Z3471,Z5105,(R Z6300 u80 80)⟩⟩,⟨⟨⟨Z493,Z6834,Z493,Z493⟩,Z2259,(R u69 Z4156 69),(R Z5523 u100 100)⟩,⟨⟨Z983,(R (R Z7641 u85 85) u116 116),Z983,Z983⟩,Z2674,(R u69 Z4528 69),(R Z5695 u100 100)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u57 Z3032 57),(R Z4986 u78 78),(R (R Z5870 u117 117) u127 127)⟩,⟨Z1835,Z3585,(R Z5135 u100 100),(R Z6428 u101 101)⟩⟩,⟨⟨⟨(R Z623 u5 5),(R (R (R Z6920 u70 70) u77 77) u85 85),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u62 (R u46 Z2362 46) 62),(R u69 Z4236 69),Z5578⟩,⟨⟨(R Z1044 u5 5),(R Z7792 u116 116),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u126 Z2813 126),(R (R u69 Z4632 69) u109 109),(R Z5734 u117 117)⟩,⟨Z1461,Z3231,(R (R Z5011 u78 78) u127 127),(R (R Z6040 u70 70) u77 77)⟩,⟨(R (R (R Z1972 u70 70) u101 101) u110 110),Z3763,Z5181,Z6516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6668 u101 101) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3862,Z5310⟩,⟨⟨Z864,(R (R Z7070 u80 80) u85 85),Z864,Z864⟩,(R u57 Z2509 57),(R u69 Z4380 69),(R (R Z5631 u109 109) u127 127)⟩,⟨(R u7 Z1145 7),(R (R Z2900 u54 54) u64 64),(R (R u69 Z4732 69) u127 127),(R (R Z5785 u117 117) u127 127)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z3385,(R (R Z5041 u78 78) u127 127),(R Z6240 u77 77)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6788 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z2239,(R (R (R u69 Z4092 69) u78 78) u109 109),Z5375⟩,⟨⟨Z970,Z7498,Z970,Z970⟩,(R Z2660 u116 116),(R u69 Z4460 69),(R Z5670 u100 100)⟩,⟨(R (R Z1229 u72 72) u87 87),(R u121 Z2963 121),(R Z4942 u78 78),(R (R Z5836 u109 109) u127 127)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3503,(R Z5115 u100 100),(R Z6324 u80 80)⟩⟩,⟨⟨⟨(R Z519 u27 27),Z6865,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u76 Z2278 76),(R u69 Z4172 69),Z5542⟩,⟨⟨(R u28 Z988 28),(R Z7681 u85 85),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2679,(R (R u69 Z4560 69) u109 109),(R (R Z5703 u100 100) u117 117)⟩,⟨(R u91 Z1379 91),(R u121 Z3058 121),(R (R Z4992 u78 78) u100 100),(R Z5968 u77 77)⟩,⟨Z1839,Z3620,Z5148,(R Z6452 u85 85)⟩⟩,⟨⟨⟨Z657,(R (R Z6947 u70 70) u85 85),Z657,Z657⟩,(R u62 (R u46 Z2368 46) 62),(R (R u69 Z4252 69) u127 127),Z5584⟩,⟨⟨Z1077,(R (R Z7838 u101 101) u116 116),Z1077,Z1077⟩,(R Z2821 u117 117),(R (R (R u69 Z4648 69) u109 109) u127 127),(R Z5753 u109 109)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z3318,(R Z5015 u78 78),(R Z6060 u70 70)⟩,⟨(R u7 Z1984 7),Z3780,Z5190,Z6532⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6688,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2164,Z3875,Z5343⟩,⟨⟨Z901,(R (R Z7294 u77 77) u80 80),Z901,Z901⟩,Z2560,(R Z4405 u117 117),(R Z5647 u117 117)⟩,⟨Z1182,(R Z2928 u128 128),(R Z4910 u78 78),Z5800⟩,⟨Z1724,Z3425,(R (R (R Z5053 u78 78) u117 117) u127 127),(R Z6260 u77 77)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6804 u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,Z2244,(R (R (R u69 Z4108 69) u78 78) u117 117),(R Z5408 u117 117)⟩,⟨⟨Z974,Z7518,Z974,Z974⟩,(R Z2664 u116 116),(R (R (R u69 Z4484 69) u100 100) u109 109),(R (R Z5676 u100 100) u117 117)⟩,⟨(R (R Z1233 u72 72) u87 87),(R u126 (R u121 Z2997 121) 126),(R Z4969 u78 78),Z5855⟩,⟨Z1822,Z3524,Z5122,(R Z6348 u80 80)⟩⟩,⟨⟨⟨(R u76 Z581 76),(R Z6876 u116 116),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u46 Z2299 46),(R u69 Z4184 69),(R Z5559 u109 109)⟩,⟨⟨Z999,Z7701,Z999,Z999⟩,Z2683,(R u69 Z4584 69),Z5711⟩,⟨(R (R u91 Z1390 91) u92 92),(R u28 Z3081 28),(R Z5003 u78 78),Z5996⟩,⟨Z1885,Z3653,Z5154,(R Z6476 u85 85)⟩⟩,⟨⟨⟨(R u7 Z710 7),(R (R Z6978 u70 70) u85 85),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2407,(R u69 Z4272 69),(R (R Z5594 u100 100) u117 117)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7852 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2830,(R u69 Z4676 69),Z5759⟩,⟨Z1568,Z3335,(R (R Z5020 u78 78) u127 127),(R Z6112 u80 80)⟩,⟨(R u7 Z1992 7),Z3803,(R Z5243 u117 117),Z6588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6636,(R u1 Z7 1),(R u1 Z7 1)⟩,Z2042,Z3829,Z5268⟩,⟨⟨(R u7 Z720 7),(R (R Z7020 u70 70) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R u69 Z4300 69) u117 117),Z5608⟩,⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R u69 Z4696 69) u117 117),(R Z5766 u109 109)⟩,⟨(R u28 Z1611 28),Z3372,(R (R Z5033 u78 78) u109 109),Z6192⟩⟩,⟨⟨⟨Z164,(R (R Z6715 u70 70) u77 77),Z164,Z164⟩,Z2207,(R (R u69 Z4052 69) u78 78),(R Z5360 u100 100)⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z7457 u80 80),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,Z2596,(R u69 Z4428 69),(R Z5653 u100 100)⟩,⟨Z1203,(R u121 Z2955 121),(R Z4919 u78 78),(R Z5818 u109 109)⟩,⟨Z1773,Z3447,Z5079,(R Z6284 u77 77)⟩⟩,⟨⟨⟨Z459,(R (R Z6827 u85 85) u116 116),Z459,Z459⟩,Z2253,(R u69 Z4136 69),Z5519⟩,⟨⟨(R u28 Z979 28),Z7627,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2671,(R (R u69 Z4508 69) u100 100),(R (R (R Z5686 u100 100) u109 109) u127 127)⟩,⟨(R u121 Z1268 121),(R u57 Z3021 57),(R Z4982 u78 78),Z5866⟩,⟨Z1827,Z3568,(R Z5129 u100 100),(R Z6404 u85 85)⟩⟩,⟨⟨⟨Z609,(R (R Z6889 u70 70) u85 85),Z609,Z609⟩,(R u62 (R u46 Z2356 46) 62),(R (R u69 Z4208 69) u100 100),(R Z5571 u127 127)⟩,⟨⟨Z1027,Z7727,Z1027,Z1027⟩,(R (R Z2741 u54 54) u61 61),(R (R u69 Z4620 69) u127 127),(R Z5727 u109 109)⟩,⟨(R u28 Z1409 28),(R u126 (R u121 Z3157 121) 126),(R (R Z5008 u78 78) u117 117),(R Z6024 u116 116)⟩,⟨Z1924,Z3716,(R (R Z5168 u109 109) u117 117),Z6500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6656 u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,Z2070,Z3859,(R Z5307 u117 117)⟩,⟨⟨(R Z779 u12 12),(R (R Z7056 u77 77) u85 85),(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),Z4369,Z5620⟩,⟨(R u7 Z1139 7),Z2885,(R (R u69 Z4716 69) u117 117),(R Z5779 u117 117)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z3378,(R (R Z5038 u78 78) u117 117),Z6224⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6764 u77 77) u80 80),(R Z270 u5 5),(R Z270 u5 5)⟩,Z2233,(R (R (R u69 Z4076 69) u78 78) u100 100),Z5366⟩,⟨⟨Z940,(R (R Z7484 u80 80) u116 116),Z940,Z940⟩,Z2632,(R u69 Z4448 69),(R Z5665 u100 100)⟩,⟨Z1221,(R u121 Z2959 121),(R Z4930 u78 78),(R (R Z5828 u109 109) u117 117)⟩,⟨Z1791,Z3498,(R Z5107 u109 109),(R (R Z6304 u80 80) u85 85)⟩⟩,⟨⟨⟨(R (R Z514 u12 12) u27 27),Z6835,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z2269,(R (R u69 Z4160 69) u109 109),(R (R Z5524 u100 100) u109 109)⟩,⟨⟨(R u28 Z984 28),(R (R Z7658 u85 85) u116 116),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2675,(R u69 Z4544 69),(R Z5696 u100 100)⟩,⟨(R (R Z1336 u92 92) u94 94),(R u121 Z3046 121),(R (R Z4987 u78 78) u117 117),(R (R Z5871 u117 117) u127 127)⟩,⟨Z1836,Z3586,(R Z5136 u100 100),Z6432⟩⟩,⟨⟨⟨(R Z625 u5 5),(R (R Z6933 u70 70) u80 80),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u62 (R u46 Z2364 46) 62),(R (R u69 Z4240 69) u117 117),(R Z5580 u127 127)⟩,⟨⟨(R Z1046 u5 5),Z7823,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u126 Z2815 126),(R (R (R u69 Z4636 69) u109 109) u117 117),Z5735⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z3232 u61 61) u64 64),(R Z5012 u78 78),(R (R Z6044 u70 70) u80 80)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u110 110),Z3775,(R Z5186 u127 127),Z6520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6672 u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,Z2083,Z3863,(R Z5336 u117 117)⟩,⟨⟨Z875,(R Z7081 u80 80),Z875,Z875⟩,(R u57 Z2512 57),(R (R u69 Z4392 69) u109 109),(R Z5639 u117 117)⟩,⟨(R u7 Z1146 7),(R (R Z2904 u54 54) u64 64),(R Z4905 u78 78),(R (R Z5792 u109 109) u117 117)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z3386,(R (R Z5043 u78 78) u117 117),(R Z6244 u77 77)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6793,(R u7 Z337 7),(R u7 Z337 7)⟩,Z2241,(R (R u69 Z4096 69) u78 78),Z5385⟩,⟨⟨Z971,(R Z7499 u116 116),Z971,Z971⟩,(R Z2661 u116 116),(R u69 Z4464 69),(R (R Z5671 u100 100) u127 127)⟩,⟨(R Z1230 u87 87),(R u121 Z2964 121),(R (R Z4944 u78 78) u109 109),(R (R Z5837 u109 109) u127 127)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3505,Z5117,(R (R Z6328 u80 80) u101 101)⟩⟩,⟨⟨⟨(R u91 (R u76 Z529 76) 91),(R Z6867 u116 116),(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,(R u76 Z2281 76),(R Z4173 u117 117),(R Z5543 u109 109)⟩,⟨⟨Z989,(R Z7682 u85 85),Z989,Z989⟩,Z2680,(R u69 Z4564 69),(R Z5705 u100 100)⟩,⟨(R u91 Z1384 91),(R u121 (R u91 Z3059 91) 121),(R (R Z4993 u78 78) u100 100),(R Z5972 u80 80)⟩,⟨Z1841,Z3642,(R Z5149 u109 109),(R Z6460 u85 85)⟩⟩,⟨⟨⟨(R u46 Z659 46),(R Z6955 u70 70),(R u46 Z659 46),(R u46 Z659 46)⟩,Z2401,(R u69 Z4260 69),(R Z5588 u100 100)⟩,⟨⟨Z1079,(R (R Z7840 u101 101) u116 116),Z1079,Z1079⟩,Z2825,(R u69 Z4652 69),Z5754⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z3320,(R (R Z5017 u78 78) u117 117),(R (R Z6080 u70 70) u101 101)⟩,⟨(R u7 Z1986 7),Z3783,(R Z5191 u127 127),Z6576⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6700,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z2183 u110 110),Z3880,Z5347⟩,⟨⟨Z903,(R (R (R Z7295 u77 77) u80 80) u85 85),Z903,Z903⟩,(R (R Z2581 u54 54) u58 58),(R (R u69 Z4408 69) u117 117),(R Z5648 u117 117)⟩,⟨Z1193,(R (R Z2930 u116 116) u128 128),(R Z4911 u78 78),(R Z5810 u127 127)⟩,⟨Z1726,Z3428,Z5071,(R Z6268 u77 77)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6807,(R u7 Z342 7),(R u7 Z342 7)⟩,Z2245,(R (R u69 Z4112 69) u78 78),(R Z5413 u117 117)⟩,⟨⟨(R u28 Z975 28),(R Z7520 u116 116),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2665,(R (R u69 Z4488 69) u100 100),(R Z5678 u100 100)⟩,⟨Z1235,(R u126 (R u121 Z2998 121) 126),(R (R Z4971 u78 78) u109 109),(R (R Z5859 u117 117) u127 127)⟩,⟨Z1823,Z3534,(R Z5123 u117 117),(R Z6356 u85 85)⟩⟩,⟨⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z6878,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,(R u46 Z2304 46),(R (R u69 Z4188 69) u127 127),(R (R Z5562 u109 109) u117 117)⟩,⟨⟨Z1002,(R Z7703 u116 116),Z1002,Z1002⟩,Z2684,(R (R u69 Z4592 69) u109 109),(R Z5713 u117 117)⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z5004 u78 78) u109 109),Z6004⟩,⟨Z1888,Z3656,Z5155,(R Z6480 u85 85)⟩⟩,⟨⟨⟨(R u7 Z713 7),(R (R (R Z6980 u70 70) u85 85) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2413,(R u69 Z4276 69),(R Z5595 u100 100)⟩,⟨Z1115,Z2836,(R (R u69 Z4680 69) u117 117),(R Z5760 u127 127)⟩,⟨Z1569,Z3351,(R (R Z5021 u78 78) u109 109),Z6168⟩,⟨(R u7 Z1993 7),Z3823,Z5245,Z6592⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12966 ok12966)
