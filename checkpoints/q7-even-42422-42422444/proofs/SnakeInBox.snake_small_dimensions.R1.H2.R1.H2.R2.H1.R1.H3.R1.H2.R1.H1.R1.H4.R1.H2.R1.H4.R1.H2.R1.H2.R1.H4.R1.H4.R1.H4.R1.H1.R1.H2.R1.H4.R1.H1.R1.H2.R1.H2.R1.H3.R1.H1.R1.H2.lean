import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s21539 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112161729380396) (lf 155653) (lf 155653)) (node (lf 93091568025196665124454420) (lf 1103473177297993736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6913040483) (lf 3359083)) (node (node (lf 42333143932933) (lf 15704342628) (lf 42333143932933) (lf 42333143932933)) (node (lf 55531042021381) (lf 1103492970520854566) (lf 55531042021381) (lf 55531042021381)) (lf 131957436039342) (lf 131950455947292)) (node (node (lf 15944730714125) (lf 954862083894837300) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082829) (lf 8781505945485701529622) (lf 114912724082829) (lf 114912724082829)) (lf 8121147481) (lf 1116991672963498036)) (node (node (lf 26941055131661) (lf 8634031101774372962380) (lf 26941055131661) (lf 26941055131661)) (lf 1761367) (lf 3244331) (lf 94564442800156))) (node (node (node (lf 1597579) (lf 12080431156) (lf 1597579) (lf 1597579)) (node (lf 1107986125593821334) (lf 1103475376589717516) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 57731273252903) (lf 3506547)) (node (node (lf 3288473613) (lf 7527091331768779194412) (lf 3288473613) (lf 3288473613)) (node (lf 98531217821735768159698950) (lf 1103503966308384816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9445818464107210014896) (lf 13691314252)) (node (node (lf 12013838499) (lf 1116991671688265780) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 8191327237512327004198) (lf 14966989007) (lf 14966989007)) (lf 1941725) (lf 1117004867103031372)) (node (node (lf 1062946280693907620) (lf 8634040113371674230868) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9076798001593970114710) (lf 3227961) (lf 918834384642424860))) (node (node (node (lf 13221568645) (lf 117660227125306) (lf 13221568645) (lf 13221568645)) (node (lf 104466155454618) (lf 1103496267847827476) (lf 104466155454618) (lf 104466155454618)) (lf 1630363545429098570) (lf 3539325)) (node (node (lf 46732801122323) (lf 8634031084182186917932) (lf 46732801122323) (lf 46732801122323)) (node (lf 15637979273) (lf 1103503967784779846) (lf 15637979273) (lf 15637979273)) (lf 2023651) (lf 16107233392)) (node (node (lf 810742502000967812) (lf 954863183272247350) (lf 810742502000967812) (lf 810742502000967812)) (lf 12396716465226540220432) (lf 3514795) (lf 117656804704342)) (node (node (lf 12819226795) (lf 9150639019429028773972) (lf 12819226795) (lf 12819226795)) (lf 16711885013) (lf 3244363) (lf 1116994970222805020))) (node (node (node (lf 1188959098322862084) (lf 14227898452) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 105015844192430) (lf 1103489671180615706) (lf 105015844192430) (lf 105015844192430)) (lf 15906480301) (lf 98965106622492)) (node (node (lf 14429642899) (lf 837768493180338228) (lf 14429642899) (lf 14429642899)) (node (lf 13758980291) (lf 1103512765085892696) (lf 13758980291) (lf 13758980291)) (lf 991351) (lf 1053936877918584843)) (node (node (lf 1400875) (lf 954865382295502906) (lf 1400875) (lf 1400875)) (lf 14430134467) (lf 3195157) (lf 12080021532)) (node (node (lf 3691421747) (lf 128649974825056) (lf 3691421747) (lf 3691421747)) (lf 6241755165) (lf 3277145) (lf 1117010363385823260)))) (node (node (node (node (lf 548899) (lf 11543543852) (lf 548899) (lf 548899)) (node (lf 1098977826827436180) (lf 1103489669972656136) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7181492323) (lf 3506539)) (node (node (lf 112711552835717) (lf 16107044966) (lf 112711552835717) (lf 112711552835717)) (node (lf 13758931139) (lf 1103509463195516966) (lf 13758931139) (lf 13758931139)) (lf 62129856913457) (lf 11543830572)) (node (node (lf 10478164998020038606860) (lf 963869282746941492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8707854109071898132620) (lf 8560036932408750424090) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445854497302812360920) (lf 100064618659894)) (node (node (lf 33538393350181) (lf 112156897706060) (lf 33538393350181) (lf 33538393350181)) (lf 48934106488855) (lf 3457325) (lf 1116987273641295900))) (node (node (node (lf 7158066364012550996100) (lf 102266795671606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 20938948662) (lf 1103490769752735756) (lf 20938948662) (lf 20938948662)) (lf 108203214782563847118798886) (lf 3424633)) (node (node (lf 5436219409) (lf 7527109346167288709164) (lf 5436219409) (lf 5436219409)) (node (lf 963883583311200390) (lf 1103490773108179006) (lf 963883583311200390) (lf 963883583311200390)) (lf 9445818463007429755056) (lf 14362402902)) (node (node (lf 15235080355) (lf 9150639001836842729524) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 8191327255104513048646) (lf 16040714443) (lf 16040714443)) (lf 210014640652350) (lf 116554675683339)) (node (node (lf 1433647) (lf 116555078434900) (lf 1433647) (lf 1433647)) (lf 66526963769431) (lf 3350935) (lf 100062269456412))) (node (node (node (lf 11074183301) (lf 128655343566906) (lf 11074183301) (lf 11074183301)) (node (lf 4094124077) (lf 1103512760522489876) (lf 4094124077) (lf 4094124077)) (lf 13355938164155175485482) (lf 3441023)) (node (node (lf 12147925139) (lf 1053936877919010860) (lf 12147925139) (lf 12147925139)) (node (lf 15638143113) (lf 936859781019861066) (lf 15638143113) (lf 15638143113)) (lf 1859763) (lf 16643981323)) (node (node (lf 810742502000967812) (lf 9150548930943806783542) (lf 810742502000967812) (lf 810742502000967812)) (lf 16174948559) (lf 3260681) (lf 1117010364661170262)) (node (node (lf 16040583343) (lf 1080981565830070358) (lf 16040583343) (lf 16040583343)) (lf 14161633435) (lf 3490125) (lf 112157031759900))) (node (node (node (lf 145136608681990) (lf 136353669906516) (lf 145136608681990) (lf 145136608681990)) (node (lf 2105521) (lf 1103489671851704356) (lf 2105521) (lf 2105521)) (lf 7584211051) (lf 102258473926667)) (node (node (lf 10134659209) (lf 8855274923874838855732) (lf 10134659209) (lf 10134659209)) (node (lf 8634004080183119200394) (lf 8560036922513145774088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974951) (lf 837768490630152203)) (node (node (lf 102816082665643) (lf 963872581281824826) (lf 102816082665643) (lf 102816082665643)) (lf 1744981) (lf 3293463) (lf 14227767324)) (node (node (lf 12550840499) (lf 1117024657037197408) (lf 12550840499) (lf 12550840499)) (lf 1826911) (lf 3440993) (lf 136347495694364)))) (node (node (node (node (lf 1204357) (lf 136350985551916) (lf 1204357) (lf 1204357)) (node (lf 4228309015) (lf 1103500665089097736) (lf 4228309015) (lf 4228309015)) (lf 15772442787) (lf 3408241)) (node (node (lf 112161729912970) (lf 7527082324569524437036) (lf 112161729912970) (lf 112161729912970)) (node (lf 13758931077) (lf 1103509463463952426) (lf 13758931077) (lf 13758931077)) (lf 1657386792259289136) (lf 12080021515)) (node (node (lf 4228112407) (lf 98962758172724) (lf 4228112407) (lf 4228112407)) (node (lf 5436465223) (lf 8781623046772594769956) (lf 5436465223) (lf 5436465223)) (lf 958525) (lf 954875280517398604)) (node (node (lf 11068316684945203691532) (lf 112157031956556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 122609976631495) (lf 3211569) (lf 963869282075574300))) (node (node (node (lf 2483101701) (lf 12214599734) (lf 2483101701) (lf 2483101701)) (node (lf 11584834534455804051498) (lf 1103503963892465676) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62129454243941) (lf 3187075)) (node (node (lf 1812127763) (lf 9150422824656682041388) (lf 1812127763) (lf 1812127763)) (node (lf 14564335815) (lf 1103500669115629636) (lf 14564335815) (lf 14564335815)) (lf 811091) (lf 786443)) (node (node (lf 1351717) (lf 8633913996089433210934) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 2105593) (lf 1053958870097805396)) (node (node (lf 7449468971) (lf 116555078467668) (lf 7449468971) (lf 7449468971)) (lf 14564384981) (lf 3227973) (lf 1116992771199516700))) (node (node (node (lf 73735) (lf 13690994764) (lf 73735) (lf 73735)) (node (lf 4094009373) (lf 1103486372377247766) (lf 4094009373) (lf 4094009373)) (lf 1071986469458493610) (lf 98965106622475)) (node (node (lf 14295408773) (lf 1116987273641754668) (lf 14295408773) (lf 14295408773)) (node (lf 1044953874094915720) (lf 1103512764146368586) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 991349) (lf 918828887084204043)) (node (node (lf 56628540203047) (lf 100062404050998) (lf 56628540203047) (lf 56628540203047)) (lf 5839167571) (lf 3195149) (lf 136348502524000)) (node (node (lf 11216124826914795126800) (lf 1117010363385938006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 120960373571738) (lf 3375445) (lf 116554675683356))) (node (node (node (lf 352267) (lf 131955757547606) (lf 352267) (lf 352267)) (node (lf 5033730115) (lf 1103503965503078436) (lf 5033730115) (lf 5033730115)) (lf 7449960551) (lf 117657073008668)) (node (node (lf 1777813) (lf 918833286741590068) (lf 1777813) (lf 1777813)) (node (lf 42336231399437) (lf 7969849200743446724620) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 963869285632622644)) (node (node (lf 129205167022243) (lf 1080966172667314234) (lf 129205167022243) (lf 129205167022243)) (lf 102762974726248130400632852) (lf 3490077) (lf 835612)) (node (node (lf 12282388643) (lf 1117024657037197412) (lf 12282388643) (lf 12282388643)) (lf 14967038159) (lf 3375461) (lf 136347495727132)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (node (lf 105015642742935) (lf 1103463281961631756) (lf 105015642742935) (lf 105015642742935)) (lf 13134604253569890156580) (lf 3359091)) (node (node (lf 1695879) (lf 810742497772208172) (lf 1695879) (lf 1695879)) (node (lf 1630279) (lf 1103490772168654896) (lf 1630279) (lf 1630279)) (lf 132507192074417) (lf 12214255627)) (node (node (lf 2885984291) (lf 1116991671688233012) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 7305766428382346068006) (lf 6375989319) (lf 6375989319)) (lf 2105581) (lf 112156897542155)) (node (node (lf 95119232770189) (lf 1117004865827815500) (lf 95119232770189) (lf 95119232770189)) (lf 8191327264458147414166) (lf 3424565) (lf 1053941275965161500))) (node (node (node (lf 4630683653) (lf 131953610063926) (lf 4630683653) (lf 4630683653)) (node (lf 105015911276699) (lf 1103478675661520916) (lf 105015911276699) (lf 105015911276699)) (lf 16712081641) (lf 3416479)) (node (node (lf 14161240211) (lf 918828888829296684) (lf 14161240211) (lf 14161240211)) (node (lf 15637995657) (lf 936857581996605510) (lf 15637995657) (lf 15637995657)) (lf 2023669) (lf 1138788)) (node (node (lf 10773132750418740527108) (lf 8633995060882726027318) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 62128917192781) (lf 3195139) (lf 1117009265149542484)) (node (node (lf 11879702695) (lf 1053958868151615572) (lf 11879702695) (lf 11879702695)) (lf 1777879) (lf 3293511) (lf 102261024309276))) (node (node (node (lf 1122439) (lf 131955086458956) (lf 1122439) (lf 1122439)) (node (lf 4228309023) (lf 1103500666028621846) (lf 4228309023) (lf 4228309023)) (lf 15906726093) (lf 1105948)) (node (node (lf 1237015) (lf 8855256909476329340980) (lf 1237015) (lf 1237015)) (node (lf 12175202411205714526218) (lf 1103509466014089296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2040053) (lf 94567328907308)) (node (node (lf 95668720124038) (lf 9150639002936354357302) (lf 95668720124038) (lf 95668720124038)) (lf 1745107) (lf 3211535) (lf 131948912345099)) (node (node (lf 132503030849709) (lf 9150639020528540401750) (lf 132503030849709) (lf 132503030849709)) (lf 6510321741) (lf 3539285) (lf 1117009263874179100))) (node (node (node (lf 1400971) (lf 15704342624) (lf 1400971) (lf 1400971)) (node (lf 13624729795) (lf 1103478676869480486) (lf 13624729795) (lf 13624729795)) (lf 131957436268750) (lf 6711115787)) (node (node (lf 32437673631771) (lf 9150503893848021368884) (lf 32437673631771) (lf 32437673631771)) (node (lf 12249052440094493458444) (lf 7010510428015306260502) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16577650871) (lf 1053941277911760948)) (node (node (lf 8633913991695749628042) (lf 7896161338824648720460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 9003002018649834406036) (lf 3309861) (lf 810742494416699420)) (node (node (lf 1482805) (lf 1103458883646619656) (lf 1482805) (lf 1482805)) (lf 1585320401457348696) (lf 3506533) (lf 1117024657037197340))))) (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (node (lf 99517816152213) (lf 1103475376321282056) (lf 99517816152213) (lf 99517816152213)) (lf 7181475939) (lf 3391851)) (node (node (lf 42334217805837) (lf 16107044964) (lf 42334217805837) (lf 42334217805837)) (node (lf 11953940565911115702338) (lf 1103496269055787046) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 131407344681134) (lf 131948911755275)) (node (node (lf 33537051025421) (lf 8634031088580233429044) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912724033677) (lf 8191327228716233981974) (lf 114912724033677) (lf 114912724033677)) (lf 8121032793) (lf 954863185621057590)) (node (node (lf 33538124898341) (lf 9150539935839179931724) (lf 33538124898341) (lf 33538124898341)) (lf 48934106587207) (lf 3309867) (lf 94564711235612))) (node (node (node (lf 1335443) (lf 128654940913716) (lf 1335443) (lf 1335443)) (node (lf 1107989974220062870) (lf 1103478675124649996) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 56631493189671) (lf 3252619)) (node (node (lf 5435957261) (lf 819749696892747820) (lf 5435957261) (lf 5435957261)) (node (lf 13893165251) (lf 1103509463866605616) (lf 13893165251) (lf 13893165251)) (lf 8892402629997261095088) (lf 13690830859)) (node (node (lf 15235063971) (lf 1053941275965571124) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 8560262118987189125158) (lf 16040730831) (lf 16040730831)) (lf 140753864851676) (lf 963886877550231636)) (node (node (lf 1062946280693907596) (lf 8855401042256591503444) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1777753) (lf 3277113) (lf 954863182198259740))) (node (node (node (lf 10000375941) (lf 12483035194) (lf 10000375941) (lf 10000375941)) (node (lf 104466155389082) (lf 1103500665894404116) (lf 104466155389082) (lf 104466155389082)) (lf 1630363545429098538) (lf 3359103)) (node (node (lf 46732801187861) (lf 9150539918246993887276) (lf 46732801187861) (lf 46732801187861)) (node (lf 15638143185) (lf 1103509465343000646) (lf 15638143185) (lf 15638143185)) (lf 2023635) (lf 16107266160)) (node (node (lf 98967590576290) (lf 954863183406465078) (lf 98967590576290) (lf 98967590576290)) (lf 12396716473473078771728) (lf 3178761) (lf 1053959969877868630)) (node (node (lf 16040452267) (lf 9150666041026793046100) (lf 16040452267) (lf 16040452267)) (lf 2040025) (lf 3375437) (lf 954875276826345500))) (node (node (node (lf 1188959098322862084) (lf 14227914836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1564849) (lf 1103473179177041956) (lf 1564849) (lf 1564849)) (lf 1080994218401956012) (lf 98959536390155)) (node (node (lf 14429905047) (lf 837768493448773684) (lf 14429905047) (lf 14429905047)) (node (lf 15772262603) (lf 1103509466953613406) (lf 15772262603) (lf 15772262603)) (lf 8121147495) (lf 1053936880133685292)) (node (node (lf 58827831877675) (lf 8634031091878768312378) (lf 58827831877675) (lf 58827831877675)) (lf 14430134419) (lf 3162391) (lf 12214255644)) (node (node (lf 3959857203) (lf 131948912361568) (lf 3959857203) (lf 3959857203)) (lf 1810645) (lf 3318163) (lf 6711672860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543560236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134152566636692) (lf 1103490769484300296) (lf 134152566636692) (lf 134152566636692)) (lf 6913024067) (lf 3539307)) (node (node (lf 94567463469188) (lf 16643981414) (lf 94567463469188) (lf 94567463469188)) (node (lf 14295802051) (lf 1103512761730449446) (lf 14295802051) (lf 14295802051)) (lf 62129856716849) (lf 11543085067)) (node (node (lf 85837127663780156267462668) (lf 963869283149594676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8707854107422429315212) (lf 7969849208440028119066) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153058410315284712) (lf 1053942377423388726)) (node (node (lf 26941055082509) (lf 112157031923788) (lf 26941055082509) (lf 26941055082509)) (lf 47834326425623) (lf 3506477) (lf 819754091852234780))) (node (node (node (lf 1089541) (lf 112162400469046) (lf 1089541) (lf 1089541)) (node (lf 20938948660) (lf 1103492968776024076) (lf 20938948660) (lf 20938948660)) (lf 108203214755541699262988326) (lf 3449251)) (node (node (lf 1204243) (lf 7822257251347178405932) (lf 1204243) (lf 1204243)) (node (lf 14027382981) (lf 1103509464806129726) (lf 14027382981) (lf 14027382981)) (lf 974947) (lf 14362435670)) (node (node (lf 12013887651) (lf 9150666023434607001652) (lf 12013887651) (lf 12013887651)) (lf 14966972615) (lf 210014640521278) (lf 116557561462868)) (node (node (lf 3288719403) (lf 1053958868151566420) (lf 3288719403) (lf 3288719403)) (lf 66526963769429) (lf 3547567) (lf 100062403674140))) (node (node (node (lf 13221666949) (lf 131953878499386) (lf 13221666949) (lf 13221666949)) (node (lf 4094124061) (lf 1103472078725873686) (lf 4094124061) (lf 4094124061)) (lf 131407411765419) (lf 3473791)) (node (node (lf 14295408787) (lf 1116987273641721900) (lf 14295408787) (lf 14295408787)) (node (lf 1044953874766020804) (lf 1103500669518282826) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1728691) (lf 16644137080)) (node (node (lf 98967590576260) (lf 1053942375477149750) (lf 98967590576260) (lf 98967590576260)) (lf 16174948557) (lf 3293449) (lf 6711672843)) (node (node (lf 1450033) (lf 117654590095446) (lf 1450033) (lf 1450033)) (lf 122060556353738) (lf 3539277) (lf 1053954470104891420))) (node (node (node (lf 1122437) (lf 14362083414) (lf 1122437) (lf 1122437)) (node (lf 17181425840) (lf 1103490771363348516) (lf 17181425840) (lf 17181425840)) (lf 7584211047) (lf 116557292929052)) (node (node (lf 1237129) (lf 9150422829054728552500) (lf 1237129) (lf 1237129)) (node (lf 1679437) (lf 7969732107153134878732) (lf 1679437) (lf 1679437)) (lf 974935) (lf 954862086109429812)) (node (node (lf 129204361732267) (lf 9150548933142830039098) (lf 129204361732267) (lf 129204361732267)) (lf 46734814781461) (lf 3375389) (lf 14362001436)) (node (node (lf 12148170915) (lf 128649974825060) (lf 12148170915) (lf 12148170915)) (lf 6510338135) (lf 3473761) (lf 6845923356)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (node (lf 3691307031) (lf 1103503963624030216) (lf 3691307031) (lf 3691307031)) (lf 57731139018789) (lf 3441009)) (node (node (lf 81605370723245044590002182) (lf 7822230229749414133804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 14295801989) (lf 1103512761998884906) (lf 14295801989) (lf 14295801989)) (lf 132507192107217) (lf 12080734260)) (node (node (lf 6375596055) (lf 98962892390452) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 8781695104366632828964) (lf 6376005711) (lf 6376005711)) (lf 761917) (lf 963882479503720524)) (node (node (lf 11068316686594672459788) (lf 1053954470105088076) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 135804653068487) (lf 3244337) (lf 98962489376796))) (node (node (node (lf 4630585349) (lf 12214632502) (lf 4630585349) (lf 4630585349)) (node (lf 11584834534455804051482) (lf 1103509461450686476) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 66527500755045) (lf 3219847)) (node (node (lf 10403094675) (lf 7822338316140471222316) (lf 10403094675) (lf 10403094675)) (node (lf 15638077639) (lf 1103509465208782916) (lf 15638077639) (lf 15638077639)) (lf 811059) (lf 1138784)) (node (node (lf 55528894275619) (lf 8855274924974350483510) (lf 55528894275619) (lf 55528894275619)) (lf 53331750412365) (lf 2105585) (lf 1053958868151468043)) (node (node (lf 4228243495) (lf 1053958868151599188) (lf 4228243495) (lf 4228243495)) (lf 136903762043093) (lf 3162439) (lf 918836583665713180))) (node (node (node (lf 188423) (lf 13691027532) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 1103489670912180246) (lf 1564735) (lf 1564735)) (lf 1062978719843958954) (lf 9060483083)) (node (node (lf 14295670933) (lf 9150638997438796218412) (lf 14295670933) (lf 14295670933)) (node (lf 1044953874766020744) (lf 1103500669920936016) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 958565) (lf 954857688331354156)) (node (node (lf 10846928735012479320070) (lf 1053942375477182518) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5704933443) (lf 3244301) (lf 136348770959456)) (node (node (lf 11216124826914795126800) (lf 1053959967663243350) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122059885199514) (lf 3391829) (lf 116554944118812))) (node (node (node (lf 614411) (lf 136353804124246) (lf 614411) (lf 614411)) (node (lf 5033746499) (lf 1103509463061299236) (lf 5033746499) (lf 5033746499)) (lf 7449960495) (lf 9060483100)) (node (node (lf 1777801) (lf 918833286875807796) (lf 1777801) (lf 1777801)) (node (lf 44535388872717) (lf 8191048004439824875540) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 98965106982964)) (node (node (lf 6862972516324592599178) (lf 1116994970223149114) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 102762974726246480931749908) (lf 3522845) (lf 15704342556)) (node (node (lf 12282388627) (lf 1117021358502264934) (lf 12282388627) (lf 12282388627)) (lf 14967029966) (lf 3391845) (lf 128649974824988)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (node (lf 855784546461073558) (lf 1103464381473275916) (lf 855784546461073558) (lf 855784546461073558)) (lf 13134604255219358924836) (lf 3391859)) (node (node (lf 1695919) (lf 8633886968994110799916) (lf 1695919) (lf 1695919)) (node (lf 56630687883331) (lf 1103492971191943216) (lf 56630687883331) (lf 56630687883331)) (lf 132507191877809) (lf 12214951990)) (node (node (lf 2886000675) (lf 98962892423220) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 7969849215037097885734) (lf 7449731143) (lf 7449731143)) (lf 2105565) (lf 1053954470104891403)) (node (node (lf 130303739125925) (lf 9150639015030982262860) (lf 130303739125925) (lf 130303739125925)) (lf 9076798002144061571222) (lf 3473717) (lf 1080962874132037660))) (node (node (node (lf 4630814725) (lf 136351656640566) (lf 4630814725) (lf 4630814725)) (node (lf 105015911211163) (lf 1103486372243030036) (lf 105015911211163) (lf 105015911211163)) (lf 16644964585) (lf 3441021)) (node (node (lf 7748434236364146507923) (lf 8633995055385167888428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14564335813) (lf 1103496271203270726) (lf 14564335813) (lf 14564335813)) (lf 2007267) (lf 1106022)) (node (node (lf 10773348923200854310916) (lf 9150503894947532996662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 53331750395921) (lf 3293443) (lf 117656804655190)) (node (node (lf 12819243183) (lf 1080980466318491732) (lf 12819243183) (lf 12819243183)) (lf 16711885015) (lf 3342663) (lf 102261292744732))) (node (node (node (lf 1237127) (lf 136353133035596) (lf 1237127) (lf 1237127)) (node (lf 12819325111) (lf 1103503964563554326) (lf 12819325111) (lf 12819325111)) (lf 15906726061) (lf 1138716)) (node (node (lf 47832447049751) (lf 9150404814656219037748) (lf 47832447049751) (lf 47832447049751)) (node (lf 12175328513094792527882) (lf 1071971068376105040) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007253) (lf 94564711235595)) (node (node (lf 100066766635142) (lf 9150503897146556252218) (lf 100066766635142) (lf 100066766635142)) (lf 14295916739) (lf 3244303) (lf 1080992560946429963)) (node (node (lf 16174686383) (lf 6845923424) (lf 16174686383) (lf 16174686383)) (lf 6510321693) (lf 3359063) (lf 117654187327516))) (node (node (node (lf 1663115) (lf 16107044960) (lf 1663115) (lf 1663115)) (node (lf 1613893) (lf 1103486373450989606) (lf 1613893) (lf 1613893)) (lf 131957436268718) (lf 9060532252)) (node (node (lf 32437539397651) (lf 7896161325630509187124) (lf 32437539397651) (lf 32437539397651)) (node (lf 12249052438445024641036) (lf 7969741119849947774998) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 136356019486902) (lf 1053941275965161483)) (node (node (lf 1417261) (lf 954875277631717452) (lf 1417261) (lf 1417261)) (lf 9002984002601856041108) (lf 3162407) (lf 819749693805658140)) (node (node (lf 4094074917) (lf 1103463281693196296) (lf 4094074917) (lf 4094074917)) (lf 1585320401457348688) (lf 3359079) (lf 98967589650476))))) (node (node (node (node (node (lf 548869) (lf 117659287601196) (lf 548869) (lf 548869)) (node (lf 134152566751396) (lf 1103478674856214536) (lf 134152566751396) (lf 134152566751396)) (lf 6778806339) (lf 3441003)) (node (node (lf 80999653353768227677749252) (lf 16643981412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11953868503918561476612) (lf 1103500667102363686) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1974385) (lf 136348502523932)) (node (node (lf 33537050976269) (lf 8855392017465150701620) (lf 33537050976269) (lf 33537050976269)) (node (lf 121509793800333) (lf 8781695096670051434518) (lf 121509793800333) (lf 121509793800333)) (lf 13872496543863466164312) (lf 963870384875814966)) (node (node (lf 24741897609229) (lf 963882476886474828) (lf 24741897609229) (lf 24741897609229)) (lf 52232775721031) (lf 3375405) (lf 94564845453340))) (node (node (node (lf 1597587) (lf 131953475846196) (lf 1597587) (lf 1597587)) (node (lf 9076653868811560468630) (lf 1103486371706159116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808136231) (lf 3375481)) (node (node (lf 3288473609) (lf 819749697026965548) (lf 3288473609) (lf 3288473609)) (node (lf 14430036163) (lf 1103512762401538096) (lf 14430036163) (lf 14430036163)) (lf 9445818464107209818288) (lf 14228185172)) (node (node (lf 11476983971) (lf 1116991671688282164) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 8781695105466144456742) (lf 13893198023) (lf 13893198023)) (lf 7449862207) (lf 963886877818667092)) (node (node (lf 1062944631225090188) (lf 9150548947436481200212) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287348821) (lf 3359035) (lf 963870381587218460))) (node (node (node (lf 11074117765) (lf 12483067962) (lf 11074117765) (lf 11074117765)) (node (lf 102816283967642) (lf 1103503964429336596) (lf 102816283967642) (lf 102816283967642)) (lf 1630363545428901930) (lf 3383707)) (node (node (lf 46732801122309) (lf 8634040091381441675308) (lf 46732801122309) (lf 46732801122309)) (node (lf 14564335753) (lf 1071965570817966150) (lf 14564335753) (lf 14564335753)) (lf 2023603) (lf 16643981319)) (node (node (lf 94569074278532) (lf 8634031089679745056822) (lf 94569074278532) (lf 94569074278532)) (lf 14027448525) (lf 3211529) (lf 1080981567373705302)) (node (node (lf 12819226791) (lf 117654455844950) (lf 12819226791) (lf 12819226791)) (lf 14832722075) (lf 3440973) (lf 112156629106716))) (node (node (node (lf 1188959098322862084) (lf 128657088397396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 17248542897) (lf 1103475378200330276) (lf 17248542897) (lf 17248542897)) (lf 1957999) (lf 98965375057948)) (node (node (lf 963870385950048390) (lf 837768493582991412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15772278987) (lf 1071978764957499486) (lf 15772278987) (lf 15772278987)) (lf 8121147479) (lf 1080958476085461003)) (node (node (lf 90067113590792198824411146) (lf 8855392020763685584954) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728707) (lf 3227927) (lf 12482723868)) (node (node (lf 3959873587) (lf 136347495743584) (lf 3959873587) (lf 3959873587)) (lf 1810637) (lf 3375457) (lf 6845890588)))) (node (node (node (node (lf 1106053) (lf 128654404042796) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 1103492968507588616) (lf 1499191) (lf 1499191)) (lf 6913024035) (lf 3285391)) (node (node (lf 112159649513604) (lf 136355146301546) (lf 112159649513604) (lf 112159649513604)) (node (lf 117111747289283) (lf 1103478677137915946) (lf 117111747289283) (lf 117111747289283)) (lf 1657386792662138960) (lf 11543863340)) (node (node (lf 10478164998020038557708) (lf 8634040095779488186420) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8707854109071898083468) (lf 7969849213937586257956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1153058410315284696) (lf 1116992772206690358)) (node (node (lf 33538124849165) (lf 1053954470105055308) (lf 33538124849165) (lf 33538124849165)) (lf 52232641372183) (lf 3522861) (lf 918833285130780700))) (node (node (node (lf 872488965) (lf 116560447045686) (lf 872488965) (lf 872488965)) (node (lf 1531963) (lf 1103496267310956556) (lf 1531963) (lf 1531963)) (lf 108203214782563847118569510) (lf 3473785)) (node (node (lf 1543675923) (lf 837764095402262572) (lf 1543675923) (lf 1543675923)) (node (lf 15637995717) (lf 1103490773510832196) (lf 15637995717) (lf 15637995717)) (lf 974931) (lf 786439)) (node (node (lf 15235113123) (lf 7822257256844736544822) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 210014103650366) (lf 116557293060180)) (node (node (lf 3288719399) (lf 1080980466318442580) (lf 3288719399) (lf 3288719399)) (lf 1549291054346977364) (lf 3178821) (lf 1053942375476805660))) (node (node (node (lf 13221798021) (lf 136351925076026) (lf 13221798021) (lf 13221798021)) (node (lf 4094074925) (lf 1103473178237517846) (lf 4094074925) (lf 4094074925)) (lf 1071986469458690250) (lf 3506559)) (node (node (lf 117110136283283) (lf 94564845912108) (lf 117110136283283) (lf 117110136283283)) (node (lf 972891882010476680) (lf 999910175803162698) (lf 972891882010476680) (lf 972891882010476680)) (lf 1108019663920054450) (lf 810742499986800684)) (node (node (lf 1368103) (lf 1080963973644025910) (lf 1368103) (lf 1368103)) (lf 131955422773452) (lf 3326217) (lf 128649974775819)) (node (node (lf 62125695672337) (lf 1053959967663226966) (lf 62125695672337) (lf 62125695672337)) (lf 122060556353690) (lf 3244369) (lf 1117004865827602460))) (node (node (node (lf 106507) (lf 14362116182) (lf 106507) (lf 106507)) (node (lf 1597507) (lf 1103492970386636836) (lf 1597507) (lf 1597507)) (lf 7584211023) (lf 116557561364508)) (node (node (lf 1777815) (lf 7822338320538517733428) (lf 1777815) (lf 1777815)) (node (lf 44535388921925) (lf 8560027917512914272268) (lf 44535388921925) (lf 44535388921925)) (lf 974903) (lf 954862086377865268)) (node (node (lf 102815948431523) (lf 102261293056058) (lf 102815948431523) (lf 102815948431523)) (lf 48933972254741) (lf 3391773) (lf 786460)) (node (node (lf 12148170899) (lf 136347495743588) (lf 12148170899) (lf 12148170899)) (lf 6510338127) (lf 3490145) (lf 128649974808604)))) (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (node (lf 34638307680295) (lf 1103509461182251016) (lf 34638307680295) (lf 34638307680295)) (lf 13134604255219359170628) (lf 3457393)) (node (node (lf 1433739) (lf 810742497369554988) (lf 1433739) (lf 1433739)) (node (lf 117111747289221) (lf 1103486374122078256) (lf 117111747289221) (lf 117111747289221)) (lf 132507192107185) (lf 12214255623)) (node (node (lf 6375858207) (lf 1053941275965521972) (lf 6375858207) (lf 6375858207)) (node (lf 5302214727) (lf 8560054953404329705510) (lf 5302214727) (lf 5302214727)) (lf 208914994659388) (lf 963882479772155980)) (node (node (lf 97318390292645) (lf 1117004865827799116) (lf 97318390292645) (lf 97318390292645)) (lf 122609976533143) (lf 3309873) (lf 98962757812252))) (node (node (node (lf 4630618117) (lf 12214648886) (lf 4630618117) (lf 4630618117)) (node (lf 11584825526706189451290) (lf 1103472078591655956) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 66528037642343) (lf 3375485)) (node (node (lf 10403111059) (lf 918828888426643500) (lf 10403111059) (lf 10403111059)) (node (lf 14027382921) (lf 1071964471306338372) (lf 14027382921) (lf 14027382921)) (lf 679987) (lf 1106020)) (node (node (lf 55528894341157) (lf 918834386253217846) (lf 55528894341157) (lf 55528894341157)) (lf 62127843434573) (lf 3162371) (lf 1053958870366240852)) (node (node (lf 7449468967) (lf 1080980466318475348) (lf 7449468967) (lf 7449468967)) (lf 14564384981) (lf 3211591) (lf 954865381221548060))) (node (node (node (lf 319495) (lf 13691043916) (lf 319495) (lf 319495)) (node (lf 4228341815) (lf 1103490770423824406) (lf 4228341815) (lf 4228341815)) (lf 1071985919098699946) (lf 128651921014795)) (node (node (lf 117110136283269) (lf 6863008549512073887796) (lf 117110136283269) (lf 117110136283269)) (node (lf 1044953874766004360) (lf 999913474338046032) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 958549) (lf 963864887586111532)) (node (node (lf 10847144907794593103878) (lf 1080963973644058678) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5704933395) (lf 3326221) (lf 128649974808587)) (node (node (lf 1369155862660497424) (lf 1117010363385954390) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1810525) (lf 3424597) (lf 116555078336540))) (node (node (node (lf 1155211) (lf 819296) (lf 1155211) (lf 1155211)) (node (lf 13356277955) (lf 1103512761596231716) (lf 13356277955) (lf 13356277955)) (lf 132507192090831) (lf 9328918556)) (node (node (lf 118757323341960) (lf 8633995059783214399540) (lf 118757323341960) (lf 118757323341960)) (node (lf 51132458639373) (lf 7969741118750436147220) (lf 51132458639373) (lf 51132458639373)) (lf 16712130775) (lf 98965375418420)) (node (node (lf 8633859947400709554314) (lf 8855491099955487916090) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 102762974726248130400518164) (lf 3195173) (lf 16107044892)) (node (node (lf 12550824099) (lf 1117024657037197414) (lf 12550824099) (lf 12550824099)) (lf 53332690018385) (lf 3424613) (lf 1080992560946429980)))) (node (node (node (node (lf 1204363) (lf 12080382004) (lf 1204363) (lf 1204363)) (node (lf 1107989974220161190) (lf 1103472078054785036) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 61029942616135) (lf 3424627)) (node (node (lf 113261375733894) (lf 9150395803058917769260) (lf 113261375733894) (lf 113261375733894)) (node (lf 12027664488512300269574) (lf 1103496269726875696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132506789224625) (lf 12483354682)) (node (node (lf 11208532131) (lf 1053941275965554740) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 8560145025396877279270) (lf 14027448523) (lf 14027448523)) (lf 2007277) (lf 1080976068271767563)) (node (node (lf 97318390243469) (lf 963886874932985940) (lf 97318390243469) (lf 97318390243469)) (lf 9076770979996205891734) (lf 3522869) (lf 1116991671687872540))) (node (node (node (lf 9463472261) (lf 112162668904506) (lf 9463472261) (lf 9463472261)) (node (lf 102816351084699) (lf 1103489670777962516) (lf 102816351084699) (lf 102816351084699)) (lf 1925227) (lf 3473789)) (node (node (lf 1220629) (lf 954857685714108460) (lf 1220629) (lf 1220629)) (node (lf 15638077637) (lf 1103500669249847366) (lf 15638077637) (lf 15638077637)) (lf 2007251) (lf 1138790)) (node (node (lf 99517413499043) (lf 7896161326730020814902) (lf 99517413499043) (lf 99517413499043)) (lf 62127843418129) (lf 3318163) (lf 117657073090646)) (node (node (lf 16040468655) (lf 1117009263874326612) (lf 16040468655) (lf 16040468655)) (lf 16711885013) (lf 3162443) (lf 1053944574500093980))) (node (node (node (lf 1368199) (lf 117661971955796) (lf 1368199) (lf 1368199)) (node (lf 12819325103) (lf 1103509462121775126) (lf 12819325103) (lf 12819325103)) (lf 16175177933) (lf 94560953008139)) (node (node (lf 10256632915856606773254) (lf 7822257255745224917044) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13893214411) (lf 1103503968992739416) (lf 13893214411) (lf 13893214411)) (lf 2007221) (lf 94564845453319)) (node (node (lf 100067236438150) (lf 7896161328929044070458) (lf 100067236438150) (lf 100067236438150)) (lf 14295916691) (lf 3293455) (lf 1117021359509012586)) (node (node (lf 16174686381) (lf 131948912345184) (lf 16174686381) (lf 16174686381)) (lf 6241820749) (lf 3490135) (lf 117654455762972))) (node (node (node (lf 1155085) (lf 16643981408) (lf 1155085) (lf 1155085)) (node (lf 55531042021443) (lf 1103489671985922086) (lf 55531042021443) (lf 55531042021443)) (lf 1080995317913600174) (lf 128651921014812)) (node (node (lf 12550627475) (lf 954862083492184116) (lf 12550627475) (lf 12550627475)) (node (lf 12249052440094493409292) (lf 8191102048734865047574) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2039929) (lf 1080962875676033076)) (node (node (lf 26941055131685) (lf 954875277900152908) (lf 26941055131685) (lf 26941055131685)) (lf 9003002017000365523092) (lf 3309863) (lf 918828887084204060)) (node (node (lf 4094074901) (lf 1103464381204840456) (lf 4094074901) (lf 4094074901)) (lf 1585320401323098192) (lf 3408231) (lf 100067101294636))))) (node (node (node (node (node (lf 286739) (lf 11543511084) (lf 286739) (lf 286739)) (node (lf 134152566751380) (lf 1103486371437723656) (lf 134152566751380) (lf 134152566751380)) (lf 6778806307) (lf 3457387)) (node (node (lf 81000834017446539126980612) (lf 15704342630) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11953940561512599404548) (lf 1103503965637296166) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129856913489) (lf 136348770959388)) (node (node (lf 10478164998020038606868) (lf 9150539922645040398388) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8707854109071898132676) (lf 7969741122048971030554) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905775456473) (lf 100064618643510)) (node (node (lf 33538124898317) (lf 9150548943038434689100) (lf 33538124898317) (lf 33538124898317)) (lf 52232775720983) (lf 3391789) (lf 1053936877918584860))) (node (node (node (lf 1597603) (lf 136351522422836) (lf 1597603) (lf 1597603)) (node (lf 8120623157) (lf 1103489670241091596) (lf 8120623157) (lf 8120623157)) (lf 108203214782563847118798918) (lf 3408249)) (node (node (lf 5435957257) (lf 8633895976193365557292) (lf 5435957257) (lf 5435957257)) (node (lf 14430101703) (lf 1103489673596534846) (lf 14430101703) (lf 14430101703)) (lf 9445818464106941382832) (lf 14228217940)) (node (node (lf 12013854883) (lf 8855491096656953032756) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 8781650082664010203198) (lf 14966972619) (lf 14966972619)) (lf 210014640652382) (lf 116557293027412)) (node (node (lf 1062946280693858444) (lf 116554944217172) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526426882133) (lf 3522875) (lf 100062001020956))) (node (node (node (lf 13221601413) (lf 12483084346) (lf 13221601413) (lf 13221601413)) (node (lf 4094124085) (lf 1103509461987557396) (lf 4094124085) (lf 4094124085)) (lf 1630361895557480490) (lf 3408255)) (node (node (lf 10182836931262867980292) (lf 9150548925446248644652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15638077577) (lf 1103512763877933126) (lf 15638077577) (lf 15638077577)) (lf 1859795) (lf 16644104312)) (node (node (lf 98967120789636) (lf 9150539923744552026166) (lf 98967120789636) (lf 98967120789636)) (lf 132505178595533) (lf 3227913) (lf 1117010364392734806)) (node (node (lf 16040452263) (lf 1053959967663194198) (lf 16040452263) (lf 16040452263)) (lf 14966939803) (lf 3457357) (lf 112156897542172))) (node (node (node (lf 145136138895364) (lf 131955623329876) (lf 145136138895364) (lf 145136138895364)) (node (lf 2105535) (lf 1103478676735262756) (lf 2105535) (lf 2105535)) (lf 62129856929895) (lf 100064618266652)) (node (node (lf 1237141) (lf 8633913994989921583156) (lf 1237141) (lf 1237141)) (node (lf 15772246211) (lf 1103512766159634536) (lf 15772246211) (lf 15772246211)) (lf 8121147447) (lf 819754097288069172)) (node (node (lf 96218878664867) (lf 9150539925943575281722) (lf 96218878664867) (lf 96218878664867)) (lf 1728659) (lf 3277079) (lf 13690830876)) (node (node (lf 12282405043) (lf 1117021358502264928) (lf 12282405043) (lf 12282405043)) (lf 14832804045) (lf 3408225) (lf 128649974775836)))) (node (node (node (node (lf 1138821) (lf 131952938975276) (lf 1138821) (lf 1138821)) (node (lf 4228309031) (lf 1103496267042521096) (lf 4228309031) (lf 4228309031)) (lf 15772442819) (lf 3375473)) (node (node (lf 918828891447050372) (lf 136355548954736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 14295867589) (lf 1103500667370799146) (lf 14295867589) (lf 14295867589)) (lf 1657386792662138928) (lf 12080701492)) (node (node (lf 2080595991) (lf 9150548929844295155764) (lf 2080595991) (lf 2080595991)) (node (lf 5436465227) (lf 8191327236412815376420) (lf 5436465227) (lf 5436465227)) (lf 1153058410180968664) (lf 1053944574500093963)) (node (node (lf 11068316686594672508964) (lf 1117004865827766348) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 103367511432038939215151126) (lf 3178801) (lf 954862082686615580))) (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (node (lf 34638576050203) (lf 1103500665357533196) (lf 34638576050203) (lf 34638576050203)) (lf 1908841) (lf 3506553)) (node (node (lf 1812111379) (lf 8633913990591875072044) (lf 1812111379) (lf 1812111379)) (node (lf 13356277897) (lf 1103492972534120516) (lf 13356277897) (lf 13356277897)) (lf 974899) (lf 1106016)) (node (node (lf 8338730055520019054755) (lf 837769592691966006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040845519) (lf 17249018097) (lf 116557561495636)) (node (node (lf 4228259887) (lf 1117009263874277460) (lf 4228259887) (lf 4228259887)) (lf 1549304248486510676) (lf 3195205) (lf 1080963973643681820))) (node (node (node (lf 1105927) (lf 116561923440716) (lf 1105927) (lf 1105927)) (node (lf 4094074909) (lf 1103478675795738646) (lf 4094074909) (lf 4094074909)) (lf 1071986469458690218) (lf 9059926027)) (node (node (lf 12147925125) (lf 1053936877919043628) (lf 12147925125) (lf 12147925125)) (node (lf 1044949476048404616) (lf 1103509465611436106) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 2007157) (lf 810742500255236140)) (node (node (lf 56628540137507) (lf 1116992771199860790) (lf 56628540137507) (lf 56628540137507)) (lf 1728595) (lf 3178765) (lf 131950455947360)) (node (node (lf 1369121227842879504) (lf 1080981565830103126) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 122060556288154) (lf 3342673) (lf 963886874261880860))) (node (node (node (lf 221195) (lf 14362132566) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 1103500666968145956) (lf 4765294659) (lf 4765294659)) (lf 7584210991) (lf 117656804573212)) (node (node (lf 1220745) (lf 918833286473154612) (lf 1220745) (lf 1220745)) (node (lf 44535388921869) (lf 7969741114352389636108) (lf 44535388921869) (lf 44535388921869)) (lf 7986798679) (lf 963869285364187188)) (node (node (lf 129205167038635) (lf 1053944574500405306) (lf 129205167038635) (lf 129205167038635)) (lf 102762974726248130400632900) (lf 3440925) (lf 819228)) (node (node (lf 12550856883) (lf 1117021358502264932) (lf 12550856883) (lf 12550856883)) (lf 6510338079) (lf 3514795) (lf 131948912345116)))) (node (node (node (node (lf 1204359) (lf 112162266251316) (lf 1204359) (lf 1204359)) (node (lf 34638307581975) (lf 1103512759717183496) (lf 34638307581975) (lf 34638307581975)) (lf 13134604255219359170596) (lf 3482023)) (node (node (lf 1695883) (lf 810742497637990444) (lf 1695883) (lf 1695883)) (node (lf 954875284410613892) (lf 1103489672657010736) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192074449) (lf 12214919222)) (node (node (lf 2617548835) (lf 1080962874132398132) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 8560081975002093977638) (lf 7449731147) (lf 7449731147)) (lf 2105589) (lf 112159514951756)) (node (node (lf 97318390292621) (lf 1053954470105104460) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061571270) (lf 3326257) (lf 98962892029980))) (node (node (node (lf 2483200005) (lf 128655075131446) (lf 2483200005) (lf 2483200005)) (node (lf 105015911276715) (lf 1103473178103300116) (lf 105015911276715) (lf 105015911276715)) (lf 66528037642341) (lf 3391869)) (node (node (lf 12013756563) (lf 918828888695078956) (lf 12013756563) (lf 12013756563)) (node (lf 15638143175) (lf 1103512763743715396) (lf 15638143175) (lf 15638143175)) (lf 13651122103079349665842) (lf 819211)) (node (node (lf 55528894275589) (lf 918834386387435574) (lf 55528894275589) (lf 55528894275589)) (lf 62128917192783) (lf 3187075) (lf 1117009264881107028)) (node (node (lf 11879702699) (lf 1117009263874310228) (lf 11879702699) (lf 11879702699)) (lf 16711885015) (lf 3260743) (lf 963872580610506780))) (node (node (node (lf 581639) (lf 128656551526476) (lf 581639) (lf 581639)) (node (lf 4228309039) (lf 1103496267982045206) (lf 4228309039) (lf 4228309039)) (lf 16175177963) (lf 136348502523915)) (node (node (lf 954862087049461892) (lf 8633895980591412068404) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1663051) (lf 1103503968455868496) (lf 1663051) (lf 1663051)) (lf 958517) (lf 94564442800139)) (node (node (lf 819750800901554310) (lf 1053942375477198902) (lf 819750800901554310) (lf 819750800901554310)) (lf 14430150867) (lf 3162383) (lf 131950455947364)) (node (node (lf 11879702701) (lf 8855491115348650704982) (lf 11879702701) (lf 11879702701)) (lf 6510321749) (lf 3490133) (lf 1053958868151468060))) (node (node (node (lf 1269899) (lf 835680) (lf 1269899) (lf 1269899)) (node (lf 13624713411) (lf 1103475378334548006) (lf 13624713411) (lf 13624713411)) (lf 132507192090799) (lf 9060515868)) (node (node (lf 1269787) (lf 8855355988668131672116) (lf 1269787) (lf 1269787)) (node (lf 12249052440094493458500) (lf 7969849205141493235732) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16712130743) (lf 98965107015732)) (node (node (lf 8633913991695816810634) (lf 9150639005135377612858) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 9003002018649834406084) (lf 3227941) (lf 16643981340)) (node (node (lf 12550824083) (lf 9150666053121420951658) (lf 12550824083) (lf 12550824083)) (lf 12986944728738600517712) (lf 3457381) (lf 1117021358502264860)))) (node (node (node (node (lf 1335435) (lf 12080414772) (lf 1335435) (lf 1335435)) (node (lf 1107989974220161174) (lf 1103473177566429196) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 61029942616103) (lf 3473779)) (node (node (lf 1140957193) (lf 6863008545114027376684) (lf 1140957193) (lf 1140957193)) (node (lf 12027736546106338197510) (lf 1103500667773452336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9445818464107210014928) (lf 12483387450)) (node (node (lf 11476967587) (lf 1080962874132430900) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 8781505954281794551846) (lf 14027448519) (lf 14027448519)) (lf 2007261) (lf 1117004866834595916)) (node (node (lf 792728653582860428) (lf 963886875201421396) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798002144061472918) (lf 3211577) (lf 837769590141796380))) (node (node (node (lf 11074084997) (lf 116560715481146) (lf 11074084997) (lf 11074084997)) (node (lf 104466155454634) (lf 1103490770289606676) (lf 104466155454634) (lf 104466155454634)) (lf 61030076604459) (lf 3506557)) (node (node (lf 29139004465171) (lf 954857685848326188) (lf 29139004465171) (lf 29139004465171)) (node (lf 15638143173) (lf 999907976779907142) (lf 15638143173) (lf 15638143173)) (lf 2007219) (lf 15704612970)) (node (node (lf 99517413499013) (lf 954863183003811894) (lf 99517413499013) (lf 99517413499013)) (lf 62128917192721) (lf 3482023) (lf 117656804687958)) (node (node (lf 11745452199) (lf 8855491114249139077204) (lf 11745452199) (lf 11745452199)) (lf 1777877) (lf 3195211) (lf 1080966172666970140))) (node (node (node (lf 1630343) (lf 14227865684) (lf 1630343) (lf 1630343)) (node (lf 12819292335) (lf 1103472078994309146) (lf 12819292335) (lf 12819292335)) (lf 16175177901) (lf 94567328481308)) (node (node (lf 10256777031044682629126) (lf 7896044232040197341236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 129206509478091) (lf 1103509466550960216) (lf 129206509478091) (lf 129206509478091)) (lf 2023543) (lf 94567328956460)) (node (node (lf 819750800901554310) (lf 954865382027067450) (lf 819750800901554310) (lf 819750800901554310)) (lf 1761491) (lf 3326223) (lf 11543085084)) (node (node (lf 1466419) (lf 136347495727200) (lf 1466419) (lf 1466419)) (lf 6241820701) (lf 3227993) (lf 1053959967663112220))) (node (node (node (lf 42333143965709) (lf 835684) (lf 42333143965709) (lf 42333143965709)) (node (lf 55531042086981) (lf 1103490771497566246) (lf 55531042086981) (lf 55531042086981)) (lf 1080995317913600174) (lf 128649974218763)) (node (node (lf 102264984453258) (lf 954862083760619572) (lf 102264984453258) (lf 102264984453258)) (node (lf 114912724082885) (lf 7969849206241004863510) (lf 114912724082885) (lf 114912724082885)) (lf 8121147497) (lf 1116991672695062580)) (node (node (lf 33538393350187) (lf 954875278034370636) (lf 33538393350187) (lf 33538393350187)) (lf 9003002018649834291348) (lf 3195179) (lf 954857684640038940)) (node (node (lf 3557072917) (lf 1103472077786349576) (lf 3557072917) (lf 3557072917)) (lf 1859683) (lf 3457383) (lf 102266124582956))))))
set_option maxRecDepth 524288 in
private def p21539 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fa5e8c0b703d203fa06ec111042e03725e7c143028a07ac10340b981fe02e41e54bcd8062018a5e0c41117812e1e5c381529797079c1024bc986560aa25e3c59904012f161348522978711642294b9f80b6027259ec3e70a450996132852296730ec41ab850c965709bc14e464588ea0272063c05b170900de01b81ff018d190619786388c7f072459e463d88ae114a31cc1c9090109d613a82a882932d040a44637863e0aa2319c45b034118c61a584a88c5711642914623968a106230ec1c90139185e181808e8b03116c0d14577827215dc2c042238bda0fda10dc21b098a088a030c061053d14f659b806280af01b429e400580ae0012306c0cf1671164e0398592810b01b4042460780da2e7a033c05100cd1066269841882a701540a9408780da021a14fc057053d0a7602b829c8543015c150415580aa055206fc05301bd037602980dc85b301cc16c460186722caa100c4d704010dd626a837486e713541b9437189aa0dc216dc07305b50dbe26a836e8837134c20d441589a6105220bc4d3082d15fe26c857e8beb18ac30e45ef8c5617d22efc6390c6d161e31c85868adb18e42b645bd8c46177a2d0c6230b4115de31185768a6b18c429a45ab8c6216f22d3c5ab0b4d16762d5859c8b1b16ac2c645738b5615ca2f6c5ef0bd9175e2f785d68b9317bc2e445718bde15c22ffc6170c0d17ee30b85fe8b8f185c2e345f78c2e17da29cc6450a71178e32286008b9f19142fd45a98b52173a2bcc5e30af1178630685e08b4718342d1400b8c66002a2d7c6330b5d15d631985748a2b190428a463b8c7e145231bc6370a2918d631a85148c4318f428a461f8c76145225bc621096d186630f84b68a73186425b400b8a72002a29ac535001504a627a812896a701e45a9450f89b2143a047c075011d082626e820885d301ec174415f80ba057a0adc05d02b5056602e815882bb01740ae417980f205e20b9c07902e505d603c81748a131364284437989b60de2072c05b01c9023603a808c811701d4045409180ea02421bfc4db06fd0dee26d837a86ef136c1bb437d89b60df2103c4dd040d082e26e820a8a17136428540ff80ee03fa5a5c4dd16952cb602e8b2c970b07245c24bc1881e00a22c4c6170b112efe23081a08aff0edc27a85088acb15942bf4bbd88c20c1a154c05f05512eee1f98bb986be0f42000c0a500012ede28d826a976b0d2c1834bb3804a0a5a5d8c027052d2ebe08e8144975b13b42dc4bab8386120a29ec53d010d2ea62d98542974f0acc2504ba58b6a16fe31985be8abb01e40db809c86870fac1a140938126157406f4ba3890a0d0a5d0c21700012e7e0168086971312140ea455f8abe024a2c9c43f05b5151e2a386230b260752034c05100d1186e31c861b096d15f659b859280c70144031456980a200cc031400180a200042f1857d02a6001c0018b88800301442a585690001156600580930ab214e25cec1bd090516c631185b09737047c0d145bb8b5216ea29ec53d012505060228199023e05025ccc1bd093d0216028809f010a018c2c1cb370aa5055e02e815682cb01c40b2453b8b06002c2f1853a972f145431386390c6d2e561d080ed072d15062a085d682af06e40ab46298c5618a22eec5dd0bde19322e9c6390ba52e4e27583eb0a552e460f282550465190e322864316e92e16191809c966f188c2a345a58c8a16922a8c6330aa116e625b8515166e18622c8c55b0a5515ee2688b750ab7145459b86428aaf2cbc2f8454f882e12dc5c285f08a7b155c318854e8a6f01d401e808a800b15ec2be85370a7a150c2dc800480cb156c0494005800a0192030c57d0bc616e2000c061000203720e9c1d30125159631985908abb1594311855a83a715740e985958a7a1652002c005053d2e3e23888988ac718c42b14b8d8c1e123a5c3cb870af52e2e318857a8b6718c42d945598c6615625c4c0dd00c2158c5c3c6310a8515863198560970b191430c414b80f2052a301c64702ef18e4301414b838205da0a1c1430026052a2c7c1cf0126163c3188556970701740e28157823a055a5c0c05d038a04740ac4b7f8c961856247853f8a7e18525bec4e10a522cc6598850496f713e407181f1043d143626d828f07ce0dda094c4db07661432093c127025213322a0c5410c5d2de61ed83f896ef038c1104b7589c214aa5b9c4dd03ce081a5a1c51507f62d0c31b4b7181ea2dbe15c839c96db13dc5af4b6596ca0fe25b5cb4100512da6276852a96cf10e424f4b658ba62d0e31c85e68b3314545a1859896c7136c0f480d3040d2d8627a83b716bf14c45aec4d90a19187630e84b68adf15bc2eac62b0ba92d6e190809c96b301240a245db8c8a176a5abc62b0b312d560ed809c96a706fc0ba4b5188b20f941718306969f149c24686430c8a183a5a6c6290c5617a2090c121023e0912102c4dd0409159e3068566969707a41024b49812e02640144b4789a6106c5a2c5150bea2d0e315863a9683048409184cc967f127c25481bd167b0cbc04e450f8a62143a59dc4d90a1d2ce6064813d00510e7e0de848087330e7c2618398966f191431a4b358c4e17ce31c85f2966714542c486170c792cc63128b2f8c8a190a4e4cb2f135a0e9c4e44b2f87520eac4d1435d86b60d740144b2d824a06fc0af4b2b87b20bda282c4d10a09) (ReplayFast.packedGroup 6 0xb8c2264b1d84e60b6258cc1350835002622e845705d1000e004800317c11a861e186a0960b0f9460c46a18d422c1463a46a1960a1a82584c35106dd1a8658c8b0900be016c5818b290662017c02c86af0d520e2c16982cd087210bc13d86c10d6a1aec19c84010d42105414785f90d4a175c1eb836e96332c24198805f00b601643578b0507321aa41d286a505a60b3421c828f0d820ce4350457d8afa0742580c09900be016c58083f2962b017c02d835707392c261e18b5f0786143c26f842f08721b0435d846b169d2c1604c805f00b60fcc27a8b0186be0e7227bc4f70a15055602e805b03ce0882002c00502a92be60bc81ef048114f60da8154894f14f42e644a389461464253474382c20b5c22a46c38c4217fc22046bf80ba056400f809c8d67138c282463785a218dc16a46ab877a1432353c40308290dae258836b08311a7e1eb8c548d370b8c18545b98b9217e2288c6210b8e0bf2283c4f9072d12de0088bb280431a7c32d8af7012e0254361869b0d7a12dc65782610906008412a846b04262c0225bc6bf0a622d7434d86bd09e21a7c0f28b270d721af4269840107760ef435586b30d4e0f5c1a885b9096e091c28885d70d2604c462f80bd041508be13581cb091d008632d8c9b012e025423e869f164e1afc361801f02be2bdc01084f505520984117850704aa2be458f8b191636119c1c48742845f01e403b8b15161208bc58e46c399361b0a35fc65b193610ec32d8c9b0d862c9c04a801f02be196c64d8af700f601d403c869b0d7e116c22986b90346069422883ff039604c4232848f0c26105a35fc6bd012e025435f847d08ce2c141098b248c2717bc3094b278cb6326c2178b270a161b0c66186ca964f196c64d86c3164e330e21a86bc964f025434f8af7012e1b2c34d86bd09ea32bc3558261090609542358b01164e1aca285c5310a1533060168056997f14c41e08b5c8cb7196c34f4b27812e0e041f583f304222c9a65cc5db071d32be04b809500f601e42608cae8e0304d40c746878e02030c3434cb587ae135465a465b8cb61b2c5b08cb8997b100426985b8997332e465dc53107862d7265cc09700f601dc26183f307a531ce63983f8996f30dc62f4cb583ca09540964cb3965e14a2658c20b017a0dca32dc65b0d651a362eb836e8cb71a3432d4ca980f601dc1e7468d8d1a32a2657c45308aa115c2404ca999421a9a649c4650a511a3634683db075632a42eb800f192632bc2568371017a2f3c1054caf8d720f6c1d5824909a2177c313850508661af2656c5df0c4e32ae270850499530924268863a8b3717dc2cd4c9b80ea01e40ee8c9a994f020c652c5150ae6042a651c403082d328603d807707c632822ecc59d0bb132861ac83d095ef2bdc00e80e516c21b2a64fc6210a7e123264ecbdd0349326e22f81a28c2b185431043bb877630d264cc6210bee105264bc5ff08852bde57b865a992b156c294412d849204b257bcaf70d3e025413083d50a361484649824b09a201ec03c826b01ce081c10584c90262114c64a81dd0c4217dc35c8c9708061afa64bc417086e1b0a64ac00f003e0512649c69b044e1a4a57bc01d19220392578caf702022bc2648c07b00ee2ee22a0c54106e1323e606861e991b30dc1b74b9789a22e5a645c1bf024a0562644c1b91909321e23885df0c8e31fa096c1630c6a1694118412b825604b42664c85823a0562150c31504e60a845d2cba505b5320e02a81170a69320611d80fe98ff13a42944c7d8c86189263ac05b18e931ee201841898f331c404e8077048931de247853f0c5931d602f839898e717b431d4c7180f2070404e409380a6024a0b2c119030a05922b2c1ab039e15940b24c6f816a0392636c44318d7094c0b0823e98d3096c0f7823e98cf20944138437103d06ee0dd826098cb2cbc2934c638786143a57dc21115f53186200841698bf0d441d2837098bb10a42e785f098ab0d4462a4b6586a20e942a7c3eb16ca0dc2288c5110802153a62dc513074a0fac5c98c5987f2315e2f6864c98ab0e945c983710baa1922629c13d040931460698206989f0d7c1e64c4d816603fa625c4690a5115be2b783708adb15b42f34c4986b21432623c5ff182931161ac8376988714c42914c4188ae148a61fc5ef0c0930f629785229877080425984189873188429f8490986f175c31d4c3589ea2d72619c3e306b20de2618c1e9048930be2e985f3082a12c41b74c2d86b20df2615c1e9041130a60f48206984f18d42f18444984b13e410f4c2386ae0dea610c5d506dd307e31085ff088d30761ab83788b0b178c2c24c1b89f2038c10f4c1989ba148a60bc16f04893056234844498270f9417183ca982315c431d45c38bc6170a607c3b9073530362ea8370981714cc2914c098bc618d2603c359079507660ec809c980b030c0854c038b1a0642600c4370a0915ae2d2856a97ff05bc2274bfd8c6a078c2d28234972f2e5c2824bfb82de08fa5fcc16f17ef07a411f4bf583c608d25f7c07300da2fba5f9c07300e22faa5f8c6290c092fbe19c82f897db179c1fc4beb8806111a5f4c1c1047609825f3c07501392f961f283d08c3317ec30c4be3808e02325f0c29f17bf2ea40314bdd89ba051a5edc03317b302940314bd781420bc401a8086807b00f40464bd587e20d7c1e54bd3816a)) (q (ReplayFast.packedGroup 6 0x2ff44ba88d7886e32b23aac2270436254a37ec4d511ae14c437e87550756239e3cd8c09080610dc5f884468f371e6c12588e88dfb145431085a70bfe1bf246bc4d511ce1d6c28a85a7046a079410d88d68eaf30fc20b426982da0b7403d82690ced1cc633e8621188e1d5a134c00d04d11be639884d7182a258c33e8bfd12c11bde37c86f6945b189c2824a258962111a50fcbfd0f75286e0e184a28def1bdc50d802301fd25de5fe8976943705e40db875d828e069a385c75d044e1c2a50cc8ff12062596269867c928b093c33e46f982da0f94186829104d3051c13481a680af015c37c4911844e1ea2381c1dd04d51be603d82dd17e61be20dfc125037e05e237cc26b036e05e400c855c8def004407f43c9844e251211ec0b301ad088e11387ac81271f6411387a280af02d41e483e505ba058403d817b01fa08f411d85230cee12e426c82d705d6003402d805d00be035c11283a101260cc417f82230e06017c02e8059009e136437b803501861a141138666806b291451d8a3d146e28fc4fd8115006a06cc18c809f00ad1bde02e805b144a286450d8a1f0186085c33342238dd61bdc5fa86f90dde100c22383eb04461822049c05f00ba016c02c804f09b20bac186827b1222024c051896501861c0e39b82270e05259602e805b00b202143338a071402085c4fe40a3948a290451d8a3713f60c4c051811503663302049ca2513f228645148a2d1462286c50f8115014e0c64056838d0366024a488c4d90dd61bdc5fa86f90dde100c22383511842181205ac0f705ba0b840b0807b05ae01f41808089016a065c33b872d09ae259426b8c670d021ee2396c8e112221e4c396891492cb30545fe895e8cef05a404e41978de619cc6338726816b065c05a867701ee058416b8731194a3054299896512c53056123824f0f69259626b863517fa178c60a8964994b01ec1358bf38382320400b809c92c7135c34089628e6323fc3c788dd12061cb626984030496307a33bc16100f60b5c07e816d0052059e398866b0dd6093c26b867d0e5902d60cb807d01ee058416b81670cee008c00b80fd016a05e463881c3037e13546678bf318ce09ac2988ca50436091c3e082270f3d32965fe86350f7e178c60a4bf389aa319c3de8681848e2ff233bcbf30a6619dc07f467d8806307a33bc0f702c201ec16b8169013a14c433e8c670cee1a043428c9d886e30541d58bf197e232aa33ec67d18cf135412780c31949317e0e1847e98bb2eac2524167832e01f407b816105ae059c00b80fd18e209ac29984d50a622ecc1d584e118be319c282862702ee31742ef4c5f8f321d6c3a646fd888e12cc201823511c5059e0cb816100f60b5c5f985330dfa00a40b3809c98bb111c2018c0991c6092c3ca46fd8dee1be437e8c150a62181437f8629075633c25fac3ab074a243a5f9cc8104d52ece3aa871a8eb7239c12587988eab1e7412588ea8e3724ac36d89288e3310c462e46e58a3a327236bc4e917651b4619083f2800306b4000469b80ea336a348c45b199518c61f2869a8b2711743184317862e164a16cc30f05b11a2e2188c6082bf071c0af465d87ae317a303c09f0c0d162e123858a80e301cc289869108be115c36883e100da01c433f865d0d1619e2368c45d090a1b4438c407380e6115c36b87590d22116c372813500da01c4372824d0322163426b85148dc3004c00a86a382ea026c1744003884a000a345cbf3026a1c6a341c3cd099609122c5c06f00e22fd2039c6d70d221a8c290807300da01c4341868b0dc21d5409a81910b16172417d827b04fe33e4399468b8d22135c36b86830eb61a2a601c32f03860272345c06d00e21adc3458cfb0d6e04d43454bef8812307a3adc45f0eb230245f94683849e0934341845f0cb91b863ad845f0dc11d3628a857302111d2e21b8b308daf1a4460186a30dae2fbc2e38c0309ae1884127824d0cfe116c32e4729826a064236bc6a30a4201cc03680710e9a116c36b874b049a04d40c8858b0b920bec13d827f0e5233e61ac83bf06ed33c621b8caa980733c435186090b922fbc358471d982a135c60446db98123052351c6a309ae1c64230845d08b21b6c3ac8755049a3024678471b9806182a368ccf900da01c438e86d108ae04d4126871b19f706442c28bf299f3117c230871c8d4733e434584610d4533e626b806d00e204d41268cf79666064267ac1ef043933ce1d8837699e301cc0388c1499df0ee41cc4ced83720572675c0230022051a674c11d02b5339e1098be099cb02940014ce38996088223ec1e90481001619481c3089611f2001c0030009338602480d699bf09fc63d4b0b849e094444e4af195e22c2a042c02d0109337620d8613091d336e02c863e99b3045c0d9815299af1df43c1827f0efd335608f814499a70d641e64b3189c22cc42934cd187ae0eac5cb4ccf8a66129216cc27105da0b62666c24504c12d4e0928b5288f71d7c3b781350ec111e623c809b08f5332e0b781a098bb1004630846b18b933260dc81588117011c045473b8e761c9c1d487228e770eac1d3873a8a7b109429e4cc7897a12e41d04cc58ba6179c1fe4b5f8d4a1964061868e822304445af4cc387ca0c22657c4f904493156261837897c3045c0a94bb388d6109a5d0c4c709820e725afc1b317412c962708526963f) (q (ReplayFast.packedGroup 6 0x1d743ee827f09ae093c06187310b3224344ac81e10c7608042e489d6921b09fc11389e712ad1f76299899b0e62089c49c475d89ae19f45f5824f0c0a18242f785c913ba1d563e687310de7089c3d043bb91021bf426b816105ae0eec3e9824f08932fbc4d843bb8dfa135c0ee853302da05a40b0803505ae1d5422383c5121a11243ae824f0f521fac0f086f306a20eec3ee4449926a264427684488eab1bf40ee853302da058401a87550eba093c3f8873112211d7626b81dd05ae18ec61385c908ca015c198831d05f20ba403e80150eb91d5629989950e62089c49a473184b609aa224c16108e211242ff864b0ea91bf60b0803505ae1cc44e386fd1245273e23889008eab1d54294492385ae05844818beb0bfe192c0ee85330eb2240237ec035139e23d4491892903ba14cc135853304a60eec37e492384fe0b5c49189e783ba14cc2008433082a17c42fc826b165e172412982f718fe0cc42328056939f07740b082d717d6181430485ef0b92273c4eec27f19be275e17d813100fa069a4e7c2d702c22fac2ff864b03ba14cc479875988e21d624e3c1dd123a14cc0b082d7123611c422485ff0c961d6663f875584a609aa399c4a909420c745d5473183ba14cc50c84d50e62259447a827f0c76172417b82fb066201f425481a7085e04c45a3473189aa1c3e48e8bef12351bee4cd83ab13191ba61d489aa8db70e8c361c52f0cff10e459d466993b60e944e54663986e0dd20dfc78d0f2a09fc0df465589aa307c33e84091235194e1f58c728ca309e419282e880830b2c02082d28c9f0ca4241458b874e1f6a2b5c3a7138d00d601a8166888b100c134cb45082d059e1f282dd00f6302c0ee84bf0342068c11f808904ba027400c814680db100c361403587ca00d40b3806d02c20b5c327834b04d101b6037806d0eb61bec33f87330e1e30142b5858a84d30f940b3803502c20b5c13484450c9f1944223864e8ca3135c328867d0db61d62328c24f048e19a2327c6630e62092c374444580de01b437d867f18ce1cca134c2dd0a6609a20b3c3e505ba00d40b0807b05ae111c22286770caa194432981670eaa193a222c44504761c0a4dfc2270ec526ee113883892ef089c41b497587f22d3428247318e62259426889208e9f134426989208e8b1d3c1f5874492e3134426b86fe92df0efc286496d802a051a4b1c37506de07fc1b5495581c633ba474c5e30c1d1d6e474875a929b13d41cb46f3881213a437949458bae17e2493c42f1955247e235843516f9245621b848e921b096c57c48fb815206bc2c7475589ae093c0618755183e187c1d584b11819239e200843119312376308848c91af13a423585268feb26fc23589b88fdf0fac1c747bb849e1db23dbc46908e226ea1b1c363099906fe20181bf08291d2e26c8c3c8e0714cc381472d868e0ca4667471b87560dd2223c4d918850ff65a683fc847b14cc13541bf987e111a0cbc4bd181500d61f282dd02c20b5c01a83cd189e12f422281970dee317c0df84d7182a08f2379c6f3089108f61f2816105ae148c298871b138226fc4d089ab13660ea446b41bf91ba1e3c48188fb120a092c23486db15ca0fac47e4197806a11140df83e5079a132c26184bd189e0b5c0cb872d0dee08f2224c40908e2112211ec1610a4614c411e8247049e02d43db87bb0f7e1f041d283eb08d21d2a11ec4d50cfa08f412986db12e2095410e89548f730fac1fc472d8dee13541f2816105ae148c298872d17662fd447387318cfa1cc461346f78a661ee20cbc035088a0f941e6834f189e065c3f788e90a6614c43fa84d50dee030c61b890c8def1f9c1d286f6921b19741b883a713cd1fd626a89d7138e27644e683ab11ad1fbe25e87b987ca148a0cbc4bd0eb60f940b085230a6614c40cb47558cfa1b6c4f8471b8cfa1b6c4da423d89ae19f411e871b0d3e030c36d87ee8e3719f436d89ce888b0f941e684bd0a46132c1338240832f065c16b8a190e3618d42ef85e30c4e1114493890d123a13841d38c00888b19f4222873188d2247a38ec5ff0c9614a237ec9151206316c48646f38bea1812134c1dd18b9065e26884d5120d028e2358c7e80af0774667403585ba058403d82d700ae00d40518bd3037e2fcc0cb80b50a6614c4134871d13d2089c10d894c84d3279c113821b1295065e16b816111c21e4c47e89150496135429986db122d028e16e80a305ba058403d82d70a6621e40cb8676847b19f43108c4713b9065e26b8673049e1cc2051c07b0de619da01ac057006a0b5c0b080f70e5a02d405184d717fa25ba05ac247049e1ee2051c4d70cfa2ff44b6403580ae0f940b082d70a46133c01a88fd134e1f444a289aa806b08ec02b82dd00f60bac0bd80a305fe19dc07b800d009e016402e805f0de619cc0cb823d018600d2051c16d047603f402b80b507ca0b8403d82eb02f60c3405182910051028e07b800d009e016402e86f30ce6065c11e80c30145015e05a826900ad1be62108b308def1fd43fb87f30fbe0fac21a846b166109a6134807b05ba2fcc37b82d701ee05841a586f9037e2f4c07b81610dfa1d544b18247049e14c43dd87bf193a1f024b1c4d501ee058433e8a1f018614c45fe861f0c4225cc2ea85ff075628941b847558eaa23a6123824f0f791d5626a8bd301ee14c44bb83ab0eaa) (ReplayFast.packedGroup 6 0x59c01a82d70892135c12785150c4216342ff82f5117e14cc4d8813500da1114232842f0942072c0c9808312fd195617c819306621952224c89311fe094426984488de7089c4a046558396128a224c9cf00d9059e01a81670ec211243e587870fda093409a85c584fe135430f85ef083210043f94449806a040c0b3876105ae19543b084d505ae171412686210bfe14cc63484490afe19a617a87ea88931354126861f0bde1f1c22487a1080604d41b581e1175917163be87830f121d2c1e28c690b8a090c3bd864704a613b429484710f09195632a824d18d21bcc2bf89108cab31a436d45c58be61bea285c4c50a1515fe13f84d50c76187c33e85c90bde0bec0c28cde82cf00d408181670b8a194416b86690186093c26a865105ae1a8c32a80830ce627bc297863b0b92175c17d82f904f60cc421c857f059627341d1835106e119ce26a827f0ce51a8e26a88bb119e234c13f863b0bae0dd41b983a3069e0d444a688c48cd3030c12784d50b961954041863b0b92089c17d827f18d2254a32ac99318d219a22e5c0c3049e135445d88cf04fe18ec11385d7114e0dd41b983a3074e0d3c28388c48b8b0b5c33b4513933206fe31085ff05e9059e0b38103006a06fa17bc0c3049e0bec2e285cb0baa15cc1b98c05069e03dc1e641bf8186093c26a85150ae60bdc0df85130a361a8c2244513837e093c06185330caa112626a86210bfe18ec2eb85150b3a0b5c17a8991026a1114100842f096a0dc41d18b3b133106fe127853309aa18842ff82d7089206fc17a88cc837f13540df44498c4217fc16b82f511710bde26a824f0c76175c28a859d0ae6030c16b82270892146c1e2824503de0bdc28989350d47020c08642f789aa0bda224c4d5049e14542ce80c3044e18ec2eb82d70892144c63489350cab1a0c04189588aef0e9c1d589c48a27135409a8445040212d428183708893135412782270a6631a417bc8a3114206fe13f81be85eb10242388440837f100c31d861f00da17242f7846505ee248c20a41b18e962c2a0b3c103006a08b416b8167078a090c12981bf05ea112426a81b10cf906fe26a889704a2321c48d4167820600d411682d7037e1a0c07b816705ea06c4224c2510ff50bd626a889104a21f720b3c4d511e2225c1288166836309fc26a863b0c3e01b42e485ef03620bec66f8083010204642bb8164837f1fec1288654820700d416b8161020606fc4f4878f0fae144c3bf87c30fa604d45f586050c1617bc2c68c7b05ea06420dfc10307aa1d2c1ee83df0f9a1f2c16b8161006a040c1ee83df0f8e2fac305858d0f1a144c27e85330eaa1df40e58700820700d408181bf0f1e1f5c0b082d70efe1f4c1268964837f040c01a81610d46135c127844909ae058416b81be8d470b5c01a816102060412224c8c113021c9c4d941bf849e259422441059126094450c4103806a058416b84d5020604140df87f70f321e1c3e587ed049a04d413f863b0c422d1c2eb85f7085e258c1d1850e837f1a8c26a81bf17d62594302824d0bde1df437dc47b19bd1b862f78cde8d4713543c687790f2a09fc5f586050c1217bc2e48cdf05f6063438741058a66040c26a803502c20b5c08287990f0e1f2c3f6824d026a09fc28a863b168e16342e4842f031e0bdc0e58331095104160b082d70d46041236dc2270ef51a8e26a81bf12ca2fac126860519ae17bc35384330f0906fe3c1824d17de1faa082c1610f2a06fc2198796820700d435186e102c2035c37d8103020a030c12784d50e9a2be422383c517e619a413f863b0bae1b6c1ba4669917624e409a81e1178d04160b082d70186093c29984d50cfa18ec60f85d7096210241b883a313da30d4334410385ae19dc26a82d70e1e0b5c1288b0b112e22442238beb04fe0f143028609112a17542e482fb05ee040c0828af307ea0dd237dc53302c20b5c4e38a310186093c26a8af917660f1437d827f044e2fcc4ab894a97e707bc12d82408df713f426a86fb17e332b421989969767093c2918b4d897a0f3428a80f7166315cc0834af9919e264c51fc083147714542b9810c9463030c127816109aa19f431d8c1f0bae12c420483710756276a4e3c9c70cef226c1288676938f1fec12884d50e1f19f4387474d91a6266c4f78727826a020c67b467789aa19da351c023004a1a8a33bc89b123a23d413f80830ce718ec2e482fa82cf020c3a64035938e059c4e382dd006a01ec0b486730cee0f6c335809c8cef19cc4e3816905ba01ec393809c8ce7271c03d803505ba0f5c1ef86730ced28963e289e90f860f643e849e987b60f844bd47c587ba0f5c1ef87c4938f27a44e34a1f808a02324f4c07b0a66077439882e9003619da4f3c7d907c2260a4eec98107c21f5a4ebc59b04010eee21986b2806b00d41dd89c78a66077439881a103460ba40228027028d256607b8c6692af18ec2eb871a92470cc4217849e921b175c1ba45b999be16e417d48f3826206823eec8f111e61d76238806c8e6733141ba4731863a0ca425246fd86ce03f41e643bb8a660774399875d07761bf40ee85330fba270439883c88fbb135c0ee853302c20b5c33e8beb049e17fc32587590fa91d760ee85330eba1cce21c87328ebb0eec37e81dd0a66058401a82d70eba1f743fb873104451f761dd803503ba1bf416b81610a66)))) (q (q (ReplayFast.packedGroup 6 0xbd44f645c58c1618242b985c905ed14e626d83e3181611742c441bf837e1d840df85c5006a136c1f185391815171616b803506b20f8c1e680f709b6302c22e864f09a2094431085150b8e15cc40b82f784a217120dfc64f006a195426d83e31816117c16b81bf05ee19843c242f789a211c417b81fb00d91986126813512ca0bdc0b08c69044e1eaa0dfc4d105ae1e0c12681be8cab193c01a83e306b20f3407b82d709b6302c11384d1049e18842ff82f50a2a15cc2e3845d08be19544b2816118d219840c388a48cc3089c49b4655932217144664187849e18842018105010604d421781868c9f00d41f184db1816117425a864f006a0f8c26d8c0b08ba117c16b853b0cc20f643c086550fc919863e4877d0cab04d417b464f806a0f8c26d8c0b08ba117c29d83db07c222d409a82d713160bde21982f705e9181601a85cb86b225ba2dcc63b010615c42e485b88b8b020c2dcc2fb02160df613d80bd06f916262bf87cd07b21fa22bfc3e107b6263a29dc53b07b20f6c3e3453b93120f843f144b5896a23bc1f08792896b0f641ed878c88e70f8c1ac804d00920df202bc45f00ad064617a86030321112634685f882cf149c0b383f686ab09fc2c2419188e213a4293416584fe30ba082c24d026a1112038c70f0c9d00d6038803508ba117c2908165020a26044ee87d71182020c4d98135049a135c310863b0b1215c40c881610d0603dc084410580e204143b441878b12171c2ff819305f211040e5833108ca128a082c165049e135c01a845d00e20b5c0c38105026a0d54127845d13d2135c036847112fd061e12784d7030d0d561f080830c4201b422285890b8e1194217865485ef18140c6c5ef18c1041622f845d049e135c16b88b307c204120c3c97d07c218d42f182f51361059640c8071806a1174328845f05ae01c40b287ed0f321e1c3e58135049a0f742e2416588ba117c28c83df09aa05940c380c3049e063409a82f70c4218ec30f85f70bae2d5c10084b3096a105c1b8842f0746140c59d899a85ef093c1ef8448831b093c06183df0b961a8a0c3c3df0ced05961ef84d51326247446780830186093c51d407185ae061c038824d02ca0f742bf818d02ca0f740c38071049a135416b81bf8c4217fc334418d82ca061c038808301860f7412684d51475059601a816508ba1d9a0b2c18700e200d422e852105ae059406183df049a135433e863b02c215c4366868282cb0f7c12684d505ae18842ff82f5132101c60c380710069020648685f880e301c422f82d7031a06fc040878505ea18142f786fa810309fc1ee845f0a4208b416b80c3049e0bdc040827f07ba135403686210cfa18ec23984710bee175c36e8cdf06e604cc0b2835306aa14ea0dfc4d508ba117c45c877d08e20f7c127806c831b135422e845f116e1e0c46683dd049e06fa0c3c03505ae1bac40f866107ba09fc2bf818d17d6061c0c185b8831b09fc1ee86050c1217bc2e48cdf031a0bea375c53900691ba61f585268cc3117440b453988be1fea278c3d70f4d06c60f084f10a71024e1d58912806b06c43b4809307ca1d2c01a4105917a1d7445f4035806a024c1f281b1020a093c33083db135e302c25c874d044e24fa330c4d705ba01ec16b88030cc21ba437589c08dd30e8c1f282dd00f60b5c3ac86e90a66302c4d084bd097e1d54385475989ae18842ff82f5136204d428184448cc3219426b83e505ba01ec16b86610dd726dc39b813500da14cc3ac466189ae18842fb85150b1a32b421784d70696218409a806d18f6119413d86610945041616b8035012606c41f282dd00f61bac47e8c0b07b6041425f8161047e1c9e12e809c8e1f2e6425446db973a12a22c2c4d5191906c62c281b101260f9401a86db0e961fda36dc3e50db60b743878727049a04d43a584d500f60b5c34287e90a660f5c0368759888a11942178b5509411c9e3a587888e1f1d2c3ce46db8e961fc2330c30d039601f40c9458583621dcc33081b1012600d41f2870f0b0a093460584b90e9a1b6a2c2c3e50b0a0e8c1d383ab0fb60d7c3aa87588b0b0b5c393858507ae1d6611387a68b0b14cc26a86210c3e17dc31483bb0f0a04d41a585848e1f302c38789108cc306c43cc81b1012600d4299879505ba01ec16b86610f260eac5aa834b08061d64254842f08f6105a3a6cc6904b61d322c2c40318f6105c13d842f061a127c254807d08ca072c220858503251d6620185f10bee178c316844108ca249c24f470b89fa1c2c5aa826b04ba31e23aac4f901c60e6a380c07d02191b3607b8106836300d404981b10186093c1ef84d507ca2d346054673966214520d8c8230a661d541ef84d507ca0b5c33981b10e0201b2339c40307be0b7403d82d70ce609443668b55171e11042ff864b0eb22262339c4d505ae01b430f86290ef20eac3394779877620823aac2d707be135444b82510c4217fc17a891a8e031194380847112491c3e634825b0e1d1d365a98cf48e4f31a412d8c0b0e1f2d4c25c8cf48e030d2c5b3467388e2244a224c0830ce5059e198810388ca127a049c1030892059c3e2878f07aa31a422380928893059c3e289e882cf059c3b4803502ce112446089810106240c08182d7136604d426b824d0a2a18ec2c685c903260be40e583310e022704297843909511c0663483c88893) (q (ReplayFast.packedGroup 6 0x2a40e883410b52165a1c7c31504e60a721c5c26f06da0a12199c3e319a5005e35483af002e1a3c02e805b0cae086c12986af07460fac5c9864d0bda0fe41ed8658802f016c02c80f5002e003406b86af01320fcc02f805d00b60d641f183cd0df21a842de84eb071e1bfc1d48b2916422c0c1c5833309f61b9a1c7c6a106b20f8c1e686af071e1a14350897101ee1abc05e83db049e19ca1c7c35907c60f3407b80bd07520e3c1ed824f020e15b41fc438f80ba2c8402f8b29071e19ea2dec6a10e8e0d6437783e30b7a0f3237cc35901320fcc1f183cd0d5e013c1f586ef197e16f43a3466787b2177a2dec4fb0ccd013e34785bd009e195a321c44b05d1013e02784fb802e1c1412d80fe809f013c2de86f901320fcc26183cd07c61cec1ea86af09f6094c1fc86430bc913ee27e84fb0e0b017402d821a8cd70f5c1ed866a8df3013c35483eb0d5d199e11387048caf089c34b438f884a1be2199c33316ea084c1c745bd809e0ebe357833b0d421b1a19dc3eb0d510cce02e805b0422083c57e404f89be1abc27a84f912e2249433386ff0e1a1a14127868507b60ed463a83e90cae0da41c0804f16721c7c6398b430b220ebc19d833304b2095c2de80648ccf249427a897109f21a3c35782270e120ed433383db049e23d413d8707080210cc64c4923802e003449149258772181400b800d01ad248e06b80f486eb0f7c1ba45418a82141248ec74b026205840d0491b88be14cc0ee84a09223174c584490d87862db2481c1cb04d523fe3a8816f037d1d4622d8bfe8e6f0e0439d8737074a1d4247ccb73028d1c6627487188003084c00045dd87ce1772297c5310a5d18c622c863091eb0f8c62248f189a631ca29ec20f19b1018621280610a7923be01f8b6a91bb0fdc62b852a91a7134c2ef48d183ae0272467c24b12611b6e36d849e919b31f465548c9834e06940eb8178861701d403d830a918b01dc03d83d086c707cc1b148c189f20e7245fc4c90982087a3e6c4e10f9914965868525162122ee07080ba86c313e41b048b9825a276245bc11d0c0506f623b81bd0949063e0b1818e916b01dc03c82449167279c1eb83dd131d14962928b0e914f2eec1e741bd836e06f422740ad815a037a452c1dd034d228e0e08178914313845cb47cd89d61f3244dc0e30c0630940e281588cab19541e848998392120a449c2e1060d0d8e27c836282e7114c23b8172912307ac0f6802883e707c40f94617808e185a0f9c1f300511fce0e381588fdb038c10d421d89960872340c4d70d011fae1d5892c8f1b13843c642f7849a0bda3efc32b05a51f7607782cc8f9b13a44ea47cb826a20423e4c4c516b9110620184408f8f25dc41147c5905a089c40c47c388d231dc65547998be623723c7c4eb071e149a3c6c4eb09da25223c2c8330f07089c40f46f38de623fa3c0c3a9133d0f261e489028ef30eac40c441989a610622eec45d051e2ed21c7c5dd071d05fe234817e8ebb32e4312475987623072301c4f916ed060e23486a30c06110a0bfc43709a605fc2ef8635088a18442f1848f02fa1d2a0bfc17f0c2217cc0bb8ca303061d2a3abc43310ed1b8626986e08eab141459a8ca28c1f32cc307474f8bde1a2a094c531025115762ae826a8a5b316429541898e96180c296417f8806123c0bf81890eae1d2a38ec71d0e97100c221471b968a1a9a385c6210806325a37dc34501391b86370861e820b134c08246eb89a6111236ec9450835059e2f3864702cd0d861b084cc8d9b17541b880bd040d059e27583eb02cd1aae1f588d687f719342f683fa8d4711a427685268d1b177c32385268b5b0cc41f483f68a6b0d2424f42878a6a16b4143468381c632ba33fc4e709c6250a33ec4ed0a5119de113882c8cd3089c418466185ba0c1a32ac32707e5193e1eb871a8c1707d411f460580b6016407a45b98812119c22145378482090c03c81f483ef01dc03c824283eb07d40fb80288a5f0f0459d450786ae33ca25ac40908e231b463f43fd88d610d424643bd87d60fda17cc33901060be21ddc537059d0bde09a8b4685eb0ff428242238c6a061e274846b07d6319201ac035077a00d41f18359079a03dc0c384db05ae1814605845f04461e6447a84b511361d3c12885b88447136c1f18c0b08be088c127824d0f0d088e26b83e306b20f3426d8c0b08be03dc16b82f50446266c3fb88d30b1216e2111c3590ca20bdc3f687cb07b20eec1d183a90fbe141c11143bb89ae177c31383bb0fe50bde26b83e306b20f3407b83db05ee0e8c61980bd0ce50bde26b84db07c6302c22f835905ae14bc31d85710b920bdc406452f89ae2fc44c942f5931a1f9c17a88c88833093409a8418830f00d40c383bd8a5e0ef433f460986b21aaa2e3c135100d17165ab84b3040114e612687888a27093c126878286fb2cd428241bf899208fa0c3c03509b60b5c1ac83e3079a03dc605845f08ba06fc0c3874f0f3a23e444e8b0b05eb0f842dc4187837e00d41ac83e309b6302c22e845f05ae135c0c387890fe2093409a84030b12187c4b2837d02c2078463487b0830f06fc01a83e309b6302c22f8811006a06fc1f184db1816117417a8539049e135c16b818709ae0b5c28944198c3e0df65ab85ef04020df420c42f58a720d641f183cd09b6302c22e845f01ee0b5c46889950b8a) (ReplayFast.packedGroup 6 0x1a1c26c84dd1256136c48386ff0976145c267851d04d624643ce83d70bc20e8404e872718e2097c475844f11b624a423489d68743137426c892b09b6241c1eb8921085e12ec28e82a707420fa419383f9089a17ac49488f10dce2c2a222c561015e1a1c042851709b2147426e84a5088a1bfc337c26b0bc3072431f809d065a0e82222c0af09b2136c43480af09b2030c3f88445018602bc26c85bd87ae1fa2222c1ff03fa0eb421784cf088a030c28b80850a3a1294057868709b21a143fb8517123a09aa2b0c4d9015e243a1d6c0af1606145c042851d0952276401b83b915bd0e8625c84bd1729031e64d865a815f02bc1dc80c6815f021401b80bd0cde031c4ce80af15be089c1d080e30792030c3b143a1897212f45b840af953e2b4c28b826b0a3a13744ce869315be02bc31f8ae1094a122c41240af897212f40578396833b2cd43454085806e021406383b915be13640ce868715fa258a0cec99d15bd031e26e881b1212030c3b5408584c6031c01b84dd074203b40758a11075a07fc53789090286030c0bd819d010a28ba1d6c4dd10350e8626e881b097e12e410f84d909b621cc113893d01861e92192c2b7074106f61928a7b04262942063c263097e306c01b84b9097a1b94063802f07722b4c57980a700c6150c2d980af072e2af40de8327071e2b2a192c211041e2932063c3b9097212f450880eb16dd00de25c84bd074627745c786ef064a038c51d80c7006e02bc1cb83f1037b13640de8b55087506f628b84d90a3a09ac31f84a5087502be25d851709b21474153843b013a2d540de826b1132129201bc0c70dde27745c7832501c60f241b680eb057a28240178067074627745c786ef064a038c51d84fb013603ac1e4836d018e0af450482b3155a12f425c83970a2e14742a185450b6615841c78aaf078e298401b8a27060216f4046809116aa01141358c71034100de05784dd020200dc0428a6902f6050a063c6ef13ba2e3c19280e307920db41d18a3b01d6145c28e8a1515ee00bc1d68b11164228cc04f80630a8616cc5878b550942031c13543c989b2136c43484db0cee136c26e8818875b27745c786ef064a03ac50a802f074613741698ad9072a029c571806307ea15242f089e907590c9605e83a3097612e428b851d097a03d41ce839b06560fa45cc86e5013a0abc15a82b9169a2bf4559836d064a075c45a826b0d36094c638844f11e60f2245acab30a3e136c28e830d14660bcc427432589b613740a1832514e51b9625f801f00f2003c03a88b50dca196a5ccc4b9097a0e6c1ce832b0a3e12fc60d825f118a0272377c6ef12112e3e1d1866e96ef0a9c1ce46ef8dde0eac5814b75814e029454e4b6782d208fa2e3c5c710e92d3615c82b515b11bce26d885e831b07f40ff818d0c3d14ae0b78c688793136426d83c9136e270c33d89bc879313841e484db09ba1bca1e4c4db09ba14ac32385f319460f22598c1c504d52ca65d4806696430b44169830317c52c4615582b315652c3e5598af705a62b0c1a6838f05fe2b3a586c401193115a6053856896071364487c4dd121d19be579866e921f243c26c84db134a030c3f044fb95e612e425e84fb01392bf628b851d093e1c3c57984b9097a2cfc04e832d072d2be628b851d06422cfa57bc4b9097a0a9c1cb832105a51a1e26c84db09ba1a1c39c4a3b897e28ea579c4b9097a016c02f839c947722d457b4a2d8a2e14741a4849f065a0b4a4eec9dd133b267426e8a2d0186207c518c433104128b63b78a1988661dc24f4c81d01861db24f3c75710e927764ce84d909ba209c061877693b313644b1499d89b2136c43088690866218a484c4db10b90e2e01c838a8fb7147c25e88c48ddf136c26e87db1212030c4ce466f89b61374391866f01861bba11ac1e302c608d24ebc4ed04aa092c64a49cf9896155c65149cd82de05c40a249c7839619320c7c249031d27166178a2c933707ac102436386c600a24ccc357132713e4071839c931b136c1f18522931709540f28230888711a4221424388b605bc121823f09920f1c22949898602010c0474981886211ac2748b4e843b130c10e40038636000a4bfc09f00c525f60e1817892ef0f9c1bf497189aa0f7c2ef40618636045c137806092df09bc08d831b00c1258e06f8885111e10c44454959910a1f2c41340df81be220c21a887e81bf10cc21b8888816302c406f4957847602e24a9c273062a0a7a119c1e50465046608c817d0ac925364eb8b18864b07fc40c4279864a09e4154494b82862ebc4a0c1e70092081a16cc48d05b2110249cc26b126314640d0492d886610aa493c45f0341149e1718be487db11b41f68526924b071c0ae455d8e4e15745fb491d88ea1872481c0a50afa018a187c30f068122de44880290192081a44dc1e7116e226a47dc4d3172e12ac134479981a60efc1bd4747899613141cd473b88d21e64651471f88d6318433d85f3045f094c308822e8e171c2c625470d84be09aa385c2531205186638c820f0cf5109e30c84268e1311945be47078626045447d47058bf6192a37cc2e707951b9e234864c8d1f045412b86568cf7028c2ab868a8ce7092c2ef465781520c4c2c7464d880617dc2ff891d082d16f6180834c890f179c32383f7090e149a2cbc4d30e1515b60d68ce489f72d6c18f8396875f))) (q (ReplayFast.packedGroup 6 0x1cac22642ef85de181a220cc3f0881171e2e3881c9787147428b849e976b277c4e8869f136d0d8627c839d1742132c1b0451189a613544db436387ba09fc288436186c20d8a5d9c0ef040d2ec612586ea975f0d743cc436786ce0d940144bad8756219a435c3a7075621aa5d4c5bd06521d425cec24b048e1e725ccc3d907c21db25cac16f0b01190e19486428adf01e46014239847215ba2d6cb510b5a304a59ec4db1679286650c8776971f0d7c1cd4b71881e0b9c22a48ab84a222aa449c28911252dbe418883b075620b2594cb2b00662ca2040c3dd04fe020445a408b8612022c1834715877e1c525b5c4d30ce51c6e269871a89230ce4248457d835a02a42be856881af009400a80d6962b135426b881891c3013c58a48df898a0e722ecc5d904011efe25082c7094904ae26284bf099604aa3cdc79b048e093c3df4793849e092c46f40b5816a23843c94b4d81fe0f42470c0b50496238259ac25516d12cce06580d10051041e12781068e0b10c438241538366054a374c4eb0dd1178617085e08db3138c36c4b1d862a2c72579c3bf15e524a62998928964f0c445954b2588c22c12493c1dd124d25fe016897e93330ed44cc48a588be2292590c3e3180d23be02c88ee82e7115c0b942f987b60be2449c3e511251cb622e872c821f01245b540b1821e02c258fc4c319c51f2629887c8938b07140ae450987b209fc1d589c4881b034c3ac43b389ea0ecc2844287880210341434b0f84aa247a581c3eb04aa164257bc45f03ba2674452427585aa09d41694af381a20a4c1bd4ac789aa323a545c28b06ed1d763ae850482cb0f740b249f784a2187a1bac0c306e9041e06183df020d27d609a8c608b37105c2cd822093e727cc4fa847113ed27ce234846b13e5064e128808307c22ccc0c947058802235c38286d694c3114c22681c30901183e307848c94a311ac30946f587ce0dda110c1e3048e080210fc21f0442071437a47c98f920812526c25b03de306a517c3ab1005289e1fa88d693d31fb45bd87f293bb226c5e5434186220d024e6c3ff0956324c22749c3874a0dba4cec143028e117c5cd463d978218f2353c251049622c2331c4d50cc51a8e35185570d4d25de234874a9283096c075821a927b2f7c1c745b982c616e2496cbab113208fa495c45b088d049e15284f906ae136c14982af03e617ac3018127005124a622f898c924331345dc491d8086023248cc459163d241e208857891f3008c008814491e7116c0b781a491e30ce424646458a66117c0ee84a888ef11dc32248b584fe1052453c941179500fe024803f01e91f4e01480c911f11cf60f386028e5701ec193809c8e53146413547258986132c10f4613886210042468613082908d60f1824f026a08d40b187290202080238bc25101060f8467b4715851e25da388c53318311bfe0b181e504aa0924118436f86a209fc1ee836e8b7b116c0b784528af30b8c5e144a78b7a0f7c1ed89ae83a311e4240832908a5054e10b8152835706ac0e8413b8066129a053c1170062029c09d85790a951bd6093815883a305f40e846f385d20f941e6412b825605e2378c32d05511bbe02c809c88970c8c1f940a7814e018a0dac44b0905000e0da80028a8f151c03146ed989a0de236cc40112591b560f98c24894f029c25382ec8da72b9c561842515111b3e0268296861f012c06b42ed85da0c3a33ac4db00262ec2338c7f1034919b601b84d90cda1bcc1d3887c8cdb136426d83a5075221a220fc389070a296a20ec41d083e1084563441d9516107453f466587ae0f6c3b4465f8d2602722b7c0b701fd13de29083ce8207040c007801f0fa61bfc45a410389ee134403d80771942241c3778c9b114e197c2b7835f07a60fa433281030dda1bd41d58710820701ec03b835f07a60fa464885210a66328427b84d1085e19c433683ab0da602bc5a186470662040c5924671994213dc268872b0e2e23cc36c466d99422462332cca10cda246433a465f8cca093c32f46658cca0944367456f89ee328448386ef1936229c484856f0ce21cf437846719942229c33886d50e7a1c9236ac4d101861b5465b87148ce33284338873d87d6246236ac0c3186e197447986d48adf1bd4395873d0e2e19d436c8351018615bc478491989a21c4663983d907ae1c42487c07b00f218f2484c909074e0eac39e49098e4a0ea4395490787ca1a4a479cc1111e3093404180c3021919b6650866d075619d2327c27f0c9d236e1a883a706e122d60a28bca914f229c1ef83db0e55229e33683d70ce9197e126865e8fe3003c00f8146823302a408c47d38cde2c9a37fcc9b0ddf037c27b46e780ea01e42c0469b8ce6191a349c09700f601dc453468780ea01e428c81a480db134c03646858902114227bc4f70d95142e03a800f00f2007c0a3819e89ef10bc27b8021012a10bc27b807900ee07dc2858ccc8ab303e407d85588cef196c337c07900ee30c2305c35f07a517ae06580e1076a03d22f0c02506ca03fc5f2437d86fa1a9a2dec5bd0fb115861ed83d70fa514de222816d0c15111601480fd0a6d0fe60b783ad811a06921d0cb4b185201244e640af84a20f6c2ef4085888a15841d680af010a00dc26c84db07420fe44e180c30ff10fe62b083b9006e021405785610d0e145c5698a9f15e6122c3378ae08743) (q (ReplayFast.packedGroup 6 0x3b45cf873f05a60cac1968279093e14841e5423d9396276c32e89b0831f13f4268843314321ccc34d884682cf063c12f816706c21f8c1978448831f037c1b0842f02ce063c11e84950a66040c2a0850f08930ca4590418f893608f20b3c36101be040c0b388a717962dcc0f389dd0926094c12f87410fc611d41968329085e191427080bd0262119429981451122009c29486470c92161c436818f08ba0a5c07782ce831f10bc254886b039611244328961031e22f2249c7031221059e1b080df0206124c12f87410fc60cb4197832912aa10bc3228745085e1914299816708ba2342249c36101be14cc08187030e8a27a4249823d0a82125419481668ddb0f940454167852a1bb40b3886b87aa022c29d449389260d2c5128167852a134421786ed0bbe23040b3887486c30d8406f842f02061d04435433386660c9c3e9489188661d5c45b869f10c51cce3ab8b93116d1bb62198757116e1ccc431436181be10bc2998891093e1174251891b03b614845e187e306c21bb4488cbcb16e6252c470c0e704351bb63a288d1077e0d6461986ed0f020c9c19948d1944a23421b0c103085e0ee415380e316f601041b048d189a2140c460865313cd230643688b7886621ba448c0df085e22440ed81030e7d22462998729094121ae13184a28e8b1d1412682470ffd21762a0823c8fc7040c04e47d386b20f8c3c0cb4d01660f42305cbd30c151d1640a82490ff51d0612f873f8692027239bc9110c8d1cce1eb83eb0e57134463944cd8796147c266429590d60a52393c781134d0a5642e83a910bd035628e85170951033606a80cc851b0f9c14a837906ee0a34350429587ce0d6c1ae86a1052a0dfa35dc1a10d76068a391c5210a3612820a4c3590291033606680288e3f0a2c350414989b611cc0a4448787d613442ef84868bb30d4406185d906e11c4e2b083df0fc51c460f38b730df712ac10246f985ce16f236ac46911e1088626888a10c3e198c5ab841304411b36173844c8467095459785a516d20fa411980f706651b1e0b089cc8d8311a41db46bb808a051a35ac4d319311abe2bc850e8d5317a40cf46a58be2178c3a54607809a2f3a004c0090c0d15be004856e86c300241b0436780120d9a087c009021d1a860048b328d3b00245c2463d801218f2093c009024d1a5e00487d288ef002423b461d80121872344c0090da914de0048536888b0024222465f8012197a339c00915f119ae00488d08abb00242ae4659801222da31fc0090e4d18ae004889083e700240f9460d80121bea0fac00903e918160048c7083b300240ec45e980122f9a2c9c0090c7d15e60048b5a8a8300245aa450f80122cfa255c0090c190276004809c80530024014435d80120d72224c351074e1b3205cc0b9079d111e2308446877b0f7413f8509095612b42248414876f14fc4e3848e8677020c08542f58012149c60982e308ae08ec31f8450837f05bc0df85bc82ab026411d852681331164171864108a1017e60984c700bd020605e8c2880bf0f94171857912ae0f3a02ec00906ce1be4014405b80122f0202cc3b51865013e1f2862a803722d44a2836e801b0a3437a4009801a14c4004804f076e2d72004c00d00120f0c3e4401788621c7a004c00d16c2005c00683c3001a1a8435783eb001a2d843a0872b0e46181405e850f085e14c45ae84c30d420fa400d81310e7e1004040871307ca002438f8744803700341d186af0d420fa463a833a801b1b1c006842f0d5e006c35483a909ca141431385d300b202f45f880d3002d0166363800d085e1abc00d86a90752139428286270ba601645f8809916bd016602d8059178d006e46086a50d5e1b1c006842f00be016c1d583d700b900661a88ac6801b1b1c0068155001a1cac35786a507561cac357866b00be0164169833105e900361d18b0117ea0ee4357866b0d4a1aa41a884e50cb2134400d800d00321ad41de86c103ba1a240a28251041602f464743bd886e14142a08627017a2dac614869c8037006c580415580b6016449188c1002d006e00d86c702aa1abc1988bf50cca1a941d582f507721aa427283bd0bd218a428286bb08661ad217ac05f00b6016416880f504f602f439941558d5e0cc421782c302aa1cac33286a507560bd20aac4df02aa1a5a00dc05900be006c169842f0d5e2c04363805b0e561a941d583d701320176677805d07d21a5c4ba401b87721aa436384e50ce60afc13d83a30d5e0efc33286a50e6e175c31785050036003435a8593052d19ce1d18b010d8e017c02c82cf077e0ee404cc42f0d5e134435286a90cb2199427285050c4e174c32e80bd185219cc34e40098132006c1e580090e211a5e27386968b2710dc36085330b25237e26588de91830ed44708c3280bb017402d8b1f11811cde39b8b08980311c438e4bff87c630b25fecb8b0a862f62580c04f00be016c00b83b9160233ba470c0d311c12fd61df80d30c09230602f805b077223025f8c6a90cb21a941ef88da876f0edc00b4bef9232131c609428788160a1a473c401086210523cac4d311cd144e289889704a21e525f5c3db02592f7e124824b0f112ebe27184e710692d8e1df872b81a62dcc5b1860500423144265872b175d04ae0e0812a978f0efc07a489f913e09443cf4baf95e622dc1458bae8e5707ac62846078c7e) (ReplayFast.packedGroup 6 0x1f4c03c805b0d9a00a2271c4e509c6272a45bc401085122be1978a60915b131c46247eb8fd624ba399c733074e0eac4b448ab88660ef2424c4d316191fd608c848e8f6f0fa42328bee8eff09fc3bf88b4819b0a2c06646638da2022a0b1c9c102c6259a2c2c7b70fe90ede21883b686d7188433185850bee0daa414c43707791ffe4b588b9118d1d4e20082688e9327941f589d484d3134c134417388ae05cc22647398bc20f9434980288e6b242439c8753074a1d22397c5d30e5e0dc439a46558caa0f323f3c4c509960c96192839a8fc7116c3f147a18a661e82353cbdf0d4e1f02391c723172d1a7634e826a8e471c8c3aa82ca8fcb2e04644826a8fc71ca448e812b033d07460e8844e8faf1f4c1cf81d1081e2d223e9c44f08a201ec02d469b99361a6a3e7c7cf0427084c1078afe8f9f2bec58d47bd814a151a0abc157170609aa220c44119451cbe2f985d319460dc4397460f88d2183a0b1c16311851ed619783f28137026c130454f86a2153a3c3c773049621223c1c4e507522e5a17dc2fb172d1c2e38583d707be1f9a20ac4150eff12c41b9477b80f201d40d2472b97a21caa338c45f00f201d4338477992f60ea44bc46978c56081216cc46905b115666768925094914462718cd0877b0eac1de450f9942143a11bc4d10a2104ae11b812a80df01bc2ac418d89ae06322aec697028d1116337855c83ef07dc22243f988b60fe20d8c4d703611b861ee86e08a6f07dc29b4673812e19ca2c5c58b07560ea43e747478e8e092c45547478f6a09243bf47238e46094412487bc8e4f092c3bd4723915e092c3c343338fa60ba462683328e3f012c14b470b93560f6c3eb46fb88d21844323870b091d1bb63b48251100519fe46087fe88ff1f4423f40418082037a186c3e508c20c34183808905ba19fa36dc779103919fe31f85368c9f193c1eb83df0fc9193e4d483db0fa9178e06188da8aef15dc11388248aef26ec46c44b596ce027223fc32308fd124e1d88c2288f706b44814379877e0de41df8a8b0d4111261d583a91341104e22f871f124d0eee09f80cf18550dd60f486fb18510106379804080e301c40b3883485f712b427384e30cfe0bec49b43558aee1c9a17dc35512a10b3e4228433108d088622e834b16720f9c14785dd061a09e41dd40418a060102038c2271041010621780410a6601c44f48b63077e088411382fb0ff508861ba841280e311741a580710bb9024e0498900808301044af8433101209443b740418442010451284d10bbe187c31a86470bde178c1678227089210cc40f888103d212d2224c82110fe21544318887169604c466f42cf944a25842098985139a193c23d42218a6610bc22e834b0db6127c19486ec831f271c3c140418a060104167852113ce2894110853309c210bc0c783b90892127c36d832d065e0ca4305839888930ee41af8103085e0cc41a4885d04a6226411c88dd0e460fa40ed8449173e1d1a167c041144a0b3c249818f020610bc41483f10a821f8c42e81c9094520a61af8c4f07962f4c328839889270104512822113ce138408183310692217412988dd07d2124c627823984721cae6268206859f0ee40c7c9e709261cac414818f0597230442242218e8a0882020c533020610bc22e834b093e1b6c196832901160f5445682cf05a60b2c02082890c562eca167c42f01e603c41058607059d20a641482550fff1d9412887fe915b0d2c217853308ba127c232893e85270a4c145862a9053104c1248828912f22b44718249112d08860b38503116e2584414898512ae204c419822103fe1b8249fc93f116f089c45b8818927f059c4b084131052276c1248597106513c6278893f07b61e8a4f4cb9910a20f6c3b348d18a6623424edc82912c2058c20949cd82ce1d8a414c1671051193e12884d10c76175c4ab81670c9e1b84419495782ce20aa327c1670262082c4158833106202f432748d188ba2c123d0c723176e1a742544713877e23d22b0c5610e26269a332c8d10cca217a3c1c75f049e1fea209c1670ff90dd61ba896085f702444e3814309a21e0c1138761102e020c28a863b15d615cc2e4841305f60b5c1ac83e312ae30ca23dc50306eb13444e3861f0baa17bc0a1816706ea26141df80910ec6204c419882b026a020c575437582ce0dd423d87a919be1e821bac167102620cc415827f06e9271e12682510ec126160b3882c92c3059c41b495f901609443b8495d8e3e06824abc3d1017a03dc08549558fa630ca4a2c0bd0219248e2308b3c8a53138429449118eea0944407458787be161a468c3df07ae1db22ecc24f0bb113c61ef84f09183092c124875e916f208c3fd8815196a2072456c247049a22b20accc8b02b1156e264821e890f0f6c24343d987b2156c374489181d22c7a435cbad10f505660ac81b903411f4604d834c8a0f0f8c28341b787560e9c4c2417582ea06dc50d474187722dda399c95d0752257a2c5c58b0fa11c7e50f81a280e301c424f46f3820610bc34dc91b0c8a1a743814683868e02722f5c5eb0051192613f86628b0f093c0618ac68a1f0efc619871f11e9126e173836707a5125625b830e8927124c43a83eb10d9124e3ab83eb116d11261e986f3040a0d8601380150289059e06f816718d2322c0f7825b0a66040c2178683128209ac10e821b03b6))))) (q (q (q (ReplayFast.packedGroup 6 0xff40688b4b16c61442309c2f9004210dc44089108a0f1e9c125892e87fb0ff45a58021113e0ef4283451192be092c414450796962d8c4b0883e87fb113c1de82f900421aa43b088190496094440a87fb008e208c22783bd103215dc19c882108ce184c13d871285f3008417d83fd05f203421fec6f3031d0bee44a80de85f3113c1de80210d522ebc01088210ec220641258251102a1fec02389270e06208c0b0825318010bce268895f10ca0be43a1871683db037c44a89e909a213842ef8cd10c22020c0f68b63109d07b610281ed03d62d2c10588f1092211940e587e3034e1ffc02186cc81072d8c4334021810600845e5821f031b27a40c681670f0613442ef84e11142334417982fb10de049c43142fb8c8e184451383fc85e7059c43881270a2106364f4881d0eda214443b818d10f5087e64d8927114a1c0c0e088b30e7e18140468057002611d44be40d1902e089c415402193d2020c27e80d10416087c44a896308762d2c010820503d6131426584e109fa13442ef8b9719a218441d18b63107a2544152839d01d20b4c198851107fa218a10fc08301a22d2c010820b040a07ac26284cb0eae2d8c44a883d09fa10ec4f484d10bbe0bec30883a312a20a941ce80e905a60cc443b83fd10f503464f4817b09a201c4227821f044e1a6441a869511562c342ef878304f61844323882f09260bcc0688577123a2bda10fc44f00e227a42688817077a177c3c188190c22206c1ab864915e615dc0468af6810713f4268821f12c6020c5e589e90a0e228437f83ab07522d1438381271009141e5e584fd12c61d4c45083a90756134430f85df0bde184440d81270f3e024c3ef88ec824f141c65081268107087c27e843b12c613444f480df089e15dc2ef8611012219241138791010620aa324c81706720ff4410421f89a21ff45e5816713d2192445083a30dfe0eac1d48b450e0e201427c821f0e9a156a402c80513ea21ba383c86313ea200a37fc4d1168a1c1a324c9e902ce228428087530752206c526816711420ea40b388a10746192440d855b8dfe087e26d84f901c6087c2ad890e8ea7171c3a989128ffb037c22789e900e222841d583a309a2187c2f788d5044e20d44fa87fc91ab01c440c88d510461c6c13d88f491ab14cc22b898c8f17115c0e088b880e310cc03847078b8e318443b461591aa092c3c542f388d60ff405188d70e0e18520c6c4d10bbe184431d857107fa1e540c682f3021923ce1ac8378919300f45f182cc8d53093c4df43758c0a1aa2041c763026a020c57640df89fa19dc5a580de8407080c0a1435b8cde0dd2006c35b0019121e27584868c0f13ac5814127824e26620c6c4330319080e101860686c713541b1441383ba104a2ecc66f0c7d0bd61ef85d880bb32a402e415585ea055402f48c5862215b21fcc3f90ed91e7e3cf88f68ecb093c1238764808f011c4628bfe9167096c3814895914a2474105464d80ae1194326488189fa215e217869b12c5210e43c8857077a21923ffc91d11911f7e20083fd116a0ce447e479f922e0ef4482421f89b60d5c27c80e313322bcc10f82a503e51e66404843310151e4e2998c408f23203c405846b10851dfe2a0863f04d5156e263855a8ebb1fb45bd8cc88667255461988f504ee0cca37fc9990ca22552334c3f30da20cbc2524649903a20643a28cd089ff1e4c3c844a3849e091c3cf444f8cd220721fcc251049e225205cc2e312320f942de8a61065e02e2023c3f9008e23ca167c0e501e908c6171891914c20c8c0454163925a0764251412d905a200c41f86ff10c9037e06f82050416132c0ef84c5099207ac5b180bd0cfe13440968a2502c6010427f8503059e08c44168649105508c628a85a704aa262c64a816108ca113c22b896282c702f426884e10c3e058c2f785d5046220b43bf882a846322841d182550af60fa41cb82a51079058e5b18508825b19fc268853b108a20cc404876f0a2a095409689d7107a169c118888108ca05845b840df840a037c5b1823711661a9c0f581df0a2a18ec2d385d70eba082c05e883d11ba1f7c3cc89d704aa262c232816116e2058c3ff865d06a224041b94799929224ec4a389c3129d1d76459897312ce25ac4ad827f06a232c20b9c2551929037e10281eb099213843ae820b107a28944a8867f172e010406f82e702e51d7610284cb0f311396272875c92f30d2c166484b8eee216c0418810867727a4403876d10a2094419d48439002203c4788806907b032406780288d4b1a946514829909620fc4228843105220f2284c83f1086142441e4969869612924b0c24b12bf1dbc3b68769077a1d9a44fc76d0496210a288c88910f614444334727913e092439340cd994223d40668c328c2b134430a480d901a21e40578772924b21d43b7892510d91026201840910fd056e0ad8ce9133524fe49f898e915720b4418882b115620d23d1c24b0f451e66149879892af1cfc02b456b8ad626aa4a8c29510fa21cc1d28868927f0e944c3492587b61e0a480c9af04fe263a471c42f04d11f7e3ec87e10cba1fa23a7c74f0c3d09d63ef82748c47134c31148dd93a226dc32e89de91b327544de83a513c923161fc804311e523060698b7283130fa40c4436f8a0a189c2e985f30eaa31844e9899706de26e245cc477089d22b6456890e8d9b) (ReplayFast.packedGroup 6 0xefc11982590e2a0a3c1a585dd04f21f7212cc021046611cc0a3811f082508ce27e843a83cb1ccc2c58bb1016d06760fd812c8327268c3dc89ac82ff244c3dc890a82ab059c28286270be6318446987550f2e092c411852b11c904b62e985f318c2105c46984b1049e07f41b887d482330d741bc40c7915e113205bc4490ad502be30f85c504d1026604e860d0cc1020616f863e80e3009c4b6404f809e13f44b1808111a201c40274083833a1aca02fc2e312a9013e04085cb009e08b427080810132017c041866f169630a40988049015e21ac05b846104b204f44498658816f04c466a8bf704a6273c33d8886815f199427084d319561d543138865185e203413d81d0810715dc3e2844f07561f1c655862d0a7e189c0bb84e10eaa11a43e189770232123202fc099009e0204041866f00be2d2c61483a106c2241c41e4083889e020c1d587c48107020402780990cca020a04cc04f01020f94269845d11a2302c1e486e50132113c1d58cab0c4e18b405b82270ec2208c05782f90ff502de1d584e1106e1d5466881fb102502661f2845d181612ec25e815518262464197885c81070a441f2869308b213846558b970c5e0fe42f680830461013e0638b63018e0264027808109a6199405b812d0cfe227c3c3817f10d60eac234883f13ae1da20bfc4e10eaa0df4098827b066904b633284e10102134c5cb85150c42169c096846110d61b0443c8cd110c904b609683ab100e21ec0bf8878816f026433280c701020f9427084fd05c602dc4a88cab06762284312821104aa227c2ed883f10820d443f740b786be24845dc8b4d016e081a063c099044e1384269844f102a1d841ed824b172e18d411986da813302645b18081009e064c06387270a0e11840f282fb0d8218b465587eb07561e8a17dc8cf0f590796499824b0f5d031e27884e109fa031a0c9c09901020f94349804f0bc20b8c0f282fb032604f431583670f02081a0f2c4f109c213f433f80c796de2e5a04cc4e10102113c04c8cd10b9620b2027c08108ba0f9446880c70a66013c0ee87030a46026c25e86050c3a249c0d1805719d60c045a6404f8102234402784d3089e0cf411388150ec21fec41181e504aa2faa19ec44f0e8a0cf41ed8762867b138404084fd172e0e8c6248b6e809f02040638533009d0cee5be87b711990cd61f2869303a21784186c205041607ac41e42fb87ca017c34981930bc21a5a044c089034d0be623081dd06961932148c3e50d260342027c04f097611dc48c41d18cde11840e882598cde07de0f483450c7e12d20e8c8930619064e04482910c61034617185bd037e131c0aa40998946185202fc16f17f2026402f4083898e103c20885ad02aa0a440fb4081810609640688021032604fc09e8131010627a44288b6309c2213c1d585050c4e17cc2e981d1082e3344258851101020dc20e8c1d105c9064e041819304b310cc42a419381a2020c3b38b6309c221444278cd104a22002059c0b3115209443d940b38492092c3be4083810613f442b80d116c6020c28180d113d210cc21b802102621344059886704fe24441b540b380420104081842f09ba04c426884570f26064c3d0408381a22d8c4af80d1004204c404182fb04a202cc09e813f04b20ef4172884310ce0ce439d425981a2008404182fb12be0944059813f027a138409882e51062210c356887b0d62217c234873b139e09fc19a833d04b2095c2c78cdc85cb14cc381845f1936077432c895d004a228c0b4860519021cfc398805706ca0cbc1e940b3900e0ef4401408381a20084041813f05ca07a43378c17185202cc255805b0df10b9617280d10106008409e813f03a227a40988511077a116c27084d10c6a09a459785a50802250c28482550d8e262a172c0d10106008409e813f03a227a409882e50a220bce1ad840f0df10b965a3827f10bd074622d8c9b01bf196401284770d99020e21e895f01a227a426882f903a20ffc04181e918520e8405e824501ee037c1de86ed194e200a06fc9e909a2201c19d82511821020e27080d113d2008409884d10cfe18ec06f8b470b9209fc28480831006257c42f89d708ca0bca0e8c02101a223e433b89e90262105c13485f10cfe2cbc61483a100922fdc02d825304ba14a423281d108aa1464172844485f3034401088f90cee27a426e81310f260dcc33f82f886e707a461483a1009218f41e2824483271e643b881cb03250bee5b18021026228943758b4704fe219217cc269168e100413f886281bf2d1c13f882c81a3034406f843705f200844dd842f0d36050a17cca3101bf037c1f0802102620be4127822711f62d1c1d1827b04fe23d441642f990420be4010813118c217dc2f9862d0c2232ac0a1844f0c920ea42bb881b03ba0d5c5798a1f13390be640c83bd089d037e4df8760808f09fc1b940218042011c5e580df03db207c127876e81bf00840238167124a21d40b384e119a2049c4304047804213f43c28b4b01be0bec42b8b630a22008427e878501be215c0f688748043008417c8bcb008e087e40b824f0ecd011e10f82f902ce2f2c01083fd031e0ef4309824f0eca07ec3ba895f008e0ce439d87728c272f2c0c783fd0ec2209440c824b102a31a40238161104625dc47486d4843f0be45e58021043e063a1fec7bb10390be601082f90c26)) (q (ReplayFast.packedGroup 6 0x14cc05f40df921a258a05fc85d08ae11d429a40af807224344b186f30012243401c80af12c6037c2698105020e129c28a858d0b3a169c05f8776820f24344b1842f076a08842ad41058a6610bc22b84770942098c3ae40bf9022213411a888c815f243401c800910ae037c3e580fb09a60efc05f85150c3e16742f788f5186609ec05e8c3a810f134c3334039921a00244138039121a002405788b3125224340048086815f05c405f83bf02fe1f2c05780f9817a30ca01cc009121a209c01c8009121a03e452680fb894e1ddc0a6886912a221cc00cc0c3003103e648680090072021e3bb890d0012129c26980df0a2a15cc10682290d8a1b24434884d0b3e0414061828104fa02bc099800b01f6041a01cc009121a00e405f890d0012021c07c824f01be1fe4634852b02c205243fb40f9815e2d1c05e827b17fd021e486800909a608340fd81ff111e08a43bb86210b3e16842ff85bf0aa2021c4268c690a5605844bb888c810f134c28a85730c4217fc2ef861110fa1b24362813702f6063c61c848f09220cdc19f846f00ca021c07c8108831f063c44682d90e35063e0e5813108b61c040d34039807224340c6c009104d00e601c8009121a05c60bf84a702e105fe585853882e31f2c057877702cb030c43440c79186030c3c44039801224344138009121a1f2c0a18039018e10ec23c89f31625031e63481710a1d00e6004890d018e083401c40bf8b96162201cc7cb04521b14364887d10221ddc2cf83db05ee02bc1348039017e1014203800a82ab11dc1a48056824f0934093414d849e1dda0a4c4690d4904b60fd812c828b203c09a8824827310c45bf8c7e825b10c4630846b0cf61c642f885f303662cbc30888d7091a123c1f78656824b134c111410589a62d1c30f81ff0bde175420a40df973a23ac12787c0818f031c44e824911d5031e1268247116102de39b86e8816711ac64f40938aae239a007c45918260b8c06340098012024c03b8bf3001e007400f81450e720082049c09300122f2c4a588a719aa31a4395873d06c215740988b6302ce02cc46883e5120e195410e825301be14044e489cf016d037e27087550e161c8a059cb63144a0a5405940c9836e1de2059ccab1142189c3a381650165024e06f812500120a54526874501c613e428083a30cca050c010816709a60d7c5c7899307d20a64346857b0c42119412985f70bf61fb445f814d12321b6404980c9020a200c061875e820b032458c810506da2192092c0df0cca00240b38124824f04d40574125831e228206fc0090286172c01040c98e8a02bc2e38135145d02be26980ae816b13841f5897481332ce446084f902920082041c45905c62d441a28a61098e1b44609405d807604e2006c457117100260068bcb02622dcc069889b0012118422d819b18d20172004c0df001a2f2c44d869b16e6032406981310092002403c8095012e12043e983f301060f946544083944a025c03d8077017a059c48483f307a60d3c655872f0c4d002600680df0d362dcc06480d3179604f40988049113600240eb819518d21f5c39c805d82ce28940f284e106dd00260068b73179604f438880c90092002414481d10e7100260b3800d16e62f2c44d80d302620024270829506dd00260068b73179604f438880c9009214ac39580090a360172004c0c91796012402d826b04be002424d405d86ce017417386cd0b26090c3c0406b80f201d40d1400d801a0ee401e80e309f20084230815904be098c1ba81a10e82322c58f403d8fe207ca006c00d052a037c34d81670cca138428286270ba600f40e5806b0eea209443885e310cd01ae0b384e1052a1414316853f122a11ac27082950a0a18bc2f686270c5205fa01ec167016a138400682950a0a18bc2f686270ba6037c34d8665007a064c3ba88250bc621c201ec66502ce138414a85050c4e174c0108461034204942f9877b0106239c13d83e5007a05a404c403d82ce14143128b2f00d600f2092c77110de20842f18862816b059c270800d052a141431385f301be1a6c098808318c22222041c167010604b2035c1fb07fa1aac27f403d82ce2282006c12701be00f40358021077e136c230871507ce1434147800d0c6e0994074872480d70efc285802108c20f9c147828d001a068431b812503e100f606f869b026201c43f884e100d600f40ca8c6913d2063405a876502aa0ea427f403d81be01c43f8806b0d36063401e879b04b631a45db811f11e500f606f80710fe201ac34d818d13d213840988167007a020c0aa824f0ee101ae1df83e7051e0a3431b811d03e100f62708071077e037c34d818d033a04c40b3806b007a051c08f8c690b0225743ad872904a6273a0cec63704f6087c1fe83a906722944437412d89c204b20bfc4d30c9e187c0ce817e825b059c28286270c9e04b40aa41f18dea22441bf415998361fb40f8815883cf1fcc64484a482f30274335870c81bf08cc64d81790e222dcc11980df06960a24381825f00ae03bc078809d065a0b3206fc17916e6079c102813d009208cc22f80df05c905e6119825902f2326c07183b9069607cc49380570ade322c3f3860283e7038c038803f0d1207cc5c0860284b309640bc82950466059c1a5870300ae094c38441798466326c459870304be0084209811f02f20a4623b895684b3) (q (ReplayFast.packedGroup 6 0x17c05c824b07b60fac27581251362022c4f54125890a092c1ed83eb09d6134c34681f10b0902e6113812508b212141c083e505c602e42638c13020e198a092c05f04960764445405f844e092c0ec848507b608b4235812501be05dc0c889b7077e017a0c8c0b9098232ea0bbc6ab0c8e0f6c125812508d6037c0bb822703b2121411683eb070211e411485b90322088c57283e50bc22f24562829b163a17042d88283156a0a3c4db8447117908a64d9860913dd022e234808a844f08a412583db07d6089c1198231166908ce48689368463191c46989908453092c0ec83db132a049444541d987b607643c1422787b6092c092885284230d642868332833b095433e4145843e021e1108087104a21ec5b08871033a219c1d28009107207843ba82f5028a220a0cec21f010e203c11088250eea21ec1ed819d017a14bc21781271105021e11088250eea093c43d83db09ae0844447853116c221c411389230ca6216411088250422223c0048839111221ec5b0887107d614bc21784f303c21dd412783db09ae220c0438cbd080216442fe8383041e10aa10fc21f111d067610f888f033a0f8c0ce83c118aa32fa0cec221033a089e33288670442209426b887b001220e40f084ed16c221c4444888306a20e941f584010c362fb2110c21f111e21ec2988b6110e22d8c1e1866510ce2d741d284c5040e02f42a7421f8012013c441404787ba011a10ec0950f150036487800c842300244dd41e580120f220ecc3a9090d06760f2888e833309ec249416780622ff40b3419789ca084446640a391ce17cc30885f1165e11ac0518a5111ae1a3c24740418082222a045c4d50d19022604a8097090500d629983e508ba30640458199011200d41e3819681130d2c044419988ba0f9417188ad08ee11420cbcc0b097e0912045c3e508ba022c17181970a460b7425f86050481065e1e3852309ba00d2045c45d0dee12f45f2823b00f202241a3885c811302241f2845d0115022622e80890a662c9433881dd032e06840b4856f0d0612920cbc19708ba0f942998523164a19c404481d902d206640ce41d983ba12fc338845d047e164c4b44197811211741f283c705ba302c25f82410c0a0912044c3e519520224068c3e508ba065c1e5408987ca1bf4068845d006a0b741708b25043a076410f813f0111087e29b8029047604f4498421d87ca034401a81e905c21bf4122816d077600a210dc46b1115064e234819283e7002441741f1874a135432941e7809e20ca0f2c0090aed016e02d878a8047066c4ac401d804a0074011865883a30cbc44c41b78476228a0d9c4d30c69068e5238522833b1a0c661419b8012013c3c24195801220ea0c9cc4b0c9614fc38e89cf0fea183a0c7c87510da0fac441876f031e064c5bc418f910621d4436818f10ea21b41d288610ede0f6c3238b63103e07b426b85de83271794597818f8d5621fa0c6c1c71909061e3d880c3128d057e43982271035009e0af80270de1031e063889c82ff050c4ac8a7282f305fc585879c82eb04842f888e6824311ac2768b2f0b9e028c10788b6808b115c0b781dd124e2e5435d8ceb008a04841e2863c82e324fc4c14167835a2f820acc5550b520d04242843a82ab0024027414d884a15b2049c09311ad02e61f28459017208c20a4c45f03ba068c493805708a20c0450f4109880609fc45a8cdf085e04c4322891b124e2294198846502c201f43a585c305f903ee26b824f0c41038e23383b681bf0e941f583d718b21ba205ac39307222d0204cc3b918dd00f61ed82228013002435c809913ba00f204cc03d16c624345b980bd114e2f2c00480df013204f425580b50e0614cc07880ef04be05e40aa873f05460b9414482cc816b258c05a84e306aa141431386250ba62cbc11e85d301c6236c43640e3934e267c35589b4816b277c4f688dd13a227c40c385d08133002448680df16e62d8c05e8bcb114e252c66a8c69059623841298bb502ce138c1aa8b96807b02d404c835f01c613e41dc8741007a05e428c826702b102d600480fb02ce21d443683a901be02d2083c3e5088d04161918a60813303ec0b38009020a041c04c83ab07ae293444b88a0813302640048860820f002443a4099813203ea05ac0b510d9041607d800902ce144c49240fb921a002444240df8a76172c2b0406b87d60fdc62b88d68073040c23486d5091e1c840e5846100d5002601c890d00121b2a057c11d03cd00e601c89dd00722f2c06f810516e6243400480fb11c2094c12d825f0e7e134c3e686f3085e14cc3538b63094e02bc4468591192a11c43a441058a661f9207dc03901be14cc5b98bcb0fca238412f873f01f6096c38881dd08be04f402b80f101de11dc241897d065a2574144897881f700e4004890d1796229c5b98b63017a041206fc039121a27744b1890d007200245b184a716e602f45e5813101f6037c634825b1916238207dc4d301f50416253813109a6335463486a701f709a430f84b1080217544de88d906e1037e4868009017f1ddc125884c8073243400486cb121a00e40c640af88ae11dc24f4039921a00240578a4d18d200e40b6850f01f500e6057825b18d2293401c842f121a00240a187cb017e2d4c10d896310ba0d244a0817501da039c01382d304ea30cc4a886f10a4902fe12d842f01be) (ReplayFast.packedGroup 6 0x28b42a040c59402282c2128a16818302ec25f8602817706e4004815c814702840c581ce811b03240b8401392ba25f4009808d003d026e0e18731036901ae0358c82801701ac005409780d6157a032c06b00c9025603581d281270d7c15383f1072d01ce46882e8803b077430e860508be015c1a5895c8023004400e405d80ba06140c58a8c80bb29940c08a66808b1a6c0228c6312c50116049869b028a017458b8ae900a2029463180690a92168c11581f90089017604980550d360514631805d008b22140bd806b104e21f4004883b025a028c022827b0e26199202ec0091076053c10786c502f607e411588850b3e19ec039857500b9024e34d8145086a066c5b1800902aa063c4308875106611ac1dc83ab1646083c5be4087833620ea041c165104d01ee0af81f280e7028c035c00900d6013c35b406b8d92003e1e1800e807b326c01e4059948228e42458a48807b01e403d8095012e1a1200fcb9b034d005e389801708b60a2c1ab8af31672136c5f183e30eb22f1406586e70b02069c08f8028802f0ec4108801705160d5c5798536802f2ce4004803d003e026c00b401f85160ec400f803d00b22ce4010806b001e1b2a035c3b105160d5c57980090d4207d40b680e717422714097405986ae2bcc59c80090eb214843bd83ad17d204ac0e0826102da22ec014403d80b2032c01e828b06ae136c650810f09ea24a421d403d80b203bc06983b1003e1fc459c82d301ce0e640e8857912361f4200fc03d055e2ce41ab8af30ca20a2c00484db003e01ac05a8b2080d70d5c57985ea803f007c04a82610cde051a01ec2ad1672008401e868707661b2a01ec00916720a9c00b828b06ae2bcc0fa803d02321a84014852101c202ec0db83ac807b0a9c59c835715e60aac156828b03ea058c010827b001205ec0b683ad0a3214841d9840d1116162403989630d8a087c44280a31075005e0dd8be30c0a067a007c531167610e401e87c90262003c2988087002e30d4436803d0f9204c40078531010e005c0358b6310ea0314430403d8a6200f40438c351036207c007808311ae192c29f846b007a01ac2988b3b085e2d7426189810e0a024c2478331053209ec0e582cd04d6207407782530d3e0dec40c4083807a0fac40e403d8a622cec21c8145010600f413d800f0a6230d45b6882f018203341278762819b19940078b6d0f2a20ca060c46b04f6135c147883107d6024c3d48935049e0f6201ec08304f6003c2988b3b085e30d426b81f902ea21b443a876f03da00f2041cb6d0a62003c06084d70106093c0fd80170f51020e007846b0a622cec2178b5d09be130c0418c950bbe08ba060c53116ba130c060808309ae07e40078c35019a07b4111886c819b14c459d8b5d0986020c007842f008a07ec00b40c18a622cec007842f16ba130c0418875016f18640fd8045824206ca007c53116ba130c05b8083001e01ac59d8045085e049c43f408387aa0ddc3324045816e003c26b8531186a2db443b886f106a0114123860711ea1992022c53116762d7426f8877101630d44378439028a0fac35e8b6d106a003c0fc842f098213144238045110e10240418c6b03050116495804517521d4431c8bfa816f02dc007806b0a622cec2178b6d101609ec126883510fe078409a894c816f003c0fc8531186a2db405b80c1019a035c38f844708c20c14073830f19d6069c131887710c621bc41a83a50f9d0336060853116760b0461a8b6d020e12dc16740c181820f8c49540c18a622cec21c827b0a622cec2178c3516da21dc0a2886f106a221c43f83eb0d45020e0a28887032621fa007c821001e14c45ae84c301061434431408390aa21dc041800f10c614c459d843916ba1f2421784df0982088443f83eb06722d3c2328131131a033447a813d023e09ec231845508360b5c2fc85c90c01003e00780838a6230d4437400f80d614c459d80c1087203144f1887f0a622cec217806b0f9204c41a8800f10aa09fc36e8046801f14c459d842f00d610e43e4813116ba031461a800f0836328c13d808313c1003e26f84c1098614c42f986fb001e2782062c65d0ba6179c1eb83a50f710306035879707be2d9440e406b8a622d7426280bd040e01ac41080f900d6218c061877080d701ac2988b5d098a02f41038b3b01f22c5440c81fd03fe199421c88670e9e218205bc9c519da09aa035c531186a01ac05b8b5d098a02f4103881a816f030c0358531186a1daa035c531167601ac21c814480d70da4332853116ba131405e820700d620741d283eb18b21aaa035c0df0a622d7426f80c3018203140f083690cca1db4235835109aa0e941f586ab016e01ac3c786470672014c30d84010cf20a1a06fc531186a2db4361812502ee064406187a50f5e037c3d3419181f22db4416417781f204945b6894301861eaa092cb6d0a622d7426280bd040e204a06fc46b01bd02e621b888a81170554445405f84960f6c1f5805f06722d0c1c0817700be0bac368824b067202e4236846b09d60fac1ed808b07e60c9c1958ac9024a2ae20bbc24b00be0bac19c80b908da11ac1c084eb07d60f6c045848515aa0d3418f831d157e2b34092c273174a254a05cc3db07d60fec374408b890a10f4234868d01161b443da8ada81172b9423f8ad480bf022c02f824b03b2222c30482268117)))) (q (q (ReplayFast.packedGroup 6 0xb0c250808b15c5009600080750036000c28b84d909b6147401280531581009620f805c8003009400d800309b613740008027074603d40308a55083e0c645948a5306961252030c0750a2e136426d851d00a70acc39a80df0941009e000801b0006296416180750a2e1474250808b14b90006012801b000601d428b851d022601741c3838d0012014c54f8abd00022a140138ba680a701d428b851d05860ac4250808b1585009625c84bd142600944fe805314220e6c1c3805c80a7284c01289fd0226006c15882bb141628241c68319165616dc2b380ad01e227ea025c2b1198d00960768a11004a0e0401b8060804b006c5098061000603b45088349001202f401b82cf070a00941548a0a8037006c025800300ea0354242805316ea019452b8a5b14b20c4c15b82bf14aa294c2b485430a9a16cc2d48343164d0196076804b09b213740cd81e501ce209c3bb80c31485014e00d804b13fa03b450840518006121403a8a9d140a04ec54d401b81b2000c03a80d5097212f419284d909ba01ec03a800301aa145c28e84a509ba019403886f1028605ec0c6804b085e121426c84db00a22b5c5098aa115822a1c0d68311118a0ebc06584230176006c434405180a6044c1c68003090a01d455d8a9914fe014418981ad01290196025800300ba01d406a842f09b2136c05d80cb10d2222c200801b10b61364445807501aa145c28e84a50a3e13740328add14e20afc4ac8bbd01360682032c4ef09b61364434835109ba209c03a85170a3a129423280d5085e133c1c6842703c600d4426405d89b2137403d404b8972136426d84bd0746012c06c839b12a1014603a805c809701d4028804b00bb2dd40548a0480a3295c073866d1481012e1d18075000603540288a13009627f402e806181ce27ea02ec03706da0e1450482ad1415014602e80510b9a2cdc034405d94b6136426e819b03ca039c43e8045148901461fa83131746000a025ca11141e136c50983f510bd01161d28036800b066c04140038096000c03a84d909ba10ec4b18a1515462b645448b75035a087c2458ae7008a0014567805114e62f342a58595039e05ec060405189ba050c0a0817b146625fc2c182ee808b13644b1843b15b201d410f8b751522011408d80510262032c44588850d1617c400484d9110a100426e882709b621a403a8aa3107606c42b28351010a166a028c04500ea2a8c26c851d09ba29cc0d080a712b2059c106804e809701d426c851d09ba10ec4b18c8b009629cc026c1a10045012e03a851d09ba0474070404589ba05ec0a18075154629cc0be8a908087122c0a24015886202e2005c07500ba288c50e817d1441000e4ec804500ea041400582b105760b0c01d8ab3142a2a8c5618bd90a8616cc001838116560c6418d8ae30c822b9a001c00b0586285402282bb007601d45518bd90a8616cc05282b11586041400a832108961f6c573800302322a2200ac2b105862b0c15d8ab304de2b8c18c829f053a0e3452e8015064618e200ac4bf01f2071410c8099165a3332005c125023e0414022851f0a3a002c56f8a6f057a0acc5588015150a0d341858126802b00c403a8a9f17b2150c2d98abd04de2cdc0528051097212f40d6816700c201ac1068ae10156190456e8397063203940328b2b01b62962005c11f020a011403a851f0a2e147402582b305562c44551803b014a018c2a285af001609e41548acf002a09b402181a306da0a1417582f11466023c30281a08087136c26e80d68017011402582ab0076047c1598a7300ea2a8c05280630a9616542a28b1100a2041428f84bb097e145c28e838100f20a9401b81a3019a010c051804d159e2a2413881ad022e002c05580290c7e04bc0e780e902f6052a066ca7300ea136428e84dd034e008a051c075154602940268a89035a073c051817b131228ca026c1c509f5012e08f804500ea147c28b851d02422a8c53982d11586029401880cd070200dc49e81a3159e012c0264127838a027208cc1c50231049625d84b9097e12f418e83210999048626c843a823f136421d8a14823318341a6410f806e28e2069c0d31549041e5048a0b13fe018450040d380ea2a5c54c8a6700c229e204fc075014a027c511403b81a6282401d89fe820b01d428b826a81f3107436940e989761474082844c81c31aec0a1408b8206037a026c4db04ee0bfc14b401f809a01d426d851d09ba050c0388bdd052e0c0c00f404589ba050c03a851709b200240cd8157110a10ec022808a81bf01d428b869c81a700cc0188a688183066c060407584c601d400484d909ba021c67681bc80eb002403a851f097a31bc32a40cd89b2136c4a840c98b76025a060c4d909ba05fa03ac0bb01821364065888b00ea072c00484d909ba0514043812108d62e32060c4d900ea258a05dc4d901962212044c117170e2f3203cc51f192101d625d84dd03ba030405d807900ea040c48787f114e62a44519818501121b8c36f847115cd02ee05d80c10a3e145c28e80c9058a1c3c5e186ef06522f52064c0c1017612e425e8afd056a0e5c3398540818302ec0ee8381097212f424e82c905720e7407484dd028613640cd808512b228d205dc4dd03ba050c06086e503b602ec26c80c90932032c445895914c629d42128a6b054e0272065c4dd033503261dc80c10dca) (q (ReplayFast.packedGroup 6 0x414000800300ea147c28b851d094219cc02e401f8096007a013c0091999007e000800300ea145c28e8026801700041e3801f0006002c03a80010a2e14742b784a4803f000c0058031005a007c01d801b005e000403b8007090a01d41a58579092e06a43688381005602440bd890301a500ae0038003090a01d404f8041127a2a6453580331451007e001800b006200b401780010036121403a84dd0282050c4ce817b0056012402682c30da20e0400f847b150a00dc51b404d800e000400180750a2e147425282cd065e0ee41f9402d801600c415e851f09b6147426e804d005900c603b8001000601d428b851d095212840e18578805b002c001800100ea145c28e82bd094a0cbc5d58075057a00bc5ba801b0016001c0168a9914fe29ac0d68089179a08342a18be9171614f4554402d80ea000c15e843d0002002c28b851d094a070c197802f16ea17a4020802d04e60142016c02d00622872028c31500c6150c2d582da8083006c001848500ea2a6c5408a6d145606b401880338316240a017c00b00ee000c25d851d005e11dc226402f803628040038a0b0006000403a851709b214740208a15005e0af401984a4809b01c40a083090d9d00be26c8007003628045058041142a28340008a09005e041c50b8033865e2eaa017c003000e282c03a8a0509b213740a0814313f226740bd80a117ae0bc4024855302b227ec2d88a0f07160b0c508400b800212ec28f84bf0a3a137425e845300a6074411f800b00a201d426c851d09ba01344ff400b897e12ec000851d08a6014c0e8823f0066002c030401f80ea043c54f400b80ee0004001857903520d2c33a82bb090a01d426c84db0a3a137400f86bb005e185c0058903100e200c40883ab153d018625f84bb0036000428e845300a6074411f807516ea018401780630a862e2c0348a9514f214f45334069897e08fc017806b00d100be0178031189a28d2035c1ad00ea000c5ba84850a8d01a600d8003090a29ec53b81af14c600c40be890280c312fc11f851f09ba12f4028cceb169900ce25f80030976006c000851d08a6014c0e8823f090a01d4019806116ea01440348a7d150604ec5404069800612140d6854680a301d40288a9680c3000c029849700c10106210804080c3001c03082d0806700bc0198c4d1479018600083b90da1014e00180750a2e1474252800109420b0c15e801b000e12e425e86d107020e74029806500c22a345498a7700cf0c6c0a64061800601d428b851d094a128415e801b00c22abc568896f150101960038003004a2ab2030c00300ea145c28e84a509420af4139838f0b6a16ec2df854d062e2a945ed8ab680a7006c0038a0b141a280c50b80c5087e0a8200dc01b00020c8403a851f0a2e2cc432f404b8da2000200dc0030a2e14740048558800f000c03a85170a3a001c15984a5000212ec08281d1121e11da003c075000e000419580030a3e12e425f851709b2136c28e84a909420ac400d805d142227f4503804b1402089410b8b6e8097001c50a8103000601d428b851d095212840e3873e800f0004195800300ea147c28b851d0036012c15582b3094201740038aa7152e294c58880a5020604440308a7c800f006c02582b300ea014c527851f00020cac001851d0a2e128402e8a950066019c2a185631716019453c80dd000e054a032c04b056601d455181030006147428b84a1000201860e386ae80a700cc28f80010656000c02580750a3a145c15984a100ba0294029806280bb072432f40538a961654052805300ba2e24001405d800601d428e851700960acc25081c7000206bc55581030d5d014e0198003090a014c53d81af0f79014e2ca80a5000612140d681d48097000c24280750a2e147406a84a516ea0adc156804b15622a7c569803300a629bc5ec813b0a962b2c2ca81ab01362a3a029c075153e000c24285170a3a13740a180af02f611ec542404b80960e0403a800301aa0ab426d84dd006e014c019803b147a33ac670405380960e0401b8075000603541568b750a2e147426d84dd00c6150c2b18053028633ac057817b00c23384001848500ea28e4520857d146d014e029800300ea145c28e84a509b2137402e809b00990176029804b0702006c0008a4b01620f1c52f405380960e04001807501aa0ab400d805d00ea2dd402985cd166e018c00180650075017603a80030a2e147425280010656071c35f405380ea000c5ba848509ba014c0a1817b00ca018402e8003090a01d454e82ed15350186001848500ea0182032c51d0a3e0c1c01b807509ba00ac019899d123a28f2030ca9708f629f202ec47b15020bb4541405380760184028805d000612140298a8080c301d45ba803b00c6150c5c58a9714fa29a452981ad19cd012e03a800301aa0ab415b8b750a2e147425284d909b61374378827900e200ec031854d0b522544025405d80ea2dd4031854d0b52000c242805105da2a0c029c1ad0f79012e001848515622b4c1768aca804f1ed4252401b80020e5400180750a2e147433440018002006c0018009147601d428b826b09b213741a58349003a18140cd88110122050c00540258066002451d848501ce03b401287bd03520d245cf402580ea2a7c51c836d03c9000600d84b9097a0004025839a8003006c00180750a2e1474000802515ba) (ReplayFast.packedGroup 6 0x426584c50992080c00580750802003447182d4801b0d2c1a4873f10ba087401080270dc200ea000c013002e019c11b8207017a00041a580510066021401d40018026081c5ac8123019e33540468361002e196c03383b90e5600340778019054e000442e80731132150427b8cce8033007c33282d3059a006403a408d9796252c39e406d89da020c64a406580120014049405789ae14542ce80090125014e02981d704ba05a449c4053969600c400980530992015c0368013169600c402984c900ae07bc2658065011901b62908145003e008400e807501c603ec0284065803e008400e82d700ca0164036408d89ae00741e583e9011a1e34032868d00b3093c02840539696014c009814480a700c402c8021003e0144201846909ae007412780fb0bbe165c2ff864702c2014c634805480b3004c0b78bfb0c66007c12981cb00ea01640a2403582de23fc0df832908b60e7c171895c802f00240198017006a01c60fc8069003a01c426b8098802f00d400b81f90009022e25981df095e014a038c135003d0156276802e806b0254019803100ea002401a822100e2022c4b1805509d2007400b8381004e014401784d512e227dc0a8868d192a02cc2fe8611022a0854189848f039a025c2dd809b0bea1b5c1a9829c8137100400f408b802e00c401a822100ea002403884e9003a0e04013804900a200bc26a89710d1a32542fe8611022a095c04581cd12c602cc214842d0626102c064829c8117258c2474071811601d201ac031002e00d403a801d00e2025400f8401046e18842fb809b004d01c603a801f080208dc00e8a19004e025401d80710c7609fc2b8862302622514615409b916a00ea04cc5990125005e0948017012a04a404c801d003e01d420084d3013a04c428a857301421ad408180170b9604a404f82930136082204fc3b1002e172c094809e814304a41d880170b9609ec04fcc23013702f400e809b00a10276094801f00ea100404f827b0139027e00e8622813b04a41d8801d003e01d420084d30b96005c61180bd0a2a09a42b98a19013701c408640998252007c03a840109a6172c00b80690046007401d803300a2188c0cc80bd01090256019825100a1024e10081e1005d0246041819c811f0d7c1e6808d87e2197a045c46b028900160028050810f0024043408983d6314a01ec45b007902161f08a3e80c70f5c2a7406187ae07c202cc46b0271015e3488ba90cd5014e2218c6b1895007633285cb00c50066217827b1091004e0098021003205ac64d82908033004c0108c9b08ee0522009c013069600640ee872d0a66117c252832f01a10066009834b03ba14cc22f84a5087a226438140138026015c1a48c9b003a1c0a009c01f08ca117c0ee8533087a0164254842f002625740298161065a1a940988b4b114a014401888c90772006202cc1dd08be0d24029cbab12b90066494801900c2007c07d85f70212009a00cc061049e014c02c808d0031007e00f88848107007c10d4081803e065203cc01f018d01de00f818680eb007c4454071803e212a035c01f017d00e600f803880d3007c0bc4067803e1a9a032c01f13e5018e00f858880c3007c2bf405d803e269202dc01f1291016600f898280a7007c4c34051803e1dda027c01f0fd1013600f89468097007c43e4049803e1b12022c01f1185010e00f88ca8083007c4a7403f803e213201dc01f10b500de00f88c68067007c4084031803e209a017c01f107500b600f87e08057007c3d84027803e21a2012c01f0fb10086446801f803e055443a401f82aa1dbc0aa819b0042007c43683a916c6199440484d104a2194a00fc009003d0086004801f033605545b18861001220cc43683a706a221d40c783eb0de6065a00fc01f16c6066a00fc19b009e19940f3886110ea0eac02786b90ede139c1dc84d102b621fc0108025017a039c57d87cf0a5a247c1f48221003e23442ec801d10a620241658a3e804b013c35c876f00220ee4614820715ea03fc42284c5160e09545878101163608845778093003a2344048402189ce00441dc820f0a5a247c1f4822111a20d7c0108a1f004a039c614820701fe182c26284c915e2024c1cb8605001a1942012c35f0a6600441dc8399003e084c01f82a5013a1dfc11c805b00e60f4a00fc2a719dd006e47f816f08b602042284001800202d2005c00111dd001e439815510d9000e23589d68003002c00383a30006000403a84b90a2e136428e84dd097a006c16382b509420e744b18ac314ba0e2403d401b800e000c00080750a2e136428e84dd094a066c0f2814510fa03bc0228058801703ac00040078006000403a85170a3a1efc001800715c201d454f800100160b1c0218ad28017001c0018ae100ea2a7c56f84890289001e07980008007000403a84b90a2e136426d84dd097a066c0f286cb104e09ac2c980f301de03ac3bb8c0f018625445214001801612e400f8007097a00ac00180750a2e147425282c3073a0af40008027004a2a5a000c001020a000c03a85170a3a1294190860500560af400d8007141628045018a0912de285a013c4b9003e001c25e802b000601d428b851d094a0b0c1ce82bd003601940138067004a29f2013c0750a2e14742528025156d002e00081050016147c25f84bd065e07240e88bbb05ce149c32180268057))) (q (ReplayFast.packedGroup 4 0x360058011007a007426b85150b3a02040f0800c8023007426b85150b3a18842ff85df0c8e184400580010042022c028803900a604c410080c3004d0036100813100a5002e005801d09ae07e40348043002e30dc006400b804e001401f817b001607e400b807a80170d4402583a50b0e0142002c01d09ae00140048001009e000c020400589ae007412385df0c8e0014004800a800b0024000801d000a091c26b802b04aa01b2002c009018600140388032800b135c123801d000200140088061005a002402d8003800601d2008c001004a017c02e4005803a135c12380010a2a167431d85d70c6a16942ef864703f20194008803b0672007c0288133026e0014013804906c6011c043807f095a0d4c5c8819d07da11bc0374011848e007400881610d0203dc1f2835f07a20b5c171802112ca007a008c051048e07e400e84d70a2a1674032813108c2069403e8bbf03ae135c123801d0c7615c40fc8005021603dc1f2808e801b07e402280790cba00da005c00101220132000c145002600040188033049a008c332800500ad00060a2800b000219940098237004e00cc025800700c6194c05e8249185200fa005c95100030ee40098017011a196c000820b040a0c3415280e711bd00060098017011a196c033801f07720044332813106c2) (q (ReplayFast.packedGroup 3 0xc04a4005800a00c2001c01f0096009c001803b04fe000419c8a5100e9000e11b800300120152001c0010106000c0058009007e0954017400b803a01ac64a400380060b5c00280310112002c006802103d219bc1f28053027e007c008847d048a0f3c1298161031100461f2866f01fa00a414481f71779003600282f30061002e00280310cde00340004003800a00c400080030cde002c006c46508d2006c010400b800a00c43378053003e04c40008075002a19ec220825317f20082001c051003a0024017803f00060002002c005007e0164025801d09ae002c0048001090a00440068077010613b464a82530069) (ReplayFast.packedGroup 2 0x3c000800300ea258c018801f028a021c00e80b6800301d400180010026007c2008087006200cc0f083e306b2007420c400396c600060048075000211ac27480050cca000c0198027005e092426a8172800b009c01f8003002e25440038005185202f43328351158e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21539 : (runProg 6 (evenMask 217) (s21539,get4 s21539 0) p21539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h76 h80 h84 h94 h96 h100 h109 h114 h115 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21539 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5062 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1313,Z5978,Z1313,Z1313⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨Z265,(R (R (R Z5179 u20 20) u84 84) u114 114),Z265,Z265⟩,⟨Z1732,Z6426,Z1732,Z1732⟩,(R (R Z2876 u115 115) u127 127),(R Z4110 u78 78)⟩,⟨⟨Z657,(R Z5377 u115 115),Z657,Z657⟩,⟨Z1954,Z7264,Z1954,Z1954⟩,(R u28 Z3081 28),Z4308⟩,⟨⟨Z1079,Z5713,Z1079,Z1079⟩,Z2189,Z3521,(R (R Z4930 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5083 u20 20) u84 84) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1391 u92 92),Z6054,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2623,Z3840⟩,⟨⟨(R u7 Z337 7),Z5211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1791,Z6522,Z1791,Z1791⟩,Z2926,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5406 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),Z7627,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3207 126),Z4548⟩,⟨⟨(R Z1124 u94 94),Z5757,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2241,Z3583,(R Z4955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5106 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6150,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2740 u54 54) u61 61),Z3879⟩,⟨⟨Z450,Z5273,Z450,Z450⟩,⟨(R u100 Z1860 100),Z6642,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 Z2955 121),(R (R Z4178 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),(R Z5467 u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,(R Z2053 u36 36),Z3337,(R Z4602 u115 115)⟩,⟨⟨(R u71 Z1169 71),Z5784,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2284 76),Z3665,(R Z4977 u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5151 u20 20) u84 84) u114 114),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6262,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u126 Z2818 126),(R Z4058 u78 78)⟩,⟨⟨(R u76 Z523 76),(R Z5333 u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u109 Z1902 109),Z6698,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u63 (R u57 Z3019 57) 63),Z4239⟩,⟨⟨Z1023,(R Z5545 u114 114),Z1023,Z1023⟩,(R u121 Z2123 121),Z3413,(R (R (R Z4905 u20 20) u78 78) u84 84)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5843 u112 112) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 Z2368 62),Z3729,(R Z5027 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1339 u94 94),Z5998,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 Z2518 57),Z3808⟩,⟨⟨Z292,(R (R (R Z5184 u20 20) u84 84) u115 115),Z292,Z292⟩,⟨(R u100 Z1739 100),Z6442,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2885,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R Z676 u16 16),(R Z5383 u112 112),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1974,Z7330,Z1974,Z1974⟩,Z3118,(R Z4350 u115 115)⟩,⟨⟨Z1087,(R (R Z5732 u112 112) u114 114),Z1087,Z1087⟩,Z2198,Z3531,(R Z4935 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5088 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),Z6074,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,Z2635,Z3860⟩,⟨⟨(R u7 Z344 7),Z5224,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1817 u115 115),Z6574,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2930,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z5413,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),Z7827,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4563 u112 112)⟩,⟨⟨Z1129,(R (R Z5769 u112 112) u115 115),Z1129,Z1129⟩,Z2248,Z3613,(R (R Z4960 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5111 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u62 Z1509 62),Z6166,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2745 u61 61),Z3883⟩,⟨⟨(R u76 Z469 76),(R Z5294 u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u100 Z1864 100),Z6653,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u121 Z2962 121),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R Z915 u114 114),Z5479,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u100 Z2062 100),Z3355,Z4616⟩,⟨⟨(R u71 Z1175 71),(R Z5799 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u109 Z2339 109),Z3677,(R (R Z5007 u78 78) u115 115)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z5155 u20 20) u84 84),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6370,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R u63 Z2827 63),(R Z4067 u78 78)⟩,⟨⟨(R u76 Z574 76),Z5337,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1920,Z6816,Z1920,Z1920⟩,(R u63 (R u57 Z3029 57) 63),Z4259⟩,⟨⟨Z1051,(R Z5552 u112 112),Z1051,Z1051⟩,Z2136,Z3428,(R (R (R Z4911 u20 20) u78 78) u84 84)⟩,⟨⟨(R u121 Z1268 121),(R Z5850 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2401,Z3760,(R (R Z5040 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5071 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1347 28),Z6014,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2551 121),Z3827⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5197,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u100 Z1751 100),Z6486,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4127 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z5397 u112 112) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1984 7),Z7563,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z3190 62),Z4516⟩,⟨⟨(R Z1101 u54 54),(R (R Z5738 u114 114) u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2226,Z3546,(R Z4943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1469 u61 61),Z6090,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2667,Z3866⟩,⟨⟨(R u1 Z398 1),Z5233,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1849 100),Z6614,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2945 57),(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨Z864,Z5427,Z864,Z864⟩,Z2030,(R u126 (R u96 Z3303 96) 126),Z4574⟩,⟨⟨(R u7 Z1145 7),(R (R Z5774 u114 114) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2270 100),Z3635,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 Z1520 62),Z6198,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2769 u125 125),Z3911⟩,⟨⟨(R u76 Z481 76),(R Z5301 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u100 Z1868 100),Z6670,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u62 (R u57 Z2966 57) 62),Z4211⟩,⟨⟨Z935,(R (R Z5494 u114 114) u115 115),Z935,Z935⟩,(R u57 Z2086 57),Z3373,(R Z4666 u112 112)⟩,⟨⟨(R Z1205 u20 20),(R Z5805 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R u109 Z2346 109) u125 125),Z3707,(R (R Z5014 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5162 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1666 1),Z6390,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2836 63),(R Z4088 u78 78)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5367 u114 114),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1931,Z7005,Z1931,Z1931⟩,(R u57 Z3033 57),Z4280⟩,⟨⟨Z1067,(R Z5574 u114 114),Z1067,Z1067⟩,Z2159,Z3456,(R (R (R (R Z4916 u20 20) u78 78) u84 84) u115 115)⟩,⟨⟨(R u121 Z1276 121),(R Z5860 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u109 Z2438 109),Z3775,(R (R Z5045 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5078 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1384,Z6030,Z1384,Z1384⟩,(R Z2585 u54 54),Z3833⟩,⟨⟨(R u71 Z329 71),(R Z5203 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1765,Z6506,Z1765,Z1765⟩,Z2911,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5401 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z7598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3201 126),(R Z4531 u114 114)⟩,⟨⟨Z1108,(R Z5745 u115 115),Z1108,Z1108⟩,Z2237,Z3566,(R Z4948 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5099 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,(R u100 Z2709 100),Z3875⟩,⟨⟨(R u65 Z431 65),(R Z5263 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1854 100),Z6633,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 Z2949 121),(R (R (R Z4168 u20 20) u84 84) u114 114)⟩,⟨⟨(R Z885 u20 20),Z5460,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2044,Z3319,Z4584⟩,⟨⟨(R u71 Z1161 71),(R Z5779 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u100 (R u76 Z2277 76) 100),Z3649,(R (R Z4972 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5145 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u63 Z1572 63),Z6218,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u126 Z2806 126),(R (R (R Z4050 u20 20) u78 78) u84 84)⟩,⟨⟨Z493,Z5324,Z493,Z493⟩,⟨(R Z1893 u45 45),Z6682,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4228 u112 112)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z5504,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u121 (R u109 Z2115 109) 121),Z3384,(R Z4683 u114 114)⟩,⟨⟨Z1212,Z5812,Z1212,Z1212⟩,(R u62 Z2362 62),Z3715,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1698 65),Z6406,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2872 u115 115) u127 127),(R (R Z4099 u78 78) u114 114)⟩,⟨⟨Z602,Z5371,Z602,Z602⟩,⟨(R Z1948 u54 54),Z7218,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u121 Z3060 121),Z4298⟩,⟨⟨Z1075,Z5708,Z1075,Z1075⟩,Z2185,Z3495,(R Z4921 u78 78)⟩,⟨⟨Z1288,Z5954,Z1288,Z1288⟩,(R (R Z2477 u16 16) u64 64),Z3782,(R Z5054 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5063 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1322,Z5982,Z1322,Z1322⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨Z267,(R (R (R Z5180 u20 20) u84 84) u114 114),Z267,Z267⟩,⟨(R Z1733 u36 36),Z6430,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R (R Z2877 u115 115) u127 127),(R Z4111 u78 78)⟩,⟨⟨Z660,Z5378,Z660,Z660⟩,⟨Z1963,Z7287,Z1963,Z1963⟩,(R u28 Z3091 28),Z4330⟩,⟨⟨Z1081,Z5715,Z1081,Z1081⟩,Z2191,Z3524,(R (R Z4931 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5084 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1392 u92 92),Z6058,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2629,Z3854⟩,⟨⟨(R u7 Z338 7),(R Z5216 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u100 Z1792 100),Z6526,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2927,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5408 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),Z7628,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126),Z4554⟩,⟨⟨(R Z1126 u94 94),Z5758,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2242,Z3585,(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6154,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2741 u54 54) u61 61),Z3880⟩,⟨⟨Z459,Z5275,Z459,Z459⟩,⟨(R u100 Z1861 100),Z6646,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u121 Z2956 121),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R Z5468 u115 115),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R Z2055 u36 36),Z3351,Z4608⟩,⟨⟨(R u71 Z1171 71),Z5786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 (R u76 Z2288 76) 100),Z3671,(R Z5002 u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z5152 u20 20) u84 84) u115 115),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6350,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R Z2821 u114 114),(R Z4059 u78 78)⟩,⟨⟨(R u76 Z529 76),(R Z5334 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u109 Z1905 109),Z6702,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u57 Z3020 57),Z4240⟩,⟨⟨Z1032,Z5547,Z1032,Z1032⟩,(R u121 Z2125 121),Z3422,(R (R (R Z4906 u20 20) u78 78) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5844 u112 112) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u109 Z2380 109) 126),Z3756,(R (R (R Z5036 u78 78) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5068 u20 20) u84 84) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6002,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u57 Z2521 57),Z3809⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z5185 u20 20) u84 84) u115 115),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u100 Z1740 100),Z6446,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2888,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z677,(R Z5385 u115 115),Z677,Z677⟩,⟨Z1975,Z7366,Z1975,Z1975⟩,(R Z3119 u92 92),Z4354⟩,⟨⟨Z1088,(R (R Z5733 u112 112) u115 115),Z1088,Z1088⟩,Z2204,Z3533,(R Z4937 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z5091 u20 20) u84 84),Z35,Z35⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),Z6078,(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32)⟩,Z2637,Z3861⟩,⟨⟨Z387,Z5225,Z387,Z387⟩,⟨(R u100 Z1845 100),Z6594,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2939 57),(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5415,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2021 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4564 u112 112)⟩,⟨⟨(R u7 Z1132 7),(R Z5770 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2254,Z3620,(R (R Z4961 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5112 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 Z1510 62),Z6178,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2761,Z3884⟩,⟨⟨(R u76 Z470 76),(R Z5296 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u100 Z1865 100),Z6658,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u121 Z2963 121),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5490 u112 112),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R u100 Z2068 100),Z3357,(R (R Z4651 u112 112) u114 114)⟩,⟨⟨Z1182,(R (R Z5802 u114 114) u115 115),Z1182,Z1182⟩,(R (R u109 Z2342 109) u125 125),Z3679,(R Z5008 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z5158 u20 20) u84 84) u112 112),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6374,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u63 Z2830 63),(R Z4082 u78 78)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5338,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1924,Z6955,Z1924,Z1924⟩,(R u63 (R u57 Z3030 57) 63),Z4274⟩,⟨⟨Z1053,Z5557,Z1053,Z1053⟩,Z2145,Z3451,(R (R (R Z4912 u20 20) u78 78) u84 84)⟩,⟨⟨(R u121 Z1270 121),(R (R Z5853 u114 114) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u63 Z2407 63),Z3761,(R (R (R Z5042 u78 78) u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5073 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1349 28),Z6018,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2576,Z3828⟩,⟨⟨(R u7 Z317 7),Z5198,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u100 Z1753 100),Z6490,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2907,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5398 u112 112) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),Z7566,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3193 62),Z4518⟩,⟨⟨(R Z1102 u54 54),(R Z5739 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2232,Z3547,(R (R Z4945 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5096 u20 20) u84 84) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1470 u61 61),Z6094,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2668,Z3868⟩,⟨⟨(R u65 Z418 65),Z5258,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1850 100),Z6622,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u57 Z2946 57),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨Z873,Z5428,Z873,Z873⟩,Z2032,(R u126 (R u96 Z3305 96) 126),Z4575⟩,⟨⟨(R u7 Z1146 7),(R Z5775 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2271,Z3642,(R Z4968 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1553,Z6202,Z1553,Z1553⟩,(R Z2770 u125 125),(R Z3947 u112 112)⟩,⟨⟨(R u76 Z482 76),Z5308,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u100 Z1869 100),Z6674,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u62 (R u57 Z2970 57) 62),Z4216⟩,⟨⟨(R Z938 u20 20),(R Z5495 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u57 Z2091 57),Z3375,(R Z4668 u112 112)⟩,⟨⟨(R Z1206 u32 32),(R Z5807 u115 115),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R (R u109 Z2347 109) u125 125),Z3708,(R (R Z5015 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5163 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1672 1),Z6394,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 Z2840 63),(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5368 u115 115),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1937,Z7065,Z1937,Z1937⟩,(R u57 Z3034 57),(R Z4286 u112 112)⟩,⟨⟨Z1070,(R Z5575 u114 114),Z1070,Z1070⟩,Z2161,Z3458,(R (R (R Z4917 u20 20) u78 78) u84 84)⟩,⟨⟨(R u121 Z1277 121),(R Z5864 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3776,(R (R Z5047 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5079 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1388 u92 92),Z6034,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2586 u54 54),Z3835⟩,⟨⟨(R u71 Z332 71),Z5204,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1779,Z6510,Z1779,Z1779⟩,Z2914,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5403 u114 114) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z7601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126),Z4539⟩,⟨⟨Z1109,Z5748,Z1109,Z1109⟩,Z2238,Z3568,(R Z4949 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5100 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1487,Z6134,Z1487,Z1487⟩,(R (R (R Z2714 u84 84) u114 114) u115 115),Z3876⟩,⟨⟨Z436,Z5264,Z436,Z436⟩,⟨(R u100 Z1855 100),Z6634,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u121 Z2951 121),(R (R (R Z4170 u20 20) u84 84) u115 115)⟩,⟨⟨(R Z887 u20 20),Z5462,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2045,Z3325,(R Z4594 u112 112)⟩,⟨⟨(R u71 Z1163 71),(R Z5780 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u76 Z2278 76),Z3651,(R (R Z4973 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5146 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z1580 96),Z6222,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u126 Z2807 126),(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨Z512,Z5325,Z512,Z512⟩,⟨(R Z1897 u45 45),Z6685,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4231 u114 114)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5540,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u121 Z2117 121),Z3385,Z4711⟩,⟨⟨(R u96 Z1217 96),(R (R (R Z5838 u112 112) u114 114) u115 115),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u62 Z2364 62),Z3716,(R (R Z5022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5175 u20 20) u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1712,Z6414,Z1712,Z1712⟩,(R (R Z2873 u115 115) u127 127),(R (R Z4102 u78 78) u115 115)⟩,⟨⟨Z605,Z5373,Z605,Z605⟩,⟨(R Z1949 u54 54),Z7223,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R Z3069 u115 115) u127 127),Z4299⟩,⟨⟨Z1076,(R Z5710 u112 112),Z1076,Z1076⟩,Z2186,Z3498,(R Z4922 u78 78)⟩,⟨⟨(R u28 Z1299 28),Z5958,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R Z2478 u16 16) u64 64),Z3784,(R (R Z5057 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5064 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5986,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u57 Z2515 57),Z3805⟩,⟨⟨Z268,(R (R (R Z5181 u20 20) u84 84) u114 114),Z268,Z268⟩,⟨(R Z1734 u36 36),Z6434,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2878,(R Z4114 u78 78)⟩,⟨⟨Z669,Z5379,Z669,Z669⟩,⟨Z1968,Z7292,Z1968,Z1968⟩,(R Z3092 u64 64),Z4334⟩,⟨⟨Z1082,(R Z5718 u112 112),Z1082,Z1082⟩,Z2194,Z3527,(R (R Z4932 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5085 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1393,Z6066,Z1393,Z1393⟩,Z2632,Z3858⟩,⟨⟨(R u7 Z340 7),(R Z5217 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u100 Z1793 100),Z6530,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2928,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5410 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z7632,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z3231 63),Z4556⟩,⟨⟨(R Z1127 u94 94),Z5759,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2243,Z3589,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5109 u20 20) u84 84) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6158,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2743 u54 54) u61 61),Z3881⟩,⟨⟨Z460,Z5281,Z460,Z460⟩,⟨(R u100 Z1862 100),Z6649,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2957 121),(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5469,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u100 Z2057 100),Z3352,Z4610⟩,⟨⟨(R u71 Z1172 71),(R (R Z5796 u112 112) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u109 Z2330 109),Z3674,(R (R Z5005 u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5153 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u96 Z1641 96),Z6354,(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2825,(R Z4060 u78 78)⟩,⟨⟨(R Z545 u79 79),(R Z5335 u115 115),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u109 Z1911 109),Z6705,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u57 Z3021 57),Z4243⟩,⟨⟨Z1044,Z5548,Z1044,Z1044⟩,(R u121 (R u109 Z2126 109) 121),Z3425,(R (R (R Z4907 u20 20) u78 78) u84 84)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5845 u112 112) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 (R u109 Z2382 109) 126),Z3758,(R (R (R Z5037 u78 78) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5069 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1341,Z6006,Z1341,Z1341⟩,(R u57 Z2522 57),Z3823⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5188 u20 20) u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1743,Z6450,Z1743,Z1743⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R Z678 u16 16),Z5386,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1976,Z7535,Z1976,Z1976⟩,(R Z3120 u92 92),Z4362⟩,⟨⟨Z1093,(R Z5734 u112 112),Z1093,Z1093⟩,Z2207,Z3534,(R Z4941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5092 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1447,Z6082,Z1447,Z1447⟩,Z2638,Z3862⟩,⟨⟨(R u1 Z389 1),(R Z5229 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1847 100),Z6602,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u57 Z2940 57),(R (R (R Z4161 u20 20) u84 84) u112 112)⟩,⟨⟨(R u65 Z856 65),Z5421,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4566 u114 114)⟩,⟨⟨(R u7 Z1135 7),(R Z5771 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2264 u12 12) u36 36),Z3632,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5113 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 Z1518 62),Z6182,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2766 u125 125),Z3885⟩,⟨⟨Z476,(R (R Z5298 u114 114) u115 115),Z476,Z476⟩,⟨(R u100 Z1866 100),Z6661,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R u121 Z2964 121) u125 125),Z4190⟩,⟨⟨Z917,(R Z5491 u112 112),Z917,Z917⟩,(R (R Z2080 u72 72) u112 112),Z3359,(R Z4659 u112 112)⟩,⟨⟨Z1198,(R Z5803 u114 114),Z1198,Z1198⟩,(R (R u109 Z2344 109) u125 125),Z3691,(R Z5010 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5159 u20 20) u84 84) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1659,Z6378,Z1659,Z1659⟩,(R u63 Z2833 63),(R Z4084 u78 78)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5363,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1925,Z6957,Z1925,Z1925⟩,(R u63 (R u57 Z3031 57) 63),Z4276⟩,⟨⟨Z1054,(R (R Z5566 u112 112) u114 114),Z1054,Z1054⟩,Z2151,Z3452,(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112)⟩,⟨⟨(R u121 Z1271 121),(R (R Z5855 u114 114) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u63 Z2409 63),Z3762,(R (R Z5043 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5074 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1352,Z6022,Z1352,Z1352⟩,(R Z2581 u54 54),Z3829⟩,⟨⟨(R u71 Z325 71),(R Z5201 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1756,Z6498,Z1756,Z1756⟩,Z2908,(R (R Z4129 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5399 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1990 7),Z7576,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z4520⟩,⟨⟨Z1103,(R Z5741 u114 114),Z1103,Z1103⟩,Z2233,Z3550,(R (R Z4946 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5097 u20 20) u84 84) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1472 u61 61),Z6114,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2671,Z3873⟩,⟨⟨(R u65 Z424 65),(R Z5261 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1851 100),Z6625,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2947 57),(R (R (R Z4166 u20 20) u84 84) u114 114)⟩,⟨⟨Z882,(R Z5458 u114 114),Z882,Z882⟩,Z2033,Z3317,Z4576⟩,⟨⟨(R u7 Z1148 7),(R Z5776 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u76 Z2272 76),Z3644,(R Z4969 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5143 u20 20) u84 84) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u63 Z1566 63),Z6206,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2771 u125 125),Z3959⟩,⟨⟨Z486,Z5313,Z486,Z486⟩,⟨(R u100 Z1870 100),Z6677,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u62 (R u57 Z2971 57) 62),Z4220⟩,⟨⟨(R Z940 u20 20),(R Z5496 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2093 57),Z3380,(R Z4679 u114 114)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),(R Z5809 u115 115),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2348,Z3710,(R (R Z5016 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z5172 u20 20) u84 84) u112 112) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1689 65),Z6398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2854,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5369,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1942,Z7103,Z1942,Z1942⟩,(R u121 Z3047 121),(R Z4288 u112 112)⟩,⟨⟨Z1072,Z5581,Z1072,Z1072⟩,Z2162,Z3489,(R (R (R Z4918 u20 20) u78 78) u84 84)⟩,⟨⟨(R u121 Z1279 121),(R Z5866 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2459,Z3778,(R Z5051 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5081 u20 20) u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1389 u92 92),Z6046,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2619,Z3837⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z5206,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R Z1787 u36 36),Z6514,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2923,(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5404 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),Z7603,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3204 126),Z4543⟩,⟨⟨Z1114,(R Z5754 u112 112),Z1114,Z1114⟩,Z2239,Z3570,(R Z4950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5104 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1490,Z6138,Z1490,Z1490⟩,Z2719,Z3877⟩,⟨⟨Z440,(R Z5271 u114 114),Z440,Z440⟩,⟨(R u100 Z1856 100),Z6638,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u121 Z2952 121),(R (R (R Z4172 u20 20) u84 84) u115 115)⟩,⟨⟨Z895,Z5464,Z895,Z895⟩,Z2046,Z3326,(R Z4596 u112 112)⟩,⟨⟨(R u71 Z1165 71),(R Z5781 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 Z2282 100),Z3661,(R Z4975 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5148 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1581 96),Z6226,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u126 Z2812 126),(R Z4055 u78 78)⟩,⟨⟨(R Z514 u12 12),Z5330,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u109 Z1899 109),Z6690,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4233 u115 115)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z5542,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u121 Z2119 121),Z3388,Z4714⟩,⟨⟨(R u96 Z1223 96),(R (R Z5840 u112 112) u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u62 Z2365 62),Z3722,(R (R Z5023 u78 78) u114 114)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5176 u20 20) u84 84) u112 112),Z247,Z247⟩,⟨Z1720,Z6418,Z1720,Z1720⟩,(R Z2874 u115 115),(R Z4106 u78 78)⟩,⟨⟨(R u109 Z644 109),(R Z5375 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1950 u54 54),Z7224,(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3071,Z4302⟩,⟨⟨Z1077,(R Z5711 u114 114),Z1077,Z1077⟩,Z2187,Z3505,(R Z4926 u78 78)⟩,⟨⟨(R u28 Z1300 28),Z5962,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R Z2480 u16 16) u64 64),Z3786,(R (R Z5058 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5994,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u57 Z2516 57),Z3806⟩,⟨⟨Z270,(R (R (R Z5183 u20 20) u84 84) u115 115),Z270,Z270⟩,⟨(R Z1735 u36 36),Z6438,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2884,(R Z4116 u78 78)⟩,⟨⟨(R Z675 u16 16),Z5380,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1971,Z7328,Z1971,Z1971⟩,Z3105,(R Z4346 u114 114)⟩,⟨⟨Z1084,Z5723,Z1084,Z1084⟩,Z2196,Z3528,(R Z4933 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5086 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z1398 28),Z6070,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2634,Z3859⟩,⟨⟨(R u7 Z341 7),Z5218,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u100 Z1796 100),Z6570,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2929,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5412,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),Z7795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4562 u112 112)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5768 u112 112) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2245,Z3596,(R (R Z4959 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5110 u20 20) u84 84) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 Z1507 62),Z6162,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2744 u54 54) u61 61),Z3882⟩,⟨⟨(R Z461 u12 12),Z5283,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u100 Z1863 100),Z6650,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u121 Z2961 121),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z5471,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,Z2059,Z3353,Z4614⟩,⟨⟨(R u71 Z1174 71),(R Z5798 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u109 Z2336 109),Z3675,(R (R Z5006 u78 78) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z5154 u20 20) u84 84),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6358,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,Z2826,(R Z4062 u78 78)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5336,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u109 Z1914 109),Z6710,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z3022 57),Z4254⟩,⟨⟨Z1050,Z5549,Z1050,Z1050⟩,(R u121 (R u109 Z2128 109) 121),Z3427,(R (R (R Z4910 u20 20) u78 78) u84 84)⟩,⟨⟨(R u121 Z1265 121),(R Z5848 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2391 126),Z3759,(R (R Z5038 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5070 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1346 28),Z6010,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u121 Z2550 121),Z3826⟩,⟨⟨(R Z296 u72 72),(R (R Z5190 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u100 Z1749 100),Z6478,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z5388,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1981 7),Z7561,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3123 u92 92),Z4407⟩,⟨⟨(R Z1098 u54 54),(R Z5736 u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2212,Z3545,(R Z4942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5093 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1461,Z6086,Z1461,Z1461⟩,Z2666,Z3863⟩,⟨⟨(R u1 Z392 1),Z5231,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1848 100),Z6606,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2941 57),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z859,(R Z5424 u112 112),Z859,Z859⟩,(R u71 Z2023 71),(R u126 Z3301 126),(R Z4568 u114 114)⟩,⟨⟨(R u7 Z1137 7),(R Z5772 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2266 u12 12) u36 36),Z3633,(R Z4963 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5138 u20 20) u84 84),Z88,Z88⟩,⟨(R u62 Z1519 62),Z6190,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2767 u125 125),(R Z3899 u78 78)⟩,⟨⟨(R u76 Z480 76),(R Z5299 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u100 Z1867 100),Z6666,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2965,Z4192⟩,⟨⟨Z932,(R Z5492 u112 112),Z932,Z932⟩,Z2083,Z3372,(R Z4662 u112 112)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),(R Z5804 u114 114),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R (R u109 Z2345 109) u125 125),Z3696,(R Z5012 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5160 u20 20) u84 84) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1663 1),Z6386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2834 63),(R Z4086 u78 78)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5366 u112 112),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1928,Z6967,Z1928,Z1928⟩,(R u57 Z3032 57),Z4278⟩,⟨⟨Z1058,(R Z5568 u112 112),Z1058,Z1058⟩,Z2157,Z3454,(R (R (R (R Z4915 u20 20) u78 78) u84 84) u114 114)⟩,⟨⟨(R u121 Z1274 121),(R Z5858 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u63 Z2411 63),Z3763,(R (R Z5044 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5077 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1358,Z6026,Z1358,Z1358⟩,(R Z2582 u54 54),Z3830⟩,⟨⟨(R u71 Z326 71),(R Z5202 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1763 u114 114),Z6502,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2910,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5400 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z7586,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3200 126),(R Z4528 u112 112)⟩,⟨⟨Z1105,(R Z5743 u115 115),Z1105,Z1105⟩,Z2236,Z3551,(R (R Z4947 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5098 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1484,Z6118,Z1484,Z1484⟩,Z2677,Z3874⟩,⟨⟨(R u65 Z430 65),(R Z5262 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u100 Z1852 100),Z6626,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R u57 Z2948 57) u61 61),(R (R (R Z4167 u20 20) u84 84) u114 114)⟩,⟨⟨Z884,(R Z5459 u115 115),Z884,Z884⟩,Z2038,Z3318,Z4582⟩,⟨⟨(R u71 Z1158 71),(R Z5777 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 Z2276 100),Z3647,(R Z4970 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5144 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u63 Z1571 63),Z6214,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u126 Z2800 126),Z3967⟩,⟨⟨(R Z491 u78 78),Z5323,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1871,Z6678,Z1871,Z1871⟩,(R u62 (R u57 Z2972 57) 62),(R Z4227 u112 112)⟩,⟨⟨(R Z964 u84 84),(R Z5499 u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u121 Z2112 121),Z3382,(R Z4682 u114 114)⟩,⟨⟨(R u96 Z1210 96),Z5811,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u62 Z2360 62),Z3713,(R Z5017 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5173 u20 20) u84 84) u112 112) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1692 65),Z6402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2855,(R (R Z4098 u78 78) u114 114)⟩,⟨⟨Z599,Z5370,Z599,Z599⟩,⟨(R Z1945 u54 54),Z7141,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u121 Z3048 121),(R Z4290 u114 114)⟩,⟨⟨Z1073,Z5582,Z1073,Z1073⟩,Z2183,Z3491,(R (R (R Z4919 u20 20) u78 78) u84 84)⟩,⟨⟨(R u121 Z1280 121),Z5869,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2475 u64 64),Z3780,(R Z5052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5082 u20 20) u84 84) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1390 u92 92),Z6050,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2620,Z3839⟩,⟨⟨(R u7 Z335 7),Z5208,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1788 u36 36),Z6518,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2925,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5405 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),Z7604,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3205 126),Z4546⟩,⟨⟨(R Z1123 u94 94),(R Z5755 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2240,Z3582,(R Z4952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5105 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6142,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2735,Z3878⟩,⟨⟨Z446,(R Z5272 u115 115),Z446,Z446⟩,⟨(R u100 Z1858 100),Z6641,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u121 Z2953 121),(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z907,(R Z5466 u112 112),Z907,Z907⟩,Z2050,Z3335,(R Z4598 u114 114)⟩,⟨⟨(R u71 Z1167 71),Z5783,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u100 (R u76 Z2283 76) 100),Z3663,(R Z4976 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z1584 96),Z6238,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u126 Z2813 126),(R Z4056 u78 78)⟩,⟨⟨(R Z515 u12 12),Z5331,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1900,Z6694,Z1900,Z1900⟩,Z3018,(R Z4236 u115 115)⟩,⟨⟨(R Z969 u115 115),(R Z5544 u112 112),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u121 (R u109 Z2121 109) 121),Z3390,(R (R (R Z4904 u20 20) u78 78) u84 84)⟩,⟨⟨Z1235,(R (R Z5841 u112 112) u114 114),Z1235,Z1235⟩,(R u62 Z2367 62),Z3727,(R Z5025 u78 78)⟩⟩,⟨⟨⟨Z262,(R (R (R (R Z5178 u20 20) u84 84) u114 114) u115 115),Z262,Z262⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,(R Z2875 u127 127),(R Z4107 u78 78)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5376 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1951,Z7261,Z1951,Z1951⟩,(R u28 Z3080 28),Z4306⟩,⟨⟨Z1078,(R Z5712 u115 115),Z1078,Z1078⟩,Z2188,Z3519,(R Z4927 u78 78)⟩,⟨⟨(R u28 Z1302 28),Z5974,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2507,Z3789,(R (R Z5059 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21539 ok21539)
