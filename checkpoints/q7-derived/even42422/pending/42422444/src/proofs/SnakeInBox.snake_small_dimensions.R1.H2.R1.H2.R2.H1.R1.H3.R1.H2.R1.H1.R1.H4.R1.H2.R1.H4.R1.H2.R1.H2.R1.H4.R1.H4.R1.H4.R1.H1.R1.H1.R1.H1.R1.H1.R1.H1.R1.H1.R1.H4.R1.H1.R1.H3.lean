import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33047 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265042150715703230492) (lf 155653) (lf 155653)) (node (lf 8707709976289488486564) (lf 1103475378200330276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 8560036929110215540756) (lf 14698586323) (lf 14698586323)) (lf 206716307161192)) (node (node (lf 10805715085) (lf 112163608428616) (lf 10805715085) (lf 10805715085)) (node (lf 1107989973884518550) (lf 1130514569895690302) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17114603727) (lf 909828290133966874) (lf 17114603727) (lf 17114603727)) (lf 3162383)) (node (node (lf 88521223348365) (lf 136353669906516) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 792723697592205320) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 828755801064947750) (lf 128108608643271) (lf 128108608643271)) (lf 3342667)) (node (node (lf 827429) (lf 1130488178260787212) (lf 827429) (lf 827429)) (node (lf 129206509478091) (lf 7674539165976971395084) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 8560262136579375169606) (lf 15906726093) (lf 15906726093)) (lf 128653330300956))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 1103512761596231716) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070630109332) (lf 7674755343157132083220) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2089211)) (node (node (lf 10403111059) (lf 9150611991234194735176) (lf 10403111059) (lf 10403111059)) (node (lf 8523341855) (lf 1130534363923857512) (lf 8523341855) (lf 8523341855)) (node (lf 12986944727638820388896) (lf 936849888300892192) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3277083)) (node (node (lf 10805829787) (lf 9371972933313251541088) (lf 10805829787) (lf 10805829787)) (node (lf 15369674885) (lf 101166478606344) (lf 15369674885) (lf 15369674885)) (node (lf 9076870068535266394278) (lf 7969903258232626429990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987)) (node (node (lf 3288653861) (lf 1103478675661520916) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082829) (lf 828755799320117260) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994799) (lf 1572928))) (node (node (node (lf 9887797121270329483268) (lf 8634031084182186917932) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106114751766673) (lf 1103478677137915946) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622493385) (lf 7674584207470803320854) (lf 123709622493385) (lf 123709622493385)) (lf 210015244697710)) (node (node (lf 954848892909928580) (lf 8412724216084984234060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421873) (lf 891794094777597960) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 6494019616045590200356) (lf 15772459235) (lf 15772459235)) (lf 3457325)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457260597442) (lf 936853181466918920) (lf 126457260597442) (lf 126457260597442)) (node (lf 136904835916005) (lf 972878686393663536) (lf 136904835916005) (lf 136904835916005)) (lf 3359091)) (node (node (lf 10994736874783114616866) (lf 1130500273559961622) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14027448519) (lf 5682272796012252938260) (lf 14027448519) (lf 14027448519)) (lf 2056437) (lf 1736788))) (node (node (node (lf 1695889) (lf 8412670166292385923136) (lf 1695889) (lf 1695889)) (node (lf 12819308695) (lf 1130514568956166192) (lf 12819308695) (lf 12819308695)) (node (lf 14698504347) (lf 828750302701420570) (lf 14698504347) (lf 14698504347)) (lf 3162371)) (node (node (lf 981871590655615122) (lf 9371927890719907987540) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9445602264933595545776) (lf 792718200033984520) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425509) (lf 936849888569327652) (lf 128108474425509) (lf 128108474425509)) (lf 3309887)) (node (node (lf 2886000675) (lf 134701985955848) (lf 2886000675) (lf 2886000675)) (node (lf 15638012103) (lf 6124985642184786214924) (lf 15638012103) (lf 15638012103)) (node (lf 131407411962027) (lf 1071965575314260038) (lf 131407411962027) (lf 131407411962027)) (lf 3416479)) (node (node (lf 11068532859376786243596) (lf 1130517866014703642) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085573321) (lf 828750302298767380) (lf 123709085573321) (lf 123709085573321)) (lf 2007269) (lf 1917034)))) (node (node (node (node (lf 548899) (lf 8265060165114212745244) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 134702523777060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 7969786154746709934100) (lf 14698569875) (lf 14698569875)) (lf 141303956299961)) (node (node (lf 14027071633) (lf 8412670170690432434248) (lf 14027071633) (lf 14027071633)) (node (lf 21072691242) (lf 1130534361105285182) (lf 21072691242) (lf 21072691242)) (node (lf 139653010899150) (lf 7969849208440028119066) (lf 139653010899150) (lf 139653010899150)) (lf 3293455)) (node (node (lf 720662262378037388) (lf 8634085152666482901082) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867587) (lf 936838887815544840) (lf 14295867587) (lf 14295867587)) (node (lf 131407277777063) (lf 7969786164642314584102) (lf 131407277777063) (lf 131407277777063)) (lf 3342673)) (node (node (lf 94569074278532) (lf 1130496974353940492) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 828750301761896460) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 8781695132953935151192) (lf 15906480301) (lf 15906480301)) (lf 109962706092076))) (node (node (node (lf 10000375941) (lf 128653330300956) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 1130500274633703462) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 8560262109091584475156) (lf 1777753) (lf 1777753)) (lf 25502253148)) (node (node (lf 14161240211) (lf 136352864600136) (lf 14161240211) (lf 14161240211)) (node (lf 17114341567) (lf 738667307118723080) (lf 17114341567) (lf 17114341567)) (node (lf 17248821457) (lf 7969885240535582031904) (lf 17248821457) (lf 17248821457)) (lf 3277089)) (node (node (lf 10671579287) (lf 9150639026026098540640) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696379524) (lf 891809487940616200) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 9076870067985174806694) (lf 8781695105466144456742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225)) (node (node (lf 7046832167) (lf 1130514567077117972) (lf 7046832167) (lf 7046832167)) (node (lf 14027432077) (lf 828759097855049740) (lf 14027432077) (lf 14027432077)) (lf 140203773452463) (lf 123158724870216))) (node (node (node (lf 112711552868493) (lf 119858310889516) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 1130512369530224682) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867454554312) (lf 7674593214670058078230) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 141304358887615)) (node (node (lf 10671546515) (lf 125358016593996) (lf 10671546515) (lf 10671546515)) (node (lf 141300197744825) (lf 1044916484389896200) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 7674611236765148987428) (lf 15504007363) (lf 15504007363)) (lf 3375413)) (node (node (lf 123705863938193) (lf 139654620758136) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852103) (lf 972886377069330440) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 8560181059691454447664) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3252619)) (node (node (lf 1053937981860438178) (lf 1130514567211335702) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1695947) (lf 6051225691885624573972) (lf 1695947) (lf 1695947)) (lf 2056439) (lf 128657491050586))) (node (node (node (lf 113261375897744) (lf 8412724209487914467392) (lf 113261375897744) (lf 113261375897744)) (node (lf 16577405079) (lf 1130531061630828592) (lf 16577405079) (lf 16577405079)) (node (lf 6241869909) (lf 7969714100451206758426) (lf 6241869909) (lf 6241869909)) (lf 3318163)) (node (node (lf 1286173) (lf 9150593983432754987092) (lf 1286173) (lf 1286173)) (node (lf 9445602263833815416992) (lf 909811792090447880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638241445) (lf 7674701308757696561188) (lf 15638241445) (lf 15638241445)) (lf 3440961)) (node (node (lf 15235063971) (lf 138001460477960) (lf 15235063971) (lf 15235063971)) (node (lf 15638143177) (lf 7010429357724455305228) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234498218) (lf 1071967774337515594) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359103)) (node (node (lf 130304007577771) (lf 1130494776672829472) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 7969714097152671875092) (lf 123709085524113) (lf 123709085524113)) (lf 991351) (lf 7527046286976412385308)))) (node (node (node (node (lf 1597573) (lf 8043735265026314502172) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1103490771363348516) (lf 4228259887) (lf 4228259887)) (node (lf 1531274456747122770) (lf 972878684514615316) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 141303956185273)) (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 1103509465343000646) (lf 12953559197) (lf 12953559197)) (node (lf 139653010800798) (lf 8560262112390119358490) (lf 139653010800798) (lf 139653010800798)) (lf 3227925)) (node (node (lf 846764701413179532) (lf 8634112174264247173210) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15369609417) (lf 792724797103849480) (lf 15369609417) (lf 15369609417)) (node (lf 131407143526599) (lf 909828290939273254) (lf 131407143526599) (lf 131407143526599)) (lf 3490133)) (node (node (lf 1026915284114751620) (lf 138001058463756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173263995074) (lf 7969714092754625363980) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 61030076833871) (lf 1409068))) (node (node (node (lf 1220741) (lf 105564659515436) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 1103490771497566246) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 828747003898052630) (lf 6510288969) (lf 6510288969)) (lf 2105589)) (node (node (lf 5704491029) (lf 8265096220299510841420) (lf 5704491029) (lf 5704491029)) (node (lf 17114325151) (lf 891789696731021320) (lf 17114325151) (lf 17114325151)) (node (lf 123709622460577) (lf 8560262115688654241824) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)) (node (node (lf 1302679) (lf 9372063005305799114848) (lf 1302679) (lf 1302679)) (node (lf 5302198343) (lf 1071953475719790600) (lf 5302198343) (lf 5302198343)) (node (lf 7047274597) (lf 8560081977201117233194) (lf 7047274597) (lf 7047274597)) (lf 3424613)) (node (node (lf 7046733833) (lf 1130531059751780372) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 8560081960708442816524) (lf 1695823) (lf 1695823)) (lf 1144045712696787118) (lf 128656551526476))) (node (node (node (lf 774704907479523460) (lf 9150611975841031946284) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466515) (lf 1130534359763107882) (lf 1466515) (lf 1466515)) (node (lf 136354476007624) (lf 1044936278686892054) (lf 136354476007624) (lf 136354476007624)) (lf 9445881521099734106302)) (node (node (lf 50029725442067) (lf 128656551526476) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557171377) (lf 792716001010696200) (lf 106115557171377) (lf 106115557171377)) (node (lf 8634112179769926238370) (lf 7010555471708161441828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506485)) (node (node (lf 1008894837821505680) (lf 137999044263944) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964745) (lf 972891874627551240) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093896) (lf 8560262124484747264048) (lf 136355080093896) (lf 136355080093896)) (lf 3449251)) (node (node (lf 1417261) (lf 1130493676758532122) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 7010456383720266088468) (lf 1958095) (lf 1958095)) (lf 2056419) (lf 128657893703776))) (node (node (node (lf 3288473613) (lf 125357211287616) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 138001998348358) (lf 12819161239) (lf 12819161239)) (node (lf 6510321741) (lf 8560027925209495666714) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 18143888187405) (lf 125358553464916) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 747685501624123400) (lf 1630403) (lf 1630403)) (node (lf 61029942616103) (lf 8560181053094384680996) (lf 61029942616103) (lf 61029942616103)) (lf 3162439)) (node (node (lf 12013887651) (lf 138002668584968) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 7969660049559096819724) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 1071975470918910040) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 103915728511141) (lf 1130507970812559392) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 828752501322055700) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114800375) (lf 8486276978811053899804)))) (node (node (node (node (lf 106663500726404) (lf 8265123215508996046876) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468971) (lf 1103496268921569316) (lf 7449468971) (lf 7449468971)) (node (lf 1531274456747122708) (lf 7453376399873705295892) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 9445854497302812360888)) (node (node (lf 10134659219) (lf 9150593976835685220424) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 1130534361910591562) (lf 4362592303) (lf 4362592303)) (node (lf 53332555735073) (lf 8560036935707285307424) (lf 53332555735073) (lf 53332555735073)) (lf 3293463)) (node (node (lf 4228128799) (lf 8486529217773582450784) (lf 4228128799) (lf 4228128799)) (node (lf 15369576581) (lf 972868784883023880) (lf 15369576581) (lf 15369576581)) (node (lf 135805726941351) (lf 1071957877524906022) (lf 135805726941351) (lf 135805726941351)) (lf 3277145)) (node (node (lf 11745419427) (lf 1130534357749841932) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921869) (lf 8560027917512914272268) (lf 44535388921869) (lf 44535388921869)) (lf 13503516619794991923246) (lf 116561118134336))) (node (node (node (lf 1155085) (lf 8043699245025388494892) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 1103496269055787046) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769429) (lf 8559982887014198624278) (lf 66526963769429) (lf 66526963769429)) (lf 2007229)) (node (node (lf 85771907383428) (lf 8265123241897275113548) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028272) (lf 738671705165299720) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 7674593222366639472676) (lf 6913040483) (lf 6913040483)) (lf 3457321)) (node (node (lf 10625612834976808796176) (lf 136354743648356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007083520195) (lf 118759604551688) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 8560262121186212380714) (lf 66527500738633) (lf 66527500738633)) (lf 3457383)) (node (node (lf 1333122667527831560) (lf 1103472078725873686) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5302214727) (lf 1044936278015803404) (lf 5302214727) (lf 5302214727)) (lf 974931) (lf 123159530176596))) (node (node (node (lf 918828892453707908) (lf 136350985551916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819308723) (lf 1130507971886301232) (lf 12819308723) (lf 12819308723)) (node (lf 1558296054712647706) (lf 7969930271034297679894) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 17249018081)) (node (node (lf 10404368998033204142098) (lf 8412697198885266473044) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 141300197695665) (lf 1044917583901540360) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603338648727339044) (lf 7969786163542802956324) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440955)) (node (node (lf 1008911880453062800) (lf 134701314785288) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729796874249) (lf 5534689831825006821388) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801067) (lf 972881985465417790) (lf 61030076801067) (lf 61030076801067)) (lf 3187075)) (node (node (lf 24741897609229) (lf 138001058578458) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 6051252713483388846100) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1859763) (lf 1867876))) (node (node (node (lf 5435957257) (lf 139650862661696) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287270054) (lf 134705745166440) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6241755165) (lf 7674638252865355120666) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 103914654638235) (lf 126458065109076) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 972865486348091400) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 8560226089090658467876) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663)) (node (node (lf 303139) (lf 138004279394312) (lf 303139) (lf 303139)) (node (lf 12175328519692063703115) (lf 6125012663782550487052) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7315693645) (lf 8560262132181328658494) (lf 7315693645) (lf 7315693645)) (lf 116558702215196)) (node (node (lf 130304007577741) (lf 1103509462792863776) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 6494001592850987663380) (lf 696403) (lf 696403)) (lf 2089207) (lf 8412580074508629049372))))) (node (node (node (node (node (lf 548869) (lf 109961632350236) (lf 548869) (lf 548869)) (node (lf 8707655931444491223180) (lf 1130496975964553252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 7674611227969055965204) (lf 14295916739) (lf 14295916739)) (lf 206716307161176)) (node (node (lf 11879456909) (lf 9150503904843137646664) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 1130517868430622782) (lf 16711688377) (lf 16711688377)) (node (lf 17114603679) (lf 936849887898239002) (lf 17114603679) (lf 17114603679)) (lf 3211535)) (node (node (lf 103914654638229) (lf 139652204838996) (lf 103914654638229) (lf 103914654638229)) (node (lf 13758963907) (lf 101166075904008) (lf 13758963907) (lf 13758963907)) (node (lf 128108608643239) (lf 828759099599880230) (lf 128108608643239) (lf 128108608643239)) (lf 3178833)) (node (node (lf 6778363941) (lf 1130491476795719692) (lf 6778363941) (lf 6778363941)) (node (lf 129206375243971) (lf 7969687071156861091852) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 8781623065464292442182) (lf 15906726061) (lf 15906726061)) (lf 1277980))) (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1130534359360454692) (lf 11879702695) (lf 11879702695)) (node (lf 5973368903) (lf 7969930269934786052116) (lf 5973368903) (lf 5973368903)) (lf 2056427)) (node (node (lf 12013723795) (lf 126457259802696) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719620923834398) (lf 666609712007053320) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101272273) (lf 972878685319921696) (lf 15101272273) (lf 15101272273)) (lf 3178785)) (node (node (lf 10805829783) (lf 8634112177562782056544) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964864194) (lf 972870983906312200) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 8781695141208057757862) (lf 7969930279830390702118) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490139)) (node (node (lf 2617548809) (lf 134702523645972) (lf 2617548809) (lf 2617548809)) (node (lf 15906480331) (lf 7305676342096147333132) (lf 15906480331) (lf 15906480331)) (lf 140203773485263) (lf 136352327729216))) (node (node (node (lf 86321394720901) (lf 116559775957036) (lf 86321394720901) (lf 86321394720901)) (node (lf 864788446912544912) (lf 1130500274902138922) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930389) (lf 8560027923010472411158) (lf 136904298930389) (lf 136904298930389)) (lf 1720444884563640382)) (node (node (lf 116558702747780) (lf 123158993305676) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691421857) (lf 909808493555515400) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 828755800930730020) (lf 15369789635) (lf 15369789635)) (lf 3522861)) (node (node (lf 123705863954589) (lf 9372063008604333998182) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457663258823) (lf 972881979022753800) (lf 126457663258823) (lf 126457663258823)) (node (lf 128108608659657) (lf 1044936280431722544) (lf 128108608659657) (lf 128108608659657)) (lf 3391859)) (node (node (lf 129204361732267) (lf 138001058545686) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712335) (lf 5903633724897170210836) (lf 1712335) (lf 1712335)) (lf 2007267) (lf 136353669906516))) (node (node (node (lf 1433759) (lf 8634031095177303195712) (lf 1433759) (lf 1433759)) (node (lf 16577454265) (lf 1103496269726875696) (lf 16577454265) (lf 16577454265)) (node (lf 120410684874907) (lf 7010483408616565243930) (lf 120410684874907) (lf 120410684874907)) (lf 3195139)) (node (node (lf 119857371906203) (lf 8412724220483030745172) (lf 119857371906203) (lf 119857371906203)) (node (lf 9445602264933595545760) (lf 101165404733448) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676963) (lf 972878685588357156) (lf 15906676963) (lf 15906676963)) (lf 3350935)) (node (node (lf 11208532131) (lf 138000520839176) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 6272559594774731063308) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411765419) (lf 936859785516154954) (lf 131407411765419) (lf 131407411765419)) (lf 3441021)) (node (node (lf 97318390292645) (lf 1130534358689366042) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 7010483405318030360596) (lf 123709085556937) (lf 123709085556937)) (lf 2007253) (lf 139653681234026)))) (node (node (node (node (lf 1161964990027153412) (lf 8412634117704157593628) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1433647) (lf 138001058660388) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 8560081965106489327636) (lf 981901281160872082) (lf 981901281160872082)) (lf 136905775456473)) (node (node (lf 14027202705) (lf 116561655005256) (lf 14027202705) (lf 14027202705)) (node (lf 21072691226) (lf 1130514570432561222) (lf 21072691226) (lf 21072691226)) (node (lf 123159933730974) (lf 7674737332057157451802) (lf 123159933730974) (lf 123159933730974)) (lf 3326223)) (node (node (lf 846764701413228692) (lf 123159932829786) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369609411) (lf 972867685371379720) (lf 15369609411) (lf 15369609411)) (node (lf 135805324288199) (lf 8560081975002093977638) (lf 135805324288199) (lf 135805324288199)) (lf 3375445)) (node (node (lf 125355869642914) (lf 1103478675124649996) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300482) (lf 7010483400919983849484) (lf 981897982156300482) (lf 981897982156300482)) (lf 1067481769849749676) (lf 116559775957036))) (node (node (node (lf 11074117765) (lf 9150638988642703196188) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 134702523793446) (lf 12819226795) (lf 12819226795)) (node (lf 6510288981) (lf 8781623037976501747732) (lf 6510288981) (lf 6510288981)) (lf 2105595)) (node (node (lf 7748434236364146507923) (lf 139651399532616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 765688905285599240) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101206689) (lf 8560181050895361425440) (lf 15101206689) (lf 15101206689)) (lf 3293473)) (node (node (lf 12819095707) (lf 9371999954911015813216) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964814980) (lf 936845484885409800) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1908841) (lf 828759099868315690) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 7046750217) (lf 1130517865612050452) (lf 7046750217) (lf 7046750217)) (node (lf 130306155323533) (lf 7305703363693911605260) (lf 130306155323533) (lf 130306155323533)) (lf 1144045712696983758) (lf 125357748158536))) (node (node (node (lf 95118293049477) (lf 8412724198492798189612) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 1130514568553513002) (lf 105564995960976) (lf 105564995960976)) (node (lf 123159866671304) (lf 828759098526138390) (lf 123159866671304) (lf 123159866671304)) (lf 17249067199)) (node (node (lf 10604437650) (lf 9371972922318135263308) (lf 10604437650) (lf 10604437650)) (node (lf 106115691323553) (lf 693636807732150280) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7969759141945038684196) (lf 15504007331) (lf 15504007331)) (lf 3391797)) (node (node (lf 123708011454621) (lf 137998104625160) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874311) (lf 1044943972181000200) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093924) (lf 7969903263730184568880) (lf 136355080093924) (lf 136355080093924)) (lf 3375481)) (node (node (lf 128654538801323) (lf 1103509462121775126) (lf 128654538801323) (lf 128654538801323)) (node (lf 16040714443) (lf 6125012668180596998164) (lf 16040714443) (lf 16040714443)) (lf 2023651) (lf 1785946))) (node (node (node (lf 1187857) (lf 8634085138372831739968) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 1103512762401538096) (lf 12819259559) (lf 12819259559)) (node (lf 6241869901) (lf 7305649328194964455450) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 18143888236565) (lf 9371954912317672259668) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 972862187813158920) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 8560145024297365651492) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506497)) (node (node (lf 11476983971) (lf 138001997414408) (lf 11476983971) (lf 11476983971)) (node (lf 128107668971721) (lf 7305577262904345001996) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 972891881070067792) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707)) (node (node (lf 103915460059301) (lf 1130496975696117792) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 8560009907512451268628) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523800679) (lf 7822194192156302082076)))) (node (node (node (node (lf 1335443) (lf 8265096193911231774748) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 1130512369127571492) (lf 7449485359) (lf 7449485359)) (node (lf 12544200349672429731860) (lf 1044936278552674324) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 141303956054201)) (node (node (lf 1812111379) (lf 9150566955237920948296) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 1130534361642156102) (lf 12684992669) (lf 12684992669)) (node (lf 139652608147614) (lf 6125057710773940551712) (lf 139652608147614) (lf 139652608147614)) (lf 3162391)) (node (node (lf 1302559) (lf 126458467762266) (lf 1302559) (lf 1302559)) (node (lf 13758963845) (lf 101166210138120) (lf 13758963845) (lf 13758963845)) (node (lf 131407143526567) (lf 936849888703545382) (lf 131407143526567) (lf 131407143526567)) (lf 3539285)) (node (node (lf 125355869642884) (lf 1130507969470382092) (lf 125355869642884) (lf 125355869642884)) (node (lf 1053962173398212802) (lf 828752500785184780) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 69826438324303) (lf 136350985551916))) (node (node (node (lf 1351813) (lf 7822320301741961707564) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 1130512369261789222) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 7010456384819777716246) (lf 8120967257) (lf 8120967257)) (lf 2105581)) (node (node (lf 10182981046450943836164) (lf 8412670172889455689804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1144019871287591070) (lf 972854491231649800) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345375905) (lf 6494001601647080685604) (lf 141302345375905) (lf 141302345375905)) (lf 3260711)) (node (node (lf 1564831) (lf 126459138850916) (lf 1564831) (lf 1564831)) (node (lf 6912811079) (lf 108863999754248) (lf 6912811079) (lf 6912811079)) (node (lf 66527500755017) (lf 936849888971980842) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 7046832137) (lf 1130534358286712852) (lf 7046832137) (lf 7046832137)) (node (lf 5436465227) (lf 891813890684928012) (lf 5436465227) (lf 5436465227)) (lf 1144045712428351662) (lf 1671244))) (node (node (node (lf 918820095555379332) (lf 9371972904725949218860) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 2523172) (lf 134702523875376) (lf 2523172) (lf 2523172)) (node (lf 1117015867454554312) (lf 1071957876451164182) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 17249067257)) (node (node (lf 6107144219) (lf 136353133035596) (lf 6107144219) (lf 6107144219)) (node (lf 106115557171361) (lf 891795194289242120) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 7305703376888051138596) (lf 1876069) (lf 1876069)) (lf 3522869)) (node (node (lf 1008911880453079196) (lf 137999446966280) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259986953) (lf 1044949469739221000) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080077512) (lf 8781695110963702595632) (lf 136355080077512) (lf 136355080077512)) (lf 3473785)) (node (node (lf 26941055131685) (lf 1130494776270176282) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7305604288900155785236) (lf 1712209) (lf 1712209)) (lf 2056403) (lf 1835104))) (node (node (node (lf 5435957261) (lf 126456722931776) (lf 5435957261) (lf 5435957261)) (node (lf 16577454247) (lf 138002669437008) (lf 16577454247) (lf 16577454247)) (node (lf 6510321693) (lf 828753601236353050) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 51129505521677) (lf 9150611997831264501844) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663171) (lf 101165807435784) (lf 1663171) (lf 1663171)) (node (lf 57731273252903) (lf 8781541981979301953572) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)) (node (node (lf 15235113123) (lf 134704670638088) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 8559955859918876213260) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 7674737351848366751806) (lf 7315742821) (lf 7315742821)) (lf 3539327)) (node (node (lf 97318390243469) (lf 1130512368859136032) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 7674584206371291693076) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712130791) (lf 8633850931400998748188)))) (node (node (node (node (lf 1089541) (lf 8412697168098940895260) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 1130517866685792292) (lf 4228243495) (lf 4228243495)) (node (lf 14564368595) (lf 7674737328758622568468) (lf 14564368595) (lf 14564368595)) (lf 9445854497302812229816)) (node (node (lf 10403094675) (lf 9371954905720602493000) (lf 10403094675) (lf 10403094675)) (node (lf 4362592287) (lf 1103509466014089296) (lf 4362592287) (lf 4362592287)) (node (lf 53332287299617) (lf 7969786161343779700768) (lf 53332287299617) (lf 53332287299617)) (lf 3326231)) (node (node (lf 2080595991) (lf 8634103170363527299168) (lf 2080595991) (lf 2080595991)) (node (lf 15369674957) (lf 1044926379994693640) (lf 15369674957) (lf 15369674957)) (node (lf 131407143297191) (lf 7674737338654227218470) (lf 131407143297191) (lf 131407143297191)) (lf 3342681)) (node (node (lf 15503515811) (lf 1103472078591655956) (lf 15503515811) (lf 15503515811)) (node (lf 51132727140365) (lf 828753600296828940) (lf 51132727140365) (lf 51132727140365)) (lf 13503584176538449985582) (lf 125357211287616))) (node (node (node (lf 42334217805837) (lf 112161729380396) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477585) (lf 1130517866820010022) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 6125039690877872898070) (lf 66526426865737) (lf 66526426865737)) (lf 1941693)) (node (node (lf 954848892909928580) (lf 8412697194487219961932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028256) (lf 747678904554258440) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 7969741127546529169444) (lf 7181475939) (lf 7181475939)) (lf 3162411)) (node (node (lf 10625756950164884652048) (lf 139653278580836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007486189767) (lf 127555697704968) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 891813893100847152) (lf 8121032805) (lf 8121032805)) (lf 3162479)) (node (node (lf 1400875) (lf 1130494776001740822) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7674737324360576057356) (lf 7449731147) (lf 7449731147)) (lf 811091) (lf 125358553464916))) (node (node (node (lf 1216014783430770704) (lf 139649520484396) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12416606375) (lf 1103490772168654896) (lf 12416606375) (lf 12416606375)) (node (lf 12765561280206010400794) (lf 8560262110191096102934) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 17249018049)) (node (node (lf 120407194837147) (lf 8634058127770183745620) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695649) (lf 720660604922314760) (lf 141300197695649) (lf 141300197695649)) (node (lf 1603340847750594596) (lf 8560081973902582349860) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3506491)) (node (node (lf 1335331) (lf 137999849668616) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 5682263784414951669772) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 936857586492899398) (lf 61030076604459) (lf 61030076604459)) (lf 3219847)) (node (node (lf 26941055082509) (lf 1130507970409906202) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 6125039689778361270292) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1728691) (lf 139653278580836))) (node (node (node (lf 3288604689) (lf 7822338331533634011208) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270038) (lf 138004280049768) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101288655) (lf 7969786158045244817434) (lf 15101288655) (lf 15101288655)) (lf 3195149)) (node (node (lf 86322065875085) (lf 128657088397396) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1044923081459761160) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 8781587017975575740452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162443)) (node (node (lf 368677) (lf 138004682096648) (lf 368677) (lf 368677)) (node (lf 12175328519692063694914) (lf 828747003226963980) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315693613) (lf 7969930297422576746566) (lf 7315693613) (lf 7315693613)) (lf 123155772080156)) (node (node (lf 103915460010125) (lf 1130534359092019232) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 828753600833699860) (lf 6107603027) (lf 6107603027)) (lf 2023655) (lf 105563585773596))))) (node (node (node (node (node (lf 286739) (lf 7822338307344378200092) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 1103478676735262756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 828759098391920660) (lf 14295916691) (lf 14295916691)) (lf 206716307046488)) (node (node (lf 14026940557) (lf 9371864833728054919240) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 1130522266477199422) (lf 16644571321) (lf 16644571321)) (node (lf 17114554575) (lf 972878684917268506) (lf 17114554575) (lf 17114554575)) (lf 3244303)) (node (node (lf 103914654638221) (lf 9372062998708729348180) (lf 103914654638221) (lf 103914654638221)) (node (lf 14295834819) (lf 855774093314916360) (lf 14295834819) (lf 14295834819)) (node (lf 135805726957799) (lf 7305703377987562766374) (lf 135805726957799) (lf 135805726957799)) (lf 3211601)) (node (node (lf 125905692565667) (lf 1130493675819008012) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 6051252709085342334988) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 8781695123058330501190) (lf 15906676941) (lf 15906676941)) (lf 139648446742556))) (node (node (node (lf 2483134469) (lf 9371972895929856196636) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 1130496976098770982) (lf 12819243183) (lf 12819243183)) (node (lf 5973270551) (lf 8560226080294565445652) (lf 5973270551) (lf 5973270551)) (lf 2056411)) (node (node (lf 14161207443) (lf 128656283091016) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 693631310173929480) (lf 12953575599) (lf 12953575599)) (node (lf 17248821465) (lf 1044936279357980704) (lf 17248821465) (lf 17248821465)) (lf 3211553)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (node (lf 954875284611940484) (lf 101166881308680) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 9076843046387410583718) (lf 8560226090190170095654) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539291)) (node (node (lf 7046750245) (lf 138001058529300) (lf 7046750245) (lf 7046750245)) (node (lf 13758980237) (lf 7969759128750899150860) (lf 13758980237) (lf 13758980237)) (lf 140203773485231) (lf 112163608428616))) (node (node (node (lf 95118293082253) (lf 8486484153190006341676) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995961004) (lf 138001058709546) (lf 105564995961004) (lf 105564995961004)) (node (lf 136903762026697) (lf 6494001593950499291158) (lf 136903762026697) (lf 136903762026697)) (lf 210015244697662)) (node (node (lf 1237015) (lf 8486529206778466173004) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 936830091722391560) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 7010528450110397169700) (lf 15369789603) (lf 15369789603)) (lf 3244337)) (node (node (lf 123708011454623) (lf 136355146301546) (lf 123708011454623) (lf 123708011454623)) (node (lf 126457663250626) (lf 1044939574134423560) (lf 126457663250626) (lf 126457663250626)) (node (lf 136904835915977) (lf 1071957878195994672) (lf 136904835915977) (lf 136904835915977)) (lf 3424627)) (node (node (lf 129204227498147) (lf 1130507970141470742) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 7674521155976508391444) (lf 16040730831) (lf 16040730831)) (lf 2007251) (lf 139652204838996))) (node (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (node (lf 12416508055) (lf 1130517867491098672) (lf 12416508055) (lf 12416508055)) (node (lf 1126020317460381850) (lf 7305631313796454940698) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3219847)) (node (node (lf 119857237680274) (lf 8634085149367948017748) (lf 119857237680274) (lf 119857237680274)) (node (lf 9445602264933595480224) (lf 855768595756695560) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789605) (lf 1044936279626416164) (lf 15369789605) (lf 15369789605)) (lf 3375425)) (node (node (lf 11476967587) (lf 16443179016) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 6493920523659648335884) (lf 14564335817) (lf 14564335817)) (node (lf 129207851638955) (lf 972888582535184458) (lf 129207851638955) (lf 129207851638955)) (lf 3506557)) (node (node (lf 103915728511147) (lf 1103472079396962336) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724066449) (lf 7305631310497920057364) (lf 114912724066449) (lf 114912724066449)) (lf 8523817079) (lf 2031736)))) (node (node (node (node (lf 1204357) (lf 112160655638556) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 1103486373316771876) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 891813891221798932) (lf 1744981) (lf 1744981)) (lf 136905775456441)) (node (node (lf 936845490254913676) (lf 9371900862525073948744) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 21072527386) (lf 1130517868967493702) (lf 21072527386) (lf 21072527386)) (node (lf 139653010899102) (lf 7969885237237047148570) (lf 139653010899102) (lf 139653010899102)) (lf 3178773)) (node (node (lf 846764701413228684) (lf 9150593986731289870426) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369674947) (lf 1044925280483049480) (lf 15369674947) (lf 15369674947)) (node (lf 135805324288167) (lf 855785095410728998) (lf 135805324288167) (lf 135805324288167)) (lf 3391829)) (node (node (lf 1026915284114751620) (lf 1130500272888872972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576194228418) (lf 7305631306099873546252) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1957999) (lf 123156845821996))) (node (node (node (lf 1155205) (lf 136349911810076) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 138001058676774) (lf 16040452267) (lf 16040452267)) (node (lf 5973385289) (lf 6125012669280108625942) (lf 5973385289) (lf 5973385289)) (lf 2056429)) (node (node (lf 1220629) (lf 9372062992111659581512) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 792710503452475400) (lf 140200686117023) (lf 140200686117023)) (node (lf 17248821409) (lf 7969930276531855818784) (lf 17248821409) (lf 17248821409)) (lf 3326241)) (node (node (lf 1302683) (lf 136354475212896) (lf 1302683) (lf 1302683)) (node (lf 1026937276964864132) (lf 972874282441244680) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 66527500755045) (lf 7305703380186586021930) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 3288637449) (lf 1103500665894404116) (lf 3288637449) (lf 3288637449)) (node (lf 15906480269) (lf 7674638245168773726220) (lf 15906480269) (lf 15906480269)) (lf 1144045712696983726) (lf 1638472))) (node (node (node (lf 112711552835717) (lf 123156845821996) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 1130517867088445482) (lf 105564995944592) (lf 105564995944592)) (node (lf 136354476007636) (lf 7969786155846221561878) (lf 136354476007636) (lf 136354476007636)) (lf 17114783983)) (node (node (lf 1269787) (lf 126457528238156) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 738672804676943880) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442819) (lf 8560054952304818077732) (lf 15772442819) (lf 15772442819)) (lf 3424565)) (node (node (lf 123708011454609) (lf 137998641561608) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453641) (lf 1071965570347876360) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 7969930285327948841008) (lf 128108541542600) (lf 128108541542600)) (lf 3408249)) (node (node (lf 128654404575394) (lf 1130534358420930582) (lf 128654404575394) (lf 128654404575394)) (node (lf 1695943) (lf 6493947549655459119124) (lf 1695943) (lf 1695943)) (lf 2023635) (lf 125359358771296))) (node (node (node (lf 1140957193) (lf 123158187999296) (lf 1140957193) (lf 1140957193)) (node (lf 12819259543) (lf 1130534360165761072) (lf 12819259543) (lf 12819259543)) (node (lf 6241869853) (lf 7674584209669826576410) (lf 6241869853) (lf 6241869853)) (lf 3383707)) (node (node (lf 18143888236557) (lf 8486529211176512684116) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1044919782924828680) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7674737337554715590692) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 12013854883) (lf 138002265882632) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766045382) (lf 7453151215494289850380) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9224435015574619766954) (lf 1044949475108126800) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408255)) (node (node (lf 95119232770189) (lf 1130500274231050272) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 6125057704176870785044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1040503) (lf 8043555121041219354652)))) (node (node (node (node (lf 1597587) (lf 8412670146501176623132) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 1103492970386636836) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 7674701299961603538964) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 136904835801273)) (node (node (lf 5570207763) (lf 8412724213885960978504) (lf 5570207763) (lf 5570207763)) (node (lf 105565801250972) (lf 1130517869235929162) (lf 105565801250972) (lf 105565801250972)) (node (lf 1843297) (lf 8560027928508030550048) (lf 1843297) (lf 1843297)) (lf 3227927)) (node (node (lf 2214846491) (lf 128657491050586) (lf 2214846491) (lf 2214846491)) (node (lf 15369674953) (lf 891803990382395400) (lf 15369674953) (lf 15369674953)) (node (lf 127008828350631) (lf 972878685722574886) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)) (node (node (lf 1368103) (lf 1130512367516958732) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7305649320498383061004) (lf 1679437) (lf 1679437)) (lf 69826438291535) (lf 139649520484396))) (node (node (node (lf 4899086345) (lf 109962706092076) (lf 4899086345) (lf 4899086345)) (node (lf 1450033) (lf 1103492970520854566) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 7305604289999667413014) (lf 8120901705) (lf 8120901705)) (lf 2105533)) (node (node (lf 117108525670547) (lf 116561923440716) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 693635708220506120) (lf 1581121) (lf 1581121)) (node (lf 1153045214162190496) (lf 828753601907441700) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3309863)) (node (node (lf 1318945) (lf 128658162139236) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347394) (lf 111063023042568) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 8121032807) (lf 972878685991010346) (lf 8121032807) (lf 8121032807)) (lf 3539301)) (node (node (lf 1333122667527847972) (lf 1130488178931875862) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5436465223) (lf 936849886958714892) (lf 5436465223) (lf 5436465223)) (lf 9372022478413690945710) (lf 139651667968076))) (node (node (node (lf 918828891648401540) (lf 126455380754476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2523156) (lf 138001058758704) (lf 2523156) (lf 2523156)) (node (lf 1794139) (lf 7674737329858134196246) (lf 1794139) (lf 1794139)) (lf 17249067233)) (node (node (lf 6107160603) (lf 139651667968076) (lf 6107160603) (lf 6107160603)) (node (lf 106115557105825) (lf 936831191234035720) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603340847951945826) (lf 7453277329477995986980) (lf 1603340847951945826) (lf 1603340847951945826)) (lf 3359035)) (node (node (lf 8265006124671624773776) (lf 134701180551176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333810761) (lf 1044953867785797640) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 891817192172601406) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 26941055131661) (lf 1130496975293464602) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 7674539170375017906196) (lf 53331750395977) (lf 53331750395977)) (lf 2056371) (lf 136354475212896))) (node (node (node (lf 2214731785) (lf 128655746220096) (lf 2214731785) (lf 2214731785)) (node (lf 16577454231) (lf 134704671424600) (lf 16577454231) (lf 16577454231)) (node (lf 6241820749) (lf 7305658335394219212826) (lf 6241820749) (lf 6241820749)) (lf 3260681)) (node (node (lf 88521223397525) (lf 9371972926716181774420) (lf 88521223397525) (lf 88521223397525)) (node (lf 1728707) (lf 891800691847462920) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 8560199067492894195748) (lf 61029808365639) (lf 61029808365639)) (lf 3227975)) (node (node (lf 8338730055520019054755) (lf 138003205521416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500821782594) (lf 8781316788803793485836) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7315742797) (lf 7969885257028256448574) (lf 7315742797) (lf 7315742797)) (lf 94568469331996)) (node (node (lf 130304007577765) (lf 1130514567882424352) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229187940496) (lf 7969732111551181389844) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2040055) (lf 94568469331996)))) (node (node (node (node (lf 872488965) (lf 119857237147676) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1103500666968145956) (lf 7449468967) (lf 7449468967)) (node (lf 14295916693) (lf 7969885233938512265236) (lf 14295916693) (lf 14295916693)) (lf 9187586568371679461560)) (node (node (lf 12013707411) (lf 8486529204579442917448) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 1130534362313244752) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 891813892027105312) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162395)) (node (node (lf 4228112411) (lf 125359358771296) (lf 4228112411) (lf 4228112411)) (node (lf 14295867525) (lf 1071947978161569800) (lf 14295867525) (lf 14295867525)) (node (lf 135805189808295) (lf 7969885243834116915238) (lf 135805189808295) (lf 135805189808295)) (lf 3359067)) (node (node (lf 15503581351) (lf 1103473178103300116) (lf 15503581351) (lf 15503581351)) (node (lf 59928820162573) (lf 7674593209172499939340) (lf 59928820162573) (lf 59928820162573)) (lf 140203773485287) (lf 126456722931776))) (node (node (node (lf 9887652997286160605188) (lf 9371864818334892130348) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11215908654132681342992) (lf 1103509463195516966) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 6125057705276382412822) (lf 66526963769417) (lf 66526963769417)) (lf 1153058959936815292)) (node (node (lf 116558702747794) (lf 119860458373196) (lf 116558702747794) (lf 116558702747794)) (node (lf 175926222913568) (lf 792714901499052040) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 8560036937906308562980) (lf 7181492323) (lf 7181492323)) (lf 3195179)) (node (node (lf 10625756967207516225552) (lf 128658296356966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113263121064130) (lf 130854232637448) (lf 113263121064130) (lf 113263121064130)) (node (lf 7047258185) (lf 909828291610361904) (lf 7047258185) (lf 7047258185)) (lf 3285391)) (node (node (lf 7181017131) (lf 1130496975025029142) (lf 7181017131) (lf 7181017131)) (node (lf 7449731143) (lf 7969885229540465754124) (lf 7449731143) (lf 7449731143)) (lf 203417570787410) (lf 126458065109076))) (node (node (node (lf 1302673) (lf 109964048269376) (lf 1302673) (lf 1302673)) (node (lf 12416606359) (lf 1130512369932877872) (lf 12416606359) (lf 12416606359)) (node (lf 14698569931) (lf 6051252716781923729434) (lf 14698569931) (lf 14698569931)) (lf 17248821441)) (node (node (lf 120407060603027) (lf 119860995244116) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197630113) (lf 738675003700232200) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603340847951945764) (lf 8781442902787499622436) (lf 1603340847951945764) (lf 1603340847951945764)) (lf 3522875)) (node (node (lf 2617548835) (lf 134701583253512) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 5903624713299868942348) (lf 14027399367) (lf 14027399367)) (node (lf 131407546245323) (lf 972886383511928902) (lf 131407546245323) (lf 131407546245323)) (lf 3375485)) (node (node (lf 59926403915789) (lf 1130512368456482842) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858317001) (lf 6272613642368306118676) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056518695862450) (lf 1884262))) (node (node (node (lf 5436088337) (lf 8043699260418551283784) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675349635222) (lf 138004682702958) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 17114603739) (lf 855785094605422618) (lf 17114603739) (lf 17114603739)) (lf 3244301)) (node (node (lf 103914386186389) (lf 9150639019429028773972) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 747687700647411720) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 8560262117887677497380) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195211)) (node (node (lf 6778363941) (lf 1103463281961631756) (lf 6778363941) (lf 6778363941)) (node (lf 113813212455107) (lf 7010456379322219577356) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315497005) (lf 8560226107782356140102) (lf 7315497005) (lf 7315497005)) (lf 125354795368476)) (node (node (lf 130303739076749) (lf 1103473179177041956) (lf 130303739076749) (lf 130303739076749)) (node (lf 745555) (lf 7674593213570546450452) (lf 745555) (lf 745555)) (lf 2039929) (lf 7527172387765978988572))))) (node (node (node (node (node (lf 548883) (lf 8043699236229295472668) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 1130500274499485732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 7674638249566820237332) (lf 14698569923) (lf 14698569923)) (lf 141303956300009)) (node (node (lf 11879587985) (lf 8265096218100487585864) (lf 11879587985) (lf 11879587985)) (node (lf 4228210715) (lf 1130531062570352702) (lf 4228210715) (lf 4228210715)) (node (lf 17114554527) (lf 1044936278955327514) (lf 17114554527) (lf 17114554527)) (lf 3260687)) (node (node (lf 103914386137229) (lf 8412724223781565628506) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369576643) (lf 891802890870751240) (lf 15369576643) (lf 15369576643)) (node (lf 131407277777095) (lf 7674638259462424887334) (lf 131407277777095) (lf 131407277777095)) (lf 3244369)) (node (node (lf 125905692565637) (lf 1130494775330652172) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314800843) (lf 6125039685380314759180) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 8560262142076933308496) (lf 15906676909) (lf 15906676909)) (lf 105564659515436))) (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 1103478676869480486) (lf 16040468655) (lf 16040468655)) (node (lf 1540295949653000214) (lf 8781587009179482718228) (lf 1540295949653000214) (lf 1540295949653000214)) (lf 893021)) (node (node (lf 12013756563) (lf 9150639012831959007304) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 720652908340805640) (lf 12953575583) (lf 12953575583)) (node (lf 15101272225) (lf 7674737335355692335136) (lf 15101272225) (lf 15101272225)) (lf 3244321)) (node (node (lf 1319071) (lf 128657893703776) (lf 1319071) (lf 1319071)) (node (lf 1026932878649868420) (lf 855780690384781320) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 9076870068535266164902) (lf 8560262118987189125158) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 3288653833) (lf 1130507970007253012) (lf 3288653833) (lf 3288653833)) (node (lf 15906513101) (lf 8560054939110678544396) (lf 15906513101) (lf 15906513101)) (lf 140203773452495) (lf 116561655005256))) (node (node (node (lf 112710479126669) (lf 8634058105779951190060) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318457409680) (lf 1130507971483648042) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904298930377) (lf 828753600967917590) (lf 136904298930377) (lf 136904298930377)) (lf 1720444884563640382)) (node (node (lf 152834129715218) (lf 8634103159368411021388) (lf 152834129715218) (lf 152834129715218)) (node (lf 106115691389089) (lf 972858889278226440) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 7305676355290286866468) (lf 15772475619) (lf 15772475619)) (lf 3309873)) (node (node (lf 106113677893777) (lf 139653681234026) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 936857579513495560) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 8560145030894435418160) (lf 136904835899593) (lf 136904835899593)) (lf 3506547)) (node (node (lf 95669055742114) (lf 1130512368188047382) (lf 95669055742114) (lf 95669055742114)) (node (lf 13893198023) (lf 5903651739295679725588) (lf 13893198023) (lf 13893198023)) (lf 2007219) (lf 125358956118106))) (node (node (node (lf 1695919) (lf 119859653066816) (lf 1695919) (lf 1695919)) (node (lf 16577405095) (lf 1103509463866605616) (lf 16577405095) (lf 16577405095)) (node (lf 6510321755) (lf 7674566195271317061658) (lf 6510321755) (lf 6510321755)) (lf 3252619)) (node (node (lf 119857371898002) (lf 123159530176596) (lf 119857371898002) (lf 119857371898002)) (node (lf 9445602264933327044768) (lf 891797393312530440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906709733) (lf 1071957877390688292) (lf 15906709733) (lf 15906709733)) (lf 3408193)) (node (node (lf 12013838499) (lf 16845832200) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 828743704692031500) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234498250) (lf 1044946176573243466) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3539325)) (node (node (lf 97318390292621) (lf 1130493677161185312) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 7674566191972782178324) (lf 123709085556881) (lf 123709085556881)) (lf 8121147495) (lf 2080894)))) (node (node (node (node (lf 1335429) (lf 9150503880653881835548) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 1130507971080994852) (lf 3288719399) (lf 3288719399)) (node (lf 51132995624981) (lf 936849887495585812) (lf 51132995624981) (lf 51132995624981)) (lf 141303956185305)) (node (node (lf 1204243) (lf 8634058121173113978952) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 1103500669249847366) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465285836958) (lf 7969930273233320935450) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3195157)) (node (node (lf 846763051944411276) (lf 125358956118106) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295867593) (lf 1071946878649925640) (lf 14295867593) (lf 14295867593)) (node (lf 128108608413863) (lf 891813892429758502) (lf 128108608413863) (lf 128108608413863)) (lf 3424597)) (node (node (lf 125355399856260) (lf 134702523580428) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398221003) (lf 7674566187574735667212) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 69826438324327) (lf 128654404042796))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 1130507971215212582) (lf 12819226791) (lf 12819226791)) (node (lf 8120901717) (lf 6493947550754970746902) (lf 8120901717) (lf 8120901717)) (lf 2056381)) (node (node (lf 1946329107) (lf 8043735291414593568844) (lf 1946329107) (lf 1946329107)) (node (lf 17114325167) (lf 101164465094664) (lf 17114325167) (lf 17114325167)) (node (lf 141302345441489) (lf 8560226086891635212320) (lf 141302345441489) (lf 141302345441489)) (lf 3211559)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1044931877552914440) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 7969786166841337839658) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)) (node (node (lf 7046832165) (lf 1103509461987557396) (lf 7046832165) (lf 7046832165)) (node (lf 1062963875027697804) (lf 7969786150348663422988) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1076488969238724782) (lf 136352864600136))) (node (node (node (lf 112711552966797) (lf 125355869110316) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 1130531061228175402) (lf 1466531) (lf 1466531)) (node (lf 136354006204616) (lf 936849887629803542) (lf 136354006204616) (lf 136354006204616)) (lf 17114718399)) (node (node (lf 1946378259) (lf 9371981929517390020684) (lf 1946378259) (lf 1946378259)) (node (lf 141300197744801) (lf 747680004065902600) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442787) (lf 828759099465662500) (lf 15772442787) (lf 15772442787)) (lf 3473717)) (node (node (lf 864779649745649808) (lf 137998775795720) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745223) (lf 972888576092618760) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 8560226095687728234544) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633)) (node (node (lf 128654538793122) (lf 1130491477735243802) (lf 128654538793122) (lf 128654538793122)) (node (lf 16040714439) (lf 828747003763834900) (lf 16040714439) (lf 16040714439)) (lf 2023603) (lf 126458870415456))) (node (node (node (lf 2214731789) (lf 8486529200181396406336) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 138001461477438) (lf 12013854871) (lf 12013854871)) (node (lf 6510321749) (lf 7969732114849716273178) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 15944730714125) (lf 8634103163766457532500) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 738678302235164680) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 7969885242734605287460) (lf 61029942616135) (lf 61029942616135)) (lf 3547567)) (node (node (lf 15235080355) (lf 134704133701640) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 7674512144379207122956) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 1044953873154637912) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441023)) (node (node (lf 130303739125925) (lf 138001058627616) (lf 130303739125925) (lf 130303739125925)) (node (lf 941365585509941392) (lf 6493992585651732906004) (lf 941365585509941392) (lf 941365585509941392)) (lf 974951) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 1130514568150859812) (lf 4228243499) (lf 4228243499)) (node (lf 1531274456545771540) (lf 8560145015501272629268) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 9445854497302812360920)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1130522267282505802) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 828753601639006240) (lf 53332555800609) (lf 53332555800609)) (lf 3277079)) (node (node (lf 2214846487) (lf 139652607492186) (lf 2214846487) (lf 2214846487)) (node (lf 14295834757) (lf 936839987327189000) (lf 14295834757) (lf 14295834757)) (node (lf 135805726941383) (lf 1044936279760633894) (lf 135805726941383) (lf 135805726941383)) (lf 3227993)) (node (node (lf 1324114368627269666) (lf 1130517865075179532) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 59928820162635) (lf 7969732107153134878732) (lf 59928820162635) (lf 59928820162635)) (lf 69826438291503) (lf 112163071557696))) (node (node (node (lf 1188989885118226436) (lf 9371846803936382615596) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4362477615) (lf 1130514568285077542) (lf 4362477615) (lf 4362477615)) (node (lf 53332287332425) (lf 7969687076654419230742) (lf 53332287332425) (lf 53332287332425)) (lf 2007277)) (node (node (lf 117108525670533) (lf 9371900864724097204300) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 720657306387382280) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 7305658340891777351716) (lf 1859683) (lf 1859683)) (lf 3408169)) (node (node (lf 53330676293661) (lf 9150639028225121796196) (lf 53330676293661) (lf 53330676293661)) (node (lf 113812943986883) (lf 114361557975048) (lf 113812943986883) (lf 113812943986883)) (node (lf 7047274569) (lf 7969930282029413957674) (lf 7047274569) (lf 7047274569)) (lf 3408231)) (node (node (lf 1333122667527847944) (lf 1130491477466808342) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 7449747535) (lf 972878683977744396) (lf 7449747535) (lf 7449747535)) (lf 974947) (lf 119860995244116))) (node (node (node (lf 918828892453732493) (lf 128654404042796) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 20669825044) (lf 1103486374122078256) (lf 20669825044) (lf 20669825044)) (node (lf 1558296054712647754) (lf 7969885235038023893014) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 17249067201)) (node (node (lf 6107127827) (lf 8265123246295321624660) (lf 6107127827) (lf 6107127827)) (node (lf 106115288670369) (lf 972859988789870600) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568226422340206628) (lf 7674638258362913259556) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3391803)) (node (node (lf 1008911880453079184) (lf 137999715434504) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852041) (lf 1071984262045827080) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084331) (lf 936853188446388286) (lf 61030211084331) (lf 61030211084331)) (lf 3539321)) (node (node (lf 59926672416811) (lf 1130500273828397082) (lf 59926672416811) (lf 59926672416811)) (node (lf 101553310987325458780586000) (lf 7969687075554907602964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1859795) (lf 128658162139236))) (node (node (node (lf 3288473609) (lf 136352327729216) (lf 3288473609) (lf 3288473609)) (node (lf 855785096216887446) (lf 138003206307928) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6241820701) (lf 7305703371390492999706) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 88521223397517) (lf 8634112170965712289876) (lf 88521223397517) (lf 88521223397517)) (node (lf 1859779) (lf 936836688792256520) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 7969930278730879074340) (lf 61029808136231) (lf 61029808136231)) (lf 3260743)) (node (node (lf 1351717) (lf 134705744510984) (lf 1351717) (lf 1351717)) (node (lf 12175328513094859710530) (lf 6051225687487578062860) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 7315742765) (lf 7969930293024530235454) (lf 7315742765) (lf 7315742765)) (lf 109961632350236)) (node (node (lf 103915728511117) (lf 1130517866417356832) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 8560027921910960783380) (lf 1728595) (lf 1728595)) (lf 17114783975) (lf 8043645193033766928412)))) (node (node (node (node (lf 1409359877) (lf 8412724189696705167388) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 1103509463061299236) (lf 7449600047) (lf 7449600047)) (node (lf 14564368533) (lf 8560181044298291658772) (lf 14564368533) (lf 14564368533)) (lf 9445854496202495295672)) (node (node (lf 14161191059) (lf 125357748158536) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956063) (lf 1103509466550960216) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401323098144) (lf 909828290536620064) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195163)) (node (node (lf 4228112407) (lf 9150612004428334268512) (lf 4228112407) (lf 4228112407)) (node (lf 15369609349) (lf 792726996127137800) (lf 15369609349) (lf 15369609349)) (node (lf 9076870068535266394310) (lf 8560181054193896308774) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835)) (node (node (lf 126455515504802) (lf 1130496974890811412) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027432139) (lf 7969741114352389636108) (lf 14027432139) (lf 14027432139)) (lf 131407411994831) (lf 128655746220096))) (node (node (node (lf 9887797112474236461060) (lf 8412670155297269645356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 106114751783085) (lf 1130534359494672422) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900407449987481672) (lf 6493992586751244533782) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2089087)) (node (node (lf 116558232961156) (lf 9371927886321861476428) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421881) (lf 101165002031112) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 8781397866791225835556) (lf 15504023779) (lf 15504023779)) (lf 3309867)) (node (node (lf 10625756967207516209168) (lf 136354877866086) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035941177416278210) (lf 891817184522125320) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8121032777) (lf 936849889374634032) (lf 8121032777) (lf 8121032777)) (lf 3482023)) (node (node (lf 7181033515) (lf 1103478675795738646) (lf 7181033515) (lf 7181033515)) (node (lf 14027448523) (lf 7969930265536739541004) (lf 14027448523) (lf 14027448523)) (lf 2023669) (lf 128657088397396))) (node (node (node (lf 1433745) (lf 8043735284817523802176) (lf 1433745) (lf 1433745)) (node (lf 12819308711) (lf 1103492971191943216) (lf 12819308711) (lf 12819308711)) (node (lf 14698569883) (lf 6125039693076896153626) (lf 14698569883) (lf 14698569883)) (lf 1157564758855778496)) (node (node (lf 86871888846994) (lf 9150566961834990714964) (lf 86871888846994) (lf 86871888846994)) (node (lf 7121298999747529801888) (lf 765696601867108360) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15638241507) (lf 891813892295540772) (lf 15638241507) (lf 15638241507)) (lf 3277119)) (node (node (lf 2885984291) (lf 138000118136840) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 6051198665889813790732) (lf 14564270279) (lf 14564270279)) (node (lf 131407411962059) (lf 1044943977549987910) (lf 131407411962059) (lf 131407411962059)) (lf 3391869)) (node (node (lf 11068532859376786292772) (lf 1130514567479771162) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 6493974571253223391252) (lf 123709085573325) (lf 123709085573325)) (lf 2040053) (lf 139653412798566))) (node (node (node (lf 5436219409) (lf 8265060189303468556360) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287171734) (lf 1130512370872401982) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101288607) (lf 891813891624452122) (lf 15101288607) (lf 15101288607)) (lf 3326221)) (node (node (lf 103914386186381) (lf 9371999948313946046548) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 765702099425329160) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 8781695104366632828964) (lf 131407277777123) (lf 131407277777123)) (lf 3244363)) (node (node (lf 303109) (lf 1130484879725854732) (lf 303109) (lf 303109)) (node (lf 120410416455883) (lf 7305604284502109274124) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 8781587036667273412678) (lf 15906726117) (lf 15906726117)) (lf 126454307012636)) (node (node (lf 6936768500368374268044) (lf 1130494776941264932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 679955) (lf 7969741118750436147220) (lf 679955) (lf 679955)) (lf 1693419988264484952) (lf 8043681221830785957916))))))
set_option maxRecDepth 524288 in
private def p33047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a944c4466785e60e4a332ce191376069c33283bb077a3ab2332ce19137638c40d3807b04263884763895f00b61a0c34286650cce1af43588ec1042638f474a896d0ab63b2631187e09d2b189431185d10b920dbc6f38ead0a5213dc74a4e3d82c2189431185d10b9207042ad896d1bce14a471e4ec182c2084c0e881c10ab63b047564ec78c4608ac0e58e5b03da3ae2762c6250c46292c6f38a489c6326ec71881a712a53b0e0b08ec189ee065a75fc7490d613af606389bc9d7701dc038894a9d7306840d389569407076c0ea8a029d6b1a9c339c7490ce53ab6312862312da379c4b549bb84c2388475a8e190c4a188c4dd8ead0226045c08d89e913a6392c70f8e6300ce08ac00a8e5b130e28941c981d5146e156c42b4ead9c4226ec70c8eb70426016c34286670d2a3ab40634eb78c4a188c1dd83bd146e379c5194e31824a38c47254eb580ee256a756c08f012e3ab2759c07f00b53ac61298e0105153abe3b586d49d5b391c4e943a18c4a188c6f3838f132a0e845464eab80f601dc4a94ea984a6383c3004ea7822e046c4e74ea583a62612751c5d50b92392c13e4ea18eb619ea6cfc5bd0c52367c3a0466d8cda191274fc66d1c213a7601580509d371d6c35e4e9982960ba274bc3cd1d113a5631181bd12793a4e34087590cf138e61df8e389d230eec1de8a8a8cd71be402d866b0d153a3e342805a9d1b016c19a86851d171d2437a4e398c4a188c71c4e898c4a18842494e878026073a742c22b039d3a0e73189ec9d03189431183bb077a29846f38a5c9c7b188c31088551c7a215a73fc7dd0fce39f62c787e09c7b163c42d4e219c42396c71d825f148a097c117862f0c56188471e82e91cb939e604b8e769c7b39e470c8e2104be396c1178621024a0acc1388e3d132139ee03f83b70d8d38f64e18e3d023639ea739ce73076e25c273dc07103aa0ad410c8e7b00d20ec43634e7b8c4a1884030814d091d38f64ec8e1f001a004c0c48e3c9cf3097c52a4e2184be04cc7104e779c86016a73ac7490d2939c6311862110f221d42c788729cdb1a543a486849c871a1c34b80c69c4308bc7108e431c3218bc3158621056601a415a82e904e2398c73681d11ce229541d883c31ce7084c73786c780b61a2411e86698cd21b1a738c9c302362762737c07f00ee25c2736c16300560622735c1011c511a4e3ac86929cd3016c715ce2b0cdd399e12f8a448d431cf43504e4384be38f65058a55035a259a710c62f0c56188402e80811c41386670c8a7d94fa288c51f81a312f529f671e8a7d03e629b470c8e429ccb046c0634e6381ee3922730c1a714d9397e3ad869e9c7b29f472d82250c4238f472ec133056538f653e8e3d1cb718bc31686231cb30814104822b1ca9395e1048e5582ca073a729c3c909251bc63ac86f09ca31d6c3414e45824a188411282cb056529f67228a7c9c9f1a8c09d4e4d8c420acc03482b5076204e402d8e2b0d45392631280e29c8b18847228e4914da0b14159805d0485392e3108125058e0aca724c97b04be069c51f4e478256387a722c22514da08bc721ca3f034e25ea720c6930eb219ba71fc6a50d1f1d6c3474e3d858a29f271dc6231c6538e61d0838e8d6b19a435a4e378d6a016c33486889c6b18947164e338456072a0c5c18b001e064a718c6250c4238be03384929c5b02840734e2b8eb21a02714c02900a1389e5498de7153138961178e2382c6067a710c2e90565364e6c985fe8ebb004400b81888cdb1da4336875d0c51387e31280e69c3b0f342494d958bca365270dc2f1079a0cfa70cc25f14f9385e03282b29c03380436a416d82da05bc2ee4df5852237d270ac5df088a151430b4e138bc618f2708c5e50c8937f66fe86d49c1f1d34365c7610d95383609982b31c17019c2484e098bea177c32d82830c35381e6e780189c0b19b43724e038ed238063b586c89ba30954366c6291ba21b323a2c7450b791c3e3a8870e9bff18842f886508e47022417446db8e461cb436d470b8e161c763b5871c9bfb1dac3a54dfb829612d26fcc7510d9937de009801509a137d60a38047021937ce2e885c31b4137c611581c687eb08a40e443eb87d601841fa4def8ca618626f6c3f9082137ae0068015064937a60b281eb038d36be17c8dae9bcf0f1c17c83929bcb026405c4de39bc62d441a58b488c3f196430f4de39bae2d4c1a78b469bc302e4009818e9bbf0174030848a9bbb188432b8ddb851e18f26ecc06100ca05426ebc35506922d2a34bc73d0d2d37561e3833f0a17140428585dc9ba718a43988dd18ea21d8a6e7c16702d217726e6c3c70679372e3118dc987920e4a6e3c6170be60d126e2c3d100d1370e04f840a9b830f0c6dfc127091505662f9861c82a7056402e81529b7b111c30f4dbb8bbe17c430d4db9895636de1e183f29b6b021c1244db3810e0b5c1254db1844e16ca6d7c3c7071512ce259863c9b5b12a431e4da985e636a2246c3c106ba0bc419f4489891a01942444dab824e12ac1e1848e9b530e7c1df838a9b4f18a415c875f0ec21b9a6d2c5890ba617146d1c2930c793686148863c9b3f1dac3ae4d9d845a072a6cdc16b038d36663a6872f8ec21cba6cbc46708b10f861f083e900d1365630086438c86364e3a58d918ed61da26c7c0a901c13636219842f11cd362e20184050031) (ReplayFast.packedGroup 6 0x44c312862300b61a0434187590eb619bc37e89c1141e379c76d828715022a147948003006d3b6e14389c4934f3da403180651ee2033c0998ec502623c544ea89a69da73c54522468b8d16016a740c127019e3dc403280630c4a188c0998ec51d023b4c7138de70d8e3b461438ed09c4f04cc0678f711e2a389a769cf1514921b1c4ea4ec59d8a085c10c8a7f0d8e2a22762cf15148e29243638e909d03044c02d80d31c7a1a043ac86a30266044c3128621050e3d9c4f84e3d8d0a1d2434a8eda9c4f2924507c28714fd275676283bb14a10bae74882ea934f3dc478a811300b61a143a486951da5035e31286231c4d033e7c180cf13aa3a047b48f711e2a044c06b805b02660bae52382191511035e4ea81130c4a188434087590d463d9c7b540cf93aa033c06b81351ed5035e09980e913aa3a047b480d71ee23c540898a47151227c410c80eb01da016c4d389930d063a7471e875b141e074433186bd05d527564ea8f829f0b107c2254f839ed2019431286230cce3d7a4eacf711e2a3a040898f691d22016c34287490d2a0a1c4ea4f81872a0e3a7bfc021006d3df61a680369ef701747b0c063048d3d7e7b88f15025a3d5e7648ecb13c53ca62ad837a9db73dc478a89d5825a275408981311da73ccc4de4e91842e3d7a740cf691ee23c5409683bd13c6294470c89c1850e2a22433cef107b5164e339870681af035c2c9813314b1164e06b806500c6188431185931d023ca2363c6210c463d822c9cf711e2a035c52182170226016c34287490d2a04b406b89d7022604c479989c081af035c7b58f711e2a035c0968127139e0a1c4f542eb9ee23c5452380650c4a188c010815f00160704175855b1db5035e315862f026a3dc403286230c42018c2d88e2105ca3c5409686250b2608e44338875037a275406b80d302623c444de45939ee23c5403286230c42018c2d88e211eee18ac317813505ca04b4089862d0b260adc74889db007203b408682050fe9164e31086230d8e21e443a85931eae2a22748c065056e2a2474883b707760ef47694e91856e04b44ed8f710226016c3428a6f0e92271434a8f3295333a4454983b915313de6340805a94df09945374f779ec608445234f759eea087410f8a2e9eeb28fc10d8a889ee7189431186669ee317542e481331edf04c41404f6d80c616c27b5c127026627c23a1c7610e8616f27b4c06500c6392a542c3471ed62a0c03286250c4212242518a85084a3da27b5c34700ca0d347b4cf0114fd3d9e778813a9ecb294479f8a229ec7085c1068a589ec3146c2da4f5f843e29427aec06304953946005805b1ca2198a35fc7270d7d3956065812f04f1281e3118a071caa290a7adc0991eb13d5e7ab89e29e7f059479f4f598262032a7abc28714a13d5604c8f509ea705941024f518246032a37cc6e30df13d3e31181e703953d361b4844e9e97089c2d84e939d26016a7a4c02b03da3d1e0b281889e8b1a0c02d4f4385ae0a127a0c28714b1264607480ed1d3a264279fc62303c6073279ec25f05c93cee06987c69e6f01b479b4f398066062279bc03d006e3cd6339867c9e67025c0634f2b810e3caa798c6211e5f04ac796c22505653cae71a85d50b92391477e82809e5316c45364f2780c63c2a0dac1b50d721d4a78ece350c5e17542e4862d0242398c7718f1d04f53c9670f809b02213c8e11c82bc9e4318bc312800d005e00ac0728f1f81ce04840884f1d85023c54102808705ae3bf278dc29d05713c66317862d0c463c5e10482070442073a78ac6231de93c4e708828b0eda1b5e3b086d69e2301d408b8139018e3c3e73a86a69e1b1b9c3b086d705153c2e02e824a9e1313a40c74f0780c6032a777c0831ddd3c16043824a8cff1c24371867e9e070f04780c2f106793bfe0438efd8446092a74ec08303e63a7277dce4513ad3be63a786e89def0a747584ef582d608a40e74ef38f7e02c43c04ef1892a1222777c1f3048d3bb63008eeb8c521d343b0875e9dd31b3c35cc73f0d7138ae02d8e2b006d3b9e2f286009dcb189407380e30c5e004c006809b031207cc08849bb937628a238fc7610e3d1d3e3a8874e8d131a2402d4ee39c8a396a770c9c31dbf38d44ec4edd8e2a1cb43b8470d8ec21c3276dc39315013b662ea85c90501381616289d88dab381436a4ed782960b9276ac5ed0c893b4e1d08a809da32a041dd8a889d9f188c0e681cb0026018c70f4e35825238d2735c0811cd53b36310862304660f142d847698ed61da47084ecb93aa156c4ef4193846a3b2c7108193145a069c4b34ec784663b1a765c2330c423b1e3118ec187a216c2753c3c500d13a96106820f1449064e0c9823513760f440c9823513763a561198e4b8c42188c2d84e3d80ba38a2423c0610b61064e42382331c9618bc0c9800d1c8e069c75c8953005600bc086894b129a03c43ba4193834e06a475c897909d2064a501c9f5022e2722423c665022618943118a03108e069c0d48eb901aa25e44a88e1f00260034274818c940719940898a0304c226d470f8013001a062475c49b59d4e26d408a89b69c63044c4f58115022e275471a89bc9407199470c8e3b04c2392c0338a03034e257a501c55b034e044c3128623129e25b408d839312a2005470f4665846a1992359c6870d66016c2ca81968d771d6435d46b19406)) (q (ReplayFast.packedGroup 6 0xe844e189c5023a3b447d049c5938a270c7cb8f8a938b033c3128621092627141d089c31e2a03441e88e1907860f245268a950432016c72989950d0527167c583a11e2a0f44175805b0d061d6c37e89c30742034450583c307923bc47298a9493873e2c1d08f15138a0a5c722825f1f4209c44fa8a711c32291410c805b0d0a1d2434a8f33138529c61e78a7094df3c3c09e49f5938a0e84067862104460acc15a82971c8a3e84068862507a238641e48a6f0432016c34086830eb21d6c35186fd09121254729813d13e9394e1768f2894df0e8412f8ed2938b271453783cd14fd29be1d08f15138a284e14383cd149127161d08a13023a046c53789c494270e8478a83d105d6034402d86830eb61bf47298a8907922a041768a129ca70e8478a83d105d6016c1438a0b8d021d643818f888743033c1d083b11d110e861d08f8a9323033c310822505660b1472289ee87430e840678621044a0acc1628e45132204544f7499187a20e8470c8225019e188415982c5145a033c31083a1044a0acc16282b51c8a087402d868103461d644f78a0b0d46264409c4a8d819e18943108f80946f189454c8da915190e861d08f8b01a218942e885c907860f341e88ef11f2e28ec2948a3389ee244a1d0c3a1144b0ec47c543a1874228bc06786250c42124c06883cd07a20f2453f8a89150213dc1768e2714261bcc4cac75b0df90e861d083b1076a0edc1d98f4b01ad0e8606786250c420e842494987844201a21d0c11d01a20f341e883c91eea016c34086830eb21d6c38186fd074228cc51b8a3f05da261c72943a187a20f341e48995050e047402d86850e921bd47b28f8309ee3cfc71383a094273ca41ba8a4707323d3c4c94995850e29240d18f3f1425261e7948399144a3d3c4c340d1819e2654068806b00ea01dc03c89f113da089472289f71f470f0c03440d18c4a188406780d1092527c63128621150636ac4f84fa1819a04544da827113e13e7e0418f949db7089476d4ed18c4a18846d58e45150503563128623072503464ca83cd07a2034453f80d514ba38840d38a3281ab033c3108067132a0f3476880d1932a0f441e180d1150603545328e21130b069c51d40d5819e188403389950786034454182b3058a29ca068c3b1132a0f4454480d104320354433c05b0d021d64381834d0c4a188443340d187a2265406889851e2a3884523498587a203444ca8a8907920ec473380d51f3626127cec1a7146d3e6e109821d1451399e5218989834e2892068c99501a23c547338a4681a326541d88067019e188406a80d31f363e640688f4f148e0acc1628a4481a326541e88a8907920ec44c480d1130d3e6e4ca83d115120f241d88a4b146e034610e80d09f3300741cc803f0cf61d6c3828e529f2f0f0c1e68a8c932b265403a806d00f201dc4f6828713053e56111806893db189431089ed1b5629924c1c6250c423e4c6d589eb1e9e260a7c9c9971e9e29327c8c3b109251b1e11886c69e9718843118f4a8b63188431185b09f1f0f341e88a92952f0d441a68a9709462a527c6c06100ce091a2d8c2310b613e1e1e88f4a932b0a1c4ca4ef187860f4454e4e538c4a18841a68ef107ad265672989949ee318943118e618792199a729c6250c42033c7294995819e3da47b88e61043e047406786250c42016c34087590e06265478a8f871f133c5431286211f123e2e0678e889f130f0c526834d10cd2656730821f023a3e0c068899513ff27fc50bc0cf0c4a188470e8a3293ff033c31286211c3a069c52e4995843e04744c2c985146e069c5304985819e18943108371145238bc31181cf02ca06b44ff437180b61a143a486f5019e189431084f71c4e124c1e181a714c9034602d80cf0c46088479f8f4f0396073c0e8815b01a23a5c54586830eb6198c34087590cf2284c4ca802106e1034602d86830eb6198c34087590cf2261401081a3146e261c17680d0930b1a0c3ad86630d021d6433c8a17130a0bb400e80d181a200f27c1c21f023a016c34287490dea033c3128621149628947c18f879c3a29227c1c0cf0c4a188427b8e27149a3e061e184929cc33da47304f719d2e2a62730ca511e2a28fc7308f6594a23c5451f81a31ec93dae108821b14513da63128621019e3d9e1e884929e9f08847a743719d0200f41b880d181a2002a7afc1d51f023a0276dcec51c8a27da4ddc9bb14593b4653f82b3058a29c2762c3bf011601a2544ce1915113a0600e8040941f01d403b8a0f13e938f6030824a9c4f0ecc1768a85869a0cd24c6c07700da2632507ce4514c1269e317862d0c46072c0e7806902ca269a4f9c1d3032527561e585b0938308cc2d849a7810a08224c0c3c50c42188c11685b08743068c50b40cf8c42188c0318065025a033c0368079074226044f08e390b623d7a1d0c127019e01d47b883a104be27ba1d0c0cf00ea3dc478a89eb050e27c2067cf71025a019403186250c46033c1d089dd1bce1b1c7af43a1824e3a040678f710226019403186250c4604cc0988ec51ed20e847138de7134e270434f875b0d063b4402d49c181b2025c76d49a780c601947b880cf02663b1478a811313aa38f402d43a19ed204cc06780650c4a188c4d389c10742379c76843a1952627cc54c83b701da0e824e0c9a71ed2018c0328f71019e04cc76281311d02) (ReplayFast.packedGroup 6 0x3b2406b80d10dfa1a04115823310ce3864733855b1f391a0631280cf01ce023c72480e91c6a034431082b31d460ad402d86810d0a1d643a486a30d2a04e406389b68dfb035c00489d7034e274a06bc0d10012033c2ea85c90c42089415982c51dbe09f2068c009019e189431180d713b6039c00a898301ae3b240688a2f1e2a291c2ad8a3715111a7e1cc803e81a3034406b81a714b116c607380151b910a861e585b081af3dc47648f6905423c544888e350dfa3da41508f151222189406780e7011e03444c48e351d22188406b89c91c861af206bcf6905423c544888625019e039c04d808f002a03444c48e351d92219c74880d70c421a7c35ecf9100b51a7e7648f150d0a1d2434a869f0ab63af234fc6810eb219bc4d98a93003e00dc0d9834715420dc628783408543035c06786250c42260471a82a1023e38744e342a19ed23dd406880d7130238d44c48625019e039c009808f06e23e2a06bcf6901a23b241508f15122238d44c488670dfa244431280cf01ce026c748832f1532188406b89a9003e016c34087590cde00dc1a68a970d3e123a06bc625019e18842498e9100b61a043ac86a30cde3b2431280cf01ce026c72480e907861a7c06b8f990ab61af44a0c2b70271219e5308a430ab629b2150cf6901a23dd442282a086e3188c03381cf10cd0a8619785c90ba214a454c80090c42278c4ef89d309ee0dc4150894086e300244eb807706e1263604281109313033c03a80771d0626324c2cf631eee290a06bc3a1133e293400f8f7c81a3002476480cf0c4a188c33580d713b62a24073801501a2156c4c1cdc91501034606b80d10442291a4c0c009019e3a5c4ee40d781ae3e2a1bcc62f0c4a0de2488c0091ead035e06b869e911f26f478889ea8d3f019c0048ec9019e189431183c31de20f244f08a9501ce156c00981cf1499035e34f80671d92033c7c78e970792035c2ad8a8a90cf0ec4764886700b61a143a48695111e156c06389c8911f031c4e648678762016c7368ebc8d3f019c3358ec9019e1894311869f1c6a039c009809b039e3a44422819f09da0f2437e834d00f20ec401a89a9003e38aa422ce351db11bf608f89cd1392156c4de46bd93f6398c4cc469f80123b244f1869f1e2a1af234fc00913c63b244e9869f0d7b0f24765469f80123cfc0d189d086f33924073809b06f201a2335c6230c423e1a1d0c009019e01d4036807913ee265c73189e086f3020c043811085d70f147a540d18012033c312862313b6034452340d78012033c312862313ba2924068ce8701cd00d63358e268013033c312862301a20024035807700f2035c175898d14ca38e450783a11c3238844228a2914ba0f044dd8a430ab600d40d58379111d0e861198ea685d7035c00480751321035e004807900ee01d44f680d100120e8406b869f151201e406786bd044601dc03682eb1d8a2a042ad86250c461f2235ec3a101a2002403b806d00f2035c175869f13262a245178e391502156c35e83a101ae2a24068800900ee01b403c82eb132638e4540855b0c4a188c01a81ab111e0d8c54346bd945e2a2431285d10b92188c2948a7f09ee244234fc2870743002403b807900ea27b4004806d00f201d44c1437986c629a206bc379078a3d2c0048077019e01e47a080d686f3002403c806d00ee0bae5328a83050e3e4a004ca250011035e5328a43045a269a004c3a105d6002406b8e2110cd035e3108ec700130bac06b83a101a21894311898513023c547bb805b0d061d6c34f86bd0dfa26244f889ff050e2a0c5448a7f1bce2a042ad8f2906f2001c004839501b2070407481d103aa264c042805693ff27c44c480d7130a0bac1d089811e2a3ddc02d86830eb61bf434087590cf20344312862313fe2a0c5448e53150238e41df8f5f132527fe14389f19f16260478a80d7078629324c4c0d705d626043108623046226241438a83078a16d428481b3150d26261188f150c42188c52683c50b6a14240d98a4e9303260450b81a705d526067c580d101ae26041e185c90ba20cbc2948625147628cc54e4985823a04544f8498193020bac0d38287145d26061758985130226224c2c2eb01ae26124ddc22b134d21167108a2914da18bc31285d10b9218b4311832f09ee14a448881a3137606ec2ad81bd14c2211471c82049377290c1158a0685d70e8406b8a8d14c9035e17583b5076e0ecc7b480d690cf069c4dd42eb85d60e847b488671c4227fa433cf8b1ed20bac06888671e2a284c3128623151229fc5238de71415284e78a82eb1425219e7b482eb01a20f342e885c910ce2a4a51bc3d10b6127d631286211ecd219e29489f485d73e2c1d080d10c4a188c4338f1507a23884175811d1512291c1e48a0b9502156c48a42eb81a20e844338f1507a23884175834d0c4a1884311805b0d021a143ac87490e061bd450582871512245c48a83db07b215642ab858f08e22a142f682ef1b3d282e31286210c46294448b89150b1e389c1e48a4a90cf0cbc06885d10b920f442948867023a2a244fac6250c42188c48b89150b1e244a433c3a107a2219c4e2cf751f3629f24e1cea5042a28a21d0c0cf0742088c4e183b1138a27d472580cf1d2e28da4fac9c50762088c19783b913ea3b147a58a9893eb3dcc54a49c587620ed41db83b301ae1b1c7b98a8a9387))) (q (q (ReplayFast.packedGroup 6 0x1cb439547158e5a1c52388c72d0e211cce39f87388e371cfc39946618ed61982371c6e30e351c2637187088e331cf438c46a98e7a1aa2314c7670c511d7e3b286288e8f1d7c31447418ec618a22dec7470b7919863a085bc801719840054985812e39924bdc5f31c2925e62ef8dee8c3f177c30f41598bbe05624bac0891b7113ae2f084ea8ad3188c2b446518c42194230bc5df0c2d10862f184208adb188c2b644658c4a11922b5c6230ad515be311856e8acf188c2b346198bbe186230ec5df0c39186e2ef861a92e30024756496d85f237324b5c00912e925a6004897092cf00244b5495b8012256a4abc00912ad254e0048952929f00244a7494d801225324a5c0091295258e004897892bf195431e488f8b0a18f2422c4cd00311d6e36786c18e7e1b02393c58904011c0608e8f328dc312ac6e046c7824e129c0a846bd842208f234ec12709251a1e2538685824e1242341c08907dd0b9e39386e085bf0b9c31a82de8cf71b8c380466b90ce009c1128621058a3c2c15941bf8eb21a72013c027037e0024342896d12d2048472480f501d2398c71a80090c4a18844b1894f1d76252c4a68211023e008c343803d0cf61d6c341866b1b5625c2343c00903a20754767895e8d0b00244b48027108a3c544c281bf1c6a00244b18eab129e254c08f82b7025a18943108e4901d204e4354873d0d0e1af2331c09b025a387a150c091018d009e0df8e350baa1724013827b05ae3caa013c027054116d610382eb8106092a06bc0150655009e4228223037e00244b682eb12f6009c02dc12d06f1009e0048f1512be0eec10b89530232035c02d86830eb6198c0048625025a3a5c0738ee512d6023c04d895705da25340af802700150bae00489530232088c78a86250c42188c34282eb111e1b1c27685b5033e019400980e690cf00244b34845908a06fe1d082a1037e3c544334989824601a24c1c0170655260600482d712cd223e11186210c4614242d646fd82c6063a37ac05d00c2124a363c00912be035c4b8896b12f2085c1d982ed06963a32342c3cf0d8d06fe1d082a1001225b4004895b023a06fc7b586fd111e18943108dab13062444433869513020eec31286211b5639bc02d86850e921bd44c48081001218943108dab12e20eec0938e9712d6055c17684f7066a129c1a48974931300244b886210c5a252c1d78399053a23524c1c6250c4236ac08e82b51222219c34a89818012188c4ad8e7303a207340b28eb892a30f3429446df80b61a1c39e86df05452446004897a911f223c2ea85c91edd223e315862f037e0b9437e86250c42219c34a888f122227a4249862300ce072c0f681a113cd24467b586250c420adc4888493147e17442e483cd0a5239c2488c2b7023a189431089110926188c03383c3039607440f68e7b0342286a488c6250c42124c3118067039607b40d08a22911f18943108e2f0c5e18b43118e570395219e004828712bd1bf6311862113ea1ac60328f6c8d2b00244b146818d0e016a335c3b31d6506fe2ea85c9050204c40df83a1801225420dfc1bf054300244b441bf8cd606fc3118221039607447a78f3f023a0e842d88009054225b22d8c08b078201a2150c00912f60eec15043a1837e188c1108f3f1e9e072c0e8866b023a2a64004896d05420de60458fa2854300244ad897112ae252c10d8025073201cc7498040837f03443358f5700120a1c4b440d78012254c03e897081a300244af40cf844e092a004c0cf01a2002406b822f04e206fc1508e45136a0f241bc42a1837e035c15080d0837f035c06881bf1c42033c1d0822f1c921884159862b0c5e097c4c941bf8742034406b80cf045e09c478a8e4506f206fc1e88e188743035c78a8a371221035e06786250c46035c2d886fc81af034406786250c461bf407380131d0a189437e80cf01ce00340098e3501ae03447648f691c32219c0df8e631cb6064c0c486b0837f00247648e310ab6280a004c0d100120e840df868105430a84710468181a200241d081bf019e1884117827105660ad478a86251c8a1a0472480e7132e0de4074808f0796223c10c8e188d03002406883a1132206fa1d0c0d1019e01d403c89831db626220dfc009019e189431180d70dfa039c00a839300ce0ec41e589c50d0100260688ec9019e189431089811e2a08bc15982b504e200241d08a0f13063924073898901d2023c72282eb111e156c70c400981a226040678621045e09c412f82b31e2a18bc31580090d2a39240df8e2113270ba40a38dc4837f189434a80cf01ce023c72480e901a2188415982b51d9239140df888e8d2b18843118ec1122100260688981019e1884117825f056618bc312862b13263924073808f132e0ba40a380690762016c34287490d2a031c068825f00123b824cbc625019e039c0478e4901d2034411782711c8a0de403083b11c9a016c72189b6932703444c0899184be00244ec498181a217542e48981130638d44c48f31058a09f24c1c07700ea03440048efb139d260606880cf0c4a17542e486210c46260410582b3056a260c71a8e4901ce3a8c13e80e90026023c16281cf1386223a4c1c0d1019e188410582b30012274c1078e0513ad260606880cf0c4a188c37e80e700263a144c080d701a23b244c18e1910ce069c75b498393020ec474a80d09303) (ReplayFast.packedGroup 6 0x3f567af82529fa7055c14881509fa30ae47e7c6ed0ee52cbe0d08b2e9ce70a4c7394fcd83622c5a7e5c1a70346333a7e4c1a316a53f1e25f85249f8b175c2ed81749f87029c04e810a9f8304a40654fbf879e0cfa7dec50f1c453eee032806102ad3ee62cf84c70a3d3ede1d28fb585e60e2a7d9c5f90ca13ec622f80e69f5f0c042ee4fad813a3eae00780b89f530bcc01880189f4f08540cb4fa580620c9c195841f06d937866f086049f470a4c7d0c10d0222026c0734f9d8796157c180838c9f37011c1d74f998cce0eba7cbc0cb05013e4e3be80b10f75231625d84bd11893e4632e8dda9f1f17d42a686169f1712ec26a45b98b72104a76bc63b0c663b5a7c4c1251d493e1e2f285fe9cc711bc7314f838c760434085802900a9390e27580331c853e0626081c30ad13df63198381075d3de623384569eef0a4c2c4804f04093dd618383190031035e00680d680b300b402c4f739a0234442ad8d189ee317cc7b7c65b0c312e860ed8ba09edb3a9c24f4f6b87c612d22dec5bd0e2210427b4c58d0c8d3d9e5f08bcf01da2d9a7b2c74d0d9609527b1c6d30eae180a7afc71b0d9d3d765ec80ed16bd3d5e36682529e9f3af43a64f4b8976135a7a0c587031d2f0e1b9845697832f045ac80ed17853cfe23887408827104c79ac25518c71b4c3894b8b89fe17725becb7d1e7e2f8c0778b8a96fb2df46314e39803a00dc79a8e80970303c40758b808e771cec3b74e199c321d025e8ce3908212df65e880f116f93cfe07580ed16d12e460778b909e6708a40b5819e9e6339040634f2b8446388a794c02d00a93c3e318862b1e1705c40b985dc9e13392c14980529df71244778c05d07e13b9604583f094b30bc452c4ee18366345a76fc08303ce015276dc087024a01a276cc3a30c793b4e0438ed1824e01a2767c221048d3b2e1e083ee9d9308840f18ec782ca071a762c2bb1d831b9c75ec6cb04a53aee29c88a29d7314cc296889e8ed31da43a54d999b32180226dc4bb09b53ade0198a069d6715bc2c0838a8dc71b8c33b4ead811202045b7469f803a1a7a755c02f017d164e2c983d89d4f1cac3af4ea5845601a2751c5810ad13a5e6d48b6c9d2b024404b8b5a9d27029c0734e9180663c22746c03300313a262648e878bf617720afc20d02be074c0e0432d878e0cb2741c1f9049b020c02a4245849a017c1224e7b9bf21ba2739c04f022139c61748a13096939be25c84d69cdb0fe421584129cc70fe47314e679daa127c3b8c72b0ee1398e2158ed508261c3c3b74e578cb618f2061c09b01bd02f6061800d0179393e2218e309c9b0f442d9432d85f20cfa191c32300220cb2725c08500a9392601683a51c870bcc1924e398e221d7a718c401084138be2eb84eb00660bd419246d98db237e412a4e2b8982159a710c14b05c5387626280189c331c3c2094e158bca180a702c22b056538063a686029bdf17844474de3898a130c00c4dc188d237026f0cef90575375e0a4814300d137562178dc69b9b3bac2ff4dcb82ca07226e3ceeb0c0537061fd845a9b7b02040344dbb801a06226dcc2f106be0cf26d5c02d00a5367e017818e944702245114d8f80f201b403b8bac9543049c0448fa2953b0a843498678953303c401e4a978bc2063a54ac4c70acd2a4e09480a101bd2a3622f8d8e951708941234a89823e031a543c36908412a1604d812101ea037a4fbc57f13ed2a0e1238a8180ce0fba53fc08b048d2116267884494fb1154245451787861242288c015013a027c1a285110a2e177217ecf5d029d0bee17e82fb0bb929c625883ea94db08941628a5c94d3264c19242d585ba0b5431e420383f2080a532c293040d29861fd845694bb022c1254a5986c20cfa528c12f00d1293e2558156949b13a42a94a4b802602e2524c2d10c79291e79a803e94871c241ed4a3f8b0215b251dc4670e81090e1138242946f089c1234a3380c6053a517c08b07dd28a616582251e09289610c8e8e944712ac0aa4a1b876e1cb250bc2c5044a092a509c22502660de24fdc13313f5283e2c18206941700cc1924a0793260ca24f5c3d113d5280e22a86e093ff0f341a249fb846637124fbc4c10ad927d6348867c93e30bc44f6c3cd067927ae32789c893d3094c4f3ce010511278e00b818e93c30f0419e49df893604ea4eec3610679276e283834493b302040a749d788ca124a4e9c1fd03f618f2164c2c90c79274600b8326939f1a4c34649cd8e5a393a4e4c2330b65271e1788344938b13b41a243ab879e0d0a101c3ab00a907fe101863b03fd192611986490565270e1788361065126f638183d6937700ac04081fb020a01424dbc5810c7926d638a85bc93671a4c4c249a989d2062a4d3c085075201524cfc2f106511afe35f81c09333160c10249978c521bb415d499385ee0bd42ee4991805607f41d680548ed7194c6dd47678ebe1cac24e47658132032a13fc6150aa109de13b85cf04fd1ace10e86b2806b0ee401a476385f237523b0c5df1b8d1d662958de28ea300bc6f042a1822e0a823a4c3b515091d1e01781888e8b0d5c6eb473f8c4a372a39ec5df1b791cee3a887448e631d4439847398ec21d1a38bc7490e2d1a463a486908e5b1d647bc400b8eb2002a37dc7590e751bbe3ac86fa8ddb1bbc37646dd8dde1b72369c6ef0da51b0e37786c28e57)) (q (ReplayFast.packedGroup 6 0x55a87bc08507e538fe0598e3f027543d64a3857710b5436e86d90f38aea15dc41d50f1922a15dc42450ef8a821872876c14705c93f467e88646a1d705ec12950e98aee2132873c19b21cb149429090e3879e0cf2870c4331b25437e6e78188a1bb04d408544158856105246dc46f08ce236a86dc8d10afa215a86cc2f30721435e49a857b10ad43567a78ee6a1a7149c30250d19ebe39ba867c5fb09961772866cd13034e2cda865ce3121930bcc85bc031064d230685b84da903f207c23884731015207e4608479103d23862fd9026916f238423588b69f1717d42ee48139f16119c23688129f17235c23988109b3315cc6cc8f8aa16b08d485a50c78e3640ca385c4690e15430623b90c0a18b11a423a88baa1871b4c129490988d211bc48450c188d211bc40c48bf88d211d445f46e98e621ba285fc033065142f61fd8bd0a17711a423a846f117142e6040805089f312f42c784f89c3b13ac18f8e1ca16f3d7c12b501fa03e177285ac13505793ebe17f8faea003400431450b3879614a2858c439215f02c485250ada15642b44028471102542b62398479116142ae23a846f08ee2022854c02b00a5429e21c90a58b723d8a180c30109a1428e17c83c70719374e8188200897712ec2b98dd309ad42862f98528a13f04dc3e6509d9b16108417980b50031426e2f6866ca1330bcc00c47ab8f9a10f43d55097826e1e0284ac28f1cad424e04d80b88db71b6c1465091802600540e780670725423e066828ca11b005400880bea117094c631841087cb0f9403450898bbe196431e5087850a2822842c0ad019a043a83bc4bd0bce1d0c83b4dfd853a3b9c6fe8288a10709547078ee6a0cb0f2c1169064a10317dc294507f82e605942755065839e005c1c9476fa0ca1dba83ec439112f10ec44b4e039c06191a83dc08907e541e67a78604a0ef1d343004af38c2a2bca83ac58f114541ce2c789249b83163c47c475981621e12293c5270e991d163ac87448e170fec6e0870b082141c6019818e9bf337e4390506f8022063a836c5bf0c7941ae12082089caf177c72b506980c6055a27cc33309f1419e29485210a8a0cf2832c74f1dcd418e41680b1120141860908068a0bf1ce43a68ee6a0bb1ce43a68f86914310dc21c88a0a0b710dc21c88a6a0b308841255057816210646318256a0ab017c02e81cf0026037a829c09b01814146828882882ab04840aa50518ae6208a827c29705c941362f28dc69dd73bac302502980f240a2802c07502753bee1e18efa8a230f3c288403580f200d2801c093200900960129002a09715cc7c54ebb8a5a3aea765c08b1d953b6e1128eda9533008c54c4e538772394a761c2191d853cde00e8f36891f04b42475049825a4062803c023200d411e1138db29f03160c7c044db8ae6136a7e0c0a11f8139b62378e6c9e1302147844a23824e288a101c08504053a060368e808e7b196439e40e58c4a039400a862301c601941c9812b004d40d632b90349c5715fc7154fb1825a3ec2812c50320493fbe3298feea08b04b45464dff8ca637fa6cdc2291b35410e179838ca0830f4481fc22d00d140f61e68db8a077150430c825f0a4140e6221861aa06f17b4320503585523eca819c53102fa15ec7375031802600340c7502f871627da816c4c10afe13aa759ceb30ad140ae2ed827c9c83390401b4ff7879608b42b185ae9f4f05847d34eb9805e03025c8c469172131a663489350af22342634c5750ae623225c8c47708ea201a5c1cb83172231a24a1c5ef0bd217b44a14d7b8bf612fc28f47599af61d623a2cd7b16a61d145aa4d7b9fee35ea44ec8a11d7222727d8c0a91f6140a61ab849b07b506360b2818c818704b406150278bba264c804c4cb0031364e2f28d930c813efe2838fbe87eb05ac1fa41ef89d200cc0c6855303d607bc307863c996f32dc0d39008891f0f24230848e8fdf160426683830acd16b60bd81810fdd16ae2d580670b5940962e585c30ba2175c0b68223033d408e016805082a305447c8814e89ab15e426a502181ee014a80fc3f70821407623483fb0821406e52482849d4f3a9c250501988c2038280bc4af0c79405620585dc970703c40758b82a02711f407346eb857a128439586eaa0233f7c210500f873e0fba806c1050c79402e14e8ff0a013068c669500781e201bc01f5005804603bc05949f5804601bc4fa500383b60102524c2d91491400636982569fff2afc606834d181d3ff67b286009ff70d346b54ff986ae356a7fbc351069a0d4c6c34ff59a4e069c6a84ff39ebe13723a3c1f10e8d3fc63b48ee69fdf17c430b4fed822e04f24f9c9f301a13d8e7b182549b03068c6704d7b9af60d5c1ac8d809af735ec1ad8d7c9fd711847db4fe9897e13aa597cb2f16353f9e4ca86ae9fcb13a46cf4c6588a23602293c6cb04ad148e29385cb0a452e3608b8c5e93eb03c44fa4b7f96fe31940778b8c96ff03c40758b7e9fc717943204fe1870a159a708c29d1c213f7e2e685db05010dd617683749fbb06041294adb9eca1812553caa7156e2a8c0768ab4954f3f7455380ef15b53f7607880eb15493f6e39781830af613727ecc4e7064d27d601f89f5016510561fc84150e1a1ca4237849e92f317c44bc4f6f8bea0a0c7b74fd78b0e18f261ec425187932de65b81ad1a092cb60d081a31659) (q (ReplayFast.packedGroup 6 0x1d406c91a9006d44a612d8267225147661148068a3af0d744f851d58126045406c42cf8396071c0b9856685870b3c161863c953b2a748034e6d898215a2631cc631cd9474e0c084dc9c8301d4150801f1c81429e23790a6a3a311c439c43ff81220ffc21351cf86de159a8e6c5630719472e03a81391d6b3ad401b51c98bb2172c13e51c78e9a47163868deca34317ec29450c19e16073a832c51b1af1204e860881280e3158c832402580e20092765c3631d952a660378a98a077161c8d041ef86ce07ba3b8c5f32075127624e87710c89470e120823f00d147062358740a37f00c46f580baa37b17dc2d48650a37702c412a51b980620c928dbc2271da50ab615682ab00d13e1e09b8473093d1da63b48f86a36b0824103823f039d41ae022906aa36700b40188108908f017c42351b18ad2366c29451afa31e091a8d6c29d1d8946ae2e685cf0155130e27584c3064942f623490bc9c8b391401351a99cbe19c228cc5190bb9469e148814b022121ee43d846f08ea21fa8d2c5fb0a49468e200840501cd4686262818509d541fe83f81cea0d3017c834519f8222043404d8eaaa33b01941c78026a33733f45aa81a31a4d380e14e8e0304a5466613485dc929706f40ef40d18d2a03444a55197850a357a0bfc17f04a545fe0bd917e9a5f04948b78156998718d40884ba5853a44225d0cd2b1742330a5cbcb971a5e2ebc0ec8cd8972f2e5c0e981db17492e5e5cb81d51995465614e828aa3271a5401389f312ad464611081ca9e4b18f4792810ca31f08841138568a2d708840e35125837a0a2271dc05d2249064e26084eb006645aa068ce3b032607540684f3982ce3ce26ddc12b01cd352e0098dba9a4334845a781a71a95198e0868663022127ce3118e3313e546362ad81c0a317005c009862501ce391c032918981aa009a8c3c2ff0715395672a827c895313042545185967235040d38d14a30708bc0cf4ff59fea2d528c0c29d057545fe7609108a2fb102406e917ba22611928bcc5cd21c945de2fd9175964a17727e5c01f006d1e8e3d18b031f9632d287ec43321f945ce13e9171814a17728b7c05f00ba0aca8b6c34b06b22cca8b5c4c10ada3d1c2754b25849e45aa4d3c02d134d1e8e3d18b24895312a42b4516b84a200628b4c3c307d935e6118819e8c0717943014d399a7235e41438c90a29f453c87c51679a2a338c0d18b38a2cb03742324931825e0aca3d1c1ad03422c4a3ccc7990f45226e59d8d43034e345a446cd8b003202d42104437886e226c4464905809e0eba456c5db04f110de4568905086e24c244dc43b0872226a6accd591a820adc6515163853a0a22445c42b11152c966818fcb1649458601880bea2bf036c232515d8bea45628adc09d013e17728acc25104f1455e09282b29b93372468181ab1649453e093810aa29b04b4086514b914614d44544fc384a60a744f344a98b0613048ab84eb030a00cc2b682f309520f2c14985e10c4645348a5863d0cbe453c26085e10c4617cc2d085dd003202747e180a7021e45560938dbca29f12a42c184c10ada0f2c2d980630921453617983cb05260e2c7db8f77044e092c04380191ce6026c08644a98982160c2b683cb05261784311863d229a06140c3914f22ae0bcc1c584a90b424552254c2f307961294254909d068a0db472151578b0613a48a6509b88d6426a8aac2931bae00648a980dd008a04327d1cdd700d201147d1515388fe01a28a8c5e90c01453e0278f77070a089c125805d02923e8a8a6c293040e080402280cea297102400c4dc9835206cc589476f8ede3f8a45fc5830c463e4245bc8bf116d1e6621787988f6f10bc3db47c3879a0db23dfc42f0f7d1ebe3d787c286fb0ebc333837d1b914526217878aa28f10bc3e04833885e10d441947af885a1eba7f9cff304a545161428276a287154c28f5141896a12046eb452f8a5e24fa89fc5fb0a411b0e46e846b1169078636181e0a27b17cc32c84472277151430b4f6b8cb2111c7b5513987ce0f7c03451379faa135a804c4c920113b7676e8426a26b15ec89a44db9faa136a89ac1831ead4446066911088b311643645133a1da01a2485c90b08d2239a839d073125d435e86b85770ae6213a898c46f108544be2f5866c8d871b0c39a511b88de446a896c46f08ce23627a5cfd51e9544ae1e88dfe87cb0f2424543dd87ba0f92894c2fb068937e66fc8254a24f042c0868029017d1ea621687a88c87151c7f746038c86180a892c06507d940ee25f903aa247019c24551218bee194288fc08902ae01941f844598e3a116244cc00f113144761ea885c911710c44455103a206119288dc46711b9446600980170815445e0308490a22b1ce43b68640a2270f241c65111815a042a887c47511854436743910b805a043a86ec471116942ee06690dc9bab17a46ea48b1a17622c2743c10b021e020402a48d7801e005c19248b1916211c423388ae916322c423588d6910f178425f8e8690f721ec238888691d723ec2bb88428e27430c389488d91d610f4446490d88de11a4486510984720ae244cc013017d225e44b842b08661f0a44bd109112e226246fc46711bd44264748435110d441e19e8522913310b444c5105819609da881c3c909214406092810aa1ff0f446df50fd886a1ea287dc4c502e943e6085810f0102) (ReplayFast.packedGroup 6 0x15fc19380171be20bdc4e4825911c128be32e8135091a107c05a803913c2178c25a813f07860a440968e1f018a3c941d38031145e161c1f7832700be005c56c81cf03fd2b6600b8f40945f197409a848d083e02d401c89e10bc612d409f83c3052204b470f80c51e4a3b5c174841d0bc60e9c2c5826304b2138c2ee4717825a404a09fcadf056a125401d806f027e1a9c3398a2f026a1974246841f096a00e41a3831506ce0d74561840d092a0ad409f86a70e2e0d1c56c81350d46197425a878313c204b43ec83e104162b8429d843e95c32b5c5a48b4f022e0ee43964ad995b22d542128b4a95bf197409a848d083e12d46d4803b007211844f0878295bb456c05c4acb9b9e367a528c09701b128be7ad848c93c30a44086494d9e16071a3c4c3c908c23ed236fce0f21d51af622a83308cd330941a68c1e891b00ec01c91a70f050cc61e48fb4827b108420280ca807703a407680f10dbe00ec1a3813d1e0619a4198848d17ae0d445e946698dbe04f407480ed01e22ad4251848c869f00c405c42f78afe15bc17b8326827b1b7c01d80e901da04f420f80c3069e0afc8eb866915c51aae27491f48cd303b456e835118fd0d3e32e8135083e03a406185e30dbe00ec1a380ed0cd204f41e186ab006218f417483a704c21af4781834f15ce1094575434f80620d1c3c4834f06a2139c5178327002e3f923c4cc77034e097c63a46bd868e30dc56586bd06b60bc47ec8c388d570b04062413d80761b7c09e86ab01d2107c01883471e0602e407480c301da026435e8c7f01d200e409a8425176d1aae36f803b068e03c40768f030d562ad45e9835109462f5a355c0e90662123682284208663128c36f413d80760d1c36f80f101da03a4251813d08423c0c8228bd3156a0d445eb413d81d2030c074865d026a178c36f803b068e03b433483c30d560b94018828f0c76128c15a8495066225343c480b91a9613ac09e84bf09191e2624a82b501d203b401d86df0946178c32e83470cd20f0c3558331129a294436f803b068e03b4274830d13c21e22528c031065e0d3c274813d017128be5758c7b035a31ba09ec099027925360188347106f0c9c00a80b8866300c432e81350bc61b7c01d834701d203b433483c30d560b9414782b506120c6c19880b8869f20dc1a8834f15d920de575835319210cc62518347092a004c04c91f513c204f603786bd022e04f43548789084a0cc46448c7b04221a023c4cae718d606b463b46bd959630dc1a88c348d570b44062466981ca0e82062c63d074e28ba01dc03b0c761b7c32e81350f12107c20e80f301da01bc24a840d018a1aac17282e904c21af45658c2f186e2b0c33a8719087e19a41b381b3187119a609983a705520f0c24986692196119235ec789006203a484946ab892a01bc3c48031018a1b7c1e180ed01d2022c41b8ac30cea424c15a86a9027a046435e82c50d551af635e8c30906f030c6f28aca818b1b7c3c4841f006203a415a849521260312334c63b0ae2161c41b83ef1d3e022c82740c5822e0314076806f129a04f43538673158610948eb8ae680771b7c32e8789083e00c407680e900de0ad424a85e301860e8431e803b06ba29444a686691fda1a9c3398ac3084a2b9a528c0e91bc91af615a86a9027a046463e82a514a119a615a80ed01d201bc5658ac30cea1aa409e81190d7a30c201dc65d00de03b43c480e90bc6030c1d08f910c7a1b7c01882b5092a19a456186750d5204f40898119022e1af401d8c7c95bb03a4642403b80760a9489c46bd857e1aae6f28c328cd3197403780ed0f1203a42f180c307423e4431e8031056a12545728119027a1aac33486bd16fa2b840ea81db15be3d1c56e4b7d8742178c5be4bc185da0ee419a46bd87421af45beca4915c51af615a86bd15c12b9657282bf15c52b0e00e8036929b01bc5758c37003a045c75a813c8f131b7c4a684a3084100ee3d2803b0f1129be02e806507dd253609a806f01e203b40748039056a12542029045156a007401b86750d523fb409e8bc10226032a467c4431c1122161df90428dbf04d432e84b508861f9407881350cba12d420f894d0836110481e82b50bc62f146e3863d1f221b7c078894d01d200e424a812d1f82038c06f847d08c2003400a808f014e0ebc1938837110a2b045628ac30732221c19988ce910b03c40378a6f069a30641cc87b4906f20dc01d88848dbf03c4076806f007204d415a8bd317aa2f3c1da82d1057e2f345be821102321b7a6e3c1350cba12d42148dc69ec700349034dc78ae203cc2f48dc6978b179407881350cba12d42148f6294df29bc5e2520b825a037a904c4e523e9481e00a832694df045c53780c6a40b0a4c2c19088a407196425a49df80fa277a900c4bf0a8213aa8ffd0f90246042a8fec3c705f20d128fdc2271c7a36c213fc36904fd47e6232913785e6444a736c57f1cd9328e1c28464976f2edc6518c8581e203b460880c31909429675485b7226d260e0588477214906460198983032147de1d983d8a3eb00cc0c851f383360622320c5e70b1e190239dc73b0c8947c61e4838aa3df1e3421c878aa3db188c2c08e56a3d70a9c16f51e9806642628f3c659088e185a8f2c42f238e38528f1c2d5029d47860908dbca3bf162412251dd81f603828edc50f14b146a600f809301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0400180010042031c5af869b1cea3cac37c84ed0e922dac28d8b75241f0edc10f8e8ea3332da408f8b59023a48a28c6c6b301953a5e12880a5233129fe03a8036843308648c64a3789da28dc5b082230496091c147920f0b0e152c1418b66946f1acc27b8b75141f0f444eec22700d11ace5518a0f16c21acc0d58b728d671acc5b5806505e22772380c07915451ace51b86b316de0ed45078b610226049c5ae807d026604b45b48e95043639da359caa31d2e28dc3598701248d1ace5078b610436044c03280630d321a5c17386b50346069c5af8b6516ce29fc52e8db303c60ad45ae8b63054601d40b08fa70c7e1acc2768db116e938ee1cf8e3aa48701dc5515129877a2dd2507ca370266049c5078b5c9d2f04cc5b44a3782622d62507ce9716e62a8c03a8b6900ca25fc4be924316be06b45b28b67141e2dd49258b6b0a1e44a2507c06500ba018c2848a37049616bc799828f141d492e089821f077a04b474a8e76a4873a5c5b98eb382c63a4274bcaa300ea25fc4be8eb316ea49240d88b5f16ce058c795924304ce096c276851316d617741a9812d16b6261434d86970df219d474680370812000c3a4833516de0ee474b5237a46e2daa924caa303662d92759caa300ea3acc923c12d16b549160d68b5ea487018c28d8e22a483078c1234eb39d66490c5b583bd2481490e7599241076e0eec5b78b6d05f201941ae833ca483025c0898e769d672a8c10c821316c62d9476481b116bd31ee22e8eb318f548fe9108b68a47b084410f8b6516ea022c1e28f949313021c4c4523b856e1cb43518265050e2d645ad8e77198a023c9195239822e48e28b8c0a322e148e65ac811904e22da291bcdb916e147f65b691fd16d548d60f18244a46703a406f523182320844396522f842e3a3a916c3c50c9e128c248522b96ce09945b04e8d93263a32914cfc116b5489e03f83daa44b09945b35223879231ea910c25f16cd487e0d38aa2910b0e7c442521d84c22d9a90dc96d16d92e2e7998b628db31b6414545058a0a2e2a7dfc3611f7d3d9e1498045022120f62bd8579107927264e48f66998b01d409c47c58eb21f123c5c78b01621dd2660d21b19820844662521b841a085c6685065879e419237ec5e10df94196832851b002e0d1290cc0911ced485e2268a74a42b00cc1954e3980da38e2843c5df210d23ce01685e10bc623ca909c031018123ce17988f2948701e41ab8a42a4230f3c1a2520f9e663cac1034d0b805a342a649c2f306511bae23986ea96ff2dfc6728d1703462cea5bfcb7f035606945814b7f996a06c4589489b9b92226a578c1a503562c3a577caf1192606ac5774af1836206945784b2f824e055a588cb2f16222dfc9078b2f16222dfc5804b11965e06bc0d881a51621483e0d48afca41b0a4405e52078ac60eba8fac329236f005c8fa5133801e005c19450a580622e0e04c80be95c32e0c5704f5d888210826d1c2171ced32ce2c48da29903034c6404c5d8b9e176428f4bc99eba2f225c2cb8518ba03bc5ec4b878a563dba5bfc1ab036606c46594adf89e62d32556c0ef170d2aae5bf8ade95532aac8528aa903a62ab2852c1d503b22c0258fc0ed02752bfe20f832895572aac57f81db163d31862fb84c718c138762c28e1c8a4f14ec0c085271dcd413e2ba84790e71409610389870411404e90584649fdb189c61bc53b186d31be1498c6e92bf18844af4fd9840e020c02940af815e09527a0cf33204a15a26f2c5e11bc93b5e2f085e31386296a54dc9771dae2a6a76ec16320e13b5e1a68a909d6b11846df4e9f8af24292725c07900ee298a71fcf950a41383e1d28daa948700dc521867693c700cc4f18328909706040bd884a9bcb07cc0c54dc78bc2177c2a949658bbe0a144b24c6fa38644ca48fc57b18dd23ce1d2832a91430ea46d5489591e6228448f443d887610f2444c8951142222221ec43d11c5342e2f085e3133d33ee041811099e717ec140428d837a0a32676c18121a932f661990349913131c2ce8568990b178c6d14c7d8562032a63dc2ff08ba0e4a63bc5e3025f09e413e812f22e6032a63ac0c308c931be0c190a498d71774135852898c3167428f4c3996120d4467649d1801e274261bc181214930d62c384ea8ee3194c3b88dfe98670f448db4c3187a20f2454a4c2f8bee16742904c198bc240341d685871e512cbe60c8b2f1619306660c81a70346336a60cccbd035a342a5f4cbe919e60edc6764be9876a0ef467d4be58c7604325edc1631b3d2f5e312863c97a70fe42f68ed508563b725e7c0f1004601bc01e857d200d2f3604881171c7d2f2e0158e4a978b07a41224bc3a3120bcc0134bb787fa2f0a517c3d1138127265db89c9145d2ede0788a2e96f303c40758b78915b17344564b8987a216ba5bec22d039d2dee1e0834296932d246728d430342345a5a4cb49035e06946814b49999e06a465a4aed88ee1ce2572c6590886185a56fcadf16d52b6656c8b6095c32dc45eb80ed17d12b7e5f280ed17a52b665e580ed17b528be5c480eb16f527260778c60891b123429a853b1265123649c8531127d0bde29e8938818b067c133816c807700ec0628782827f007401e40c5827e2b7c09a865d091a107c25a83c3083a00c401c85e3016a0a444f0812d1c3e3c9406283a71dae0ba438b8a2f0b06) (ReplayFast.packedGroup 6 0x1e0ae8b6f16ca1acc00382e7076e2772173c68906c62d8c10a815d16de1c045b28a3705cd1a265b38b65142e4662003c00716c90d8e55181a31c0905765b286b31c6e2dcc10e83c11f2a2d84344898716c605841b1815d16ea28dc12281d11f4e1abc74d821924351a2671b8b73043a1a24765421d9c6e2dcc0038da3043a0d9c1f78689874e3a5210ecdb31c6e2dcc6d18007043a2db41b3900e843b2dac71b8da302ba2dd41de8007146e2a8c176821d00ea2d7434483350de63a6c1258245044207445b1816104311a26551834706a20fcc2588b70843b38dc6d1815d16ea08745b583bd14da092c122822103a246645b186890ab6058435f4db39dfa2d826d1cb6b16de0ed438080070d663e545b08da31d6a2d8c12580cf044a2dd45b491991b653ad635989869b47001c3598f9516c22dac6d189dd93ba2dd26d1c3b515461c040d18b5f16ce0b5c1628b5d16d204646d18b631b6748bc75f8ec2800f019c123806715463ad412581e903ea2d8c5af81a316c22d9c6d982c516ba001c5b44eb580ce092c74ac97f12fa29245b34a5994b22daa51bc4ed1c6e2dcc34d8a3716d538de551815512fe25f40d581b116c22d7c5b3816304ce38da729c16d033d38de12d8e8c9c0b2d945af8da3844249025c5c2131d1d1a6e1e689c6800f2d9c34d8b65044648e403a8265000e2d645b78b8b1b46016c74a4b8b81161acc1d88f948d37085c91c807502aa1acc0d981ad16ce2dcc5af923b02c60ec4019909923b62db41dc8b6a8d332dbc33dcb67000f099412f826704b62d640038b6882bb2a8c33d815c8d170bc47df467b96e60f144bf897d0116089c1b383ef16ce022c52e8a490b12091a1ddc15523190a8e35982a306e3089c1bc42a3954605765b281a706e22d820aac6b312fe25f400a869916d61a6c5ad80a7015205541d883bd07720ed45ba8b6d16de11841c9838b0abe1774326848f242244e20aac2a316c21a645b5815d16b21acc2128b7102aa1c0492183bb16de2d9403384a3044e08842458b7516c613dc7d38fe71ca5055634c8b6b02ba2d642128b7105462d8434d8b5b0cf6045c08f8b5d16d2129c5518155034e2d9476982cb1f750556253805f00ce1a1c6df82ab01ba055233dc15d1c0a2d62173ce371f4d0a8e75a822916c608c45ba8b8b04462d94921815d16b208bc5b4811f0d1619ec729868905ce019c35991ab16ba0adc08f84930c7e0a8a729c69b16b61a645b5845508c2394c5b651ab9d6a08a45b18b8b04462d94921815d16b208bc5b4811f0d1619ec1188b7500ce1a6c5ad869916d610945b884a7151236fc5b684551ca53ad60ae8b5907762e2c0478e77023e48fa544c3c91d6927162308da88d3727145448b7502ba2d6408d869916d62e2c04786b3044e47f434d806901162dbc1da8e768d372a2434d49c596ca27147a6d21f16c12a265448b6524863d32544d20f15113d3634c8b6b077a05745ac811b1c0b2e2c0478e7695131a645b583bd02ba2d6408d8b8b011e39dc1ddc6b3077527164e28229045e2d8c1438b68938b48a491089c516e6140c34c8b6b02ba03348d58b59002a0034009897f12fa10945b8825122ee09ec6c586151e9927165b480cd0d322dac0ae86b30a5627141188a8907620ed47028068a43b26cc3374a8982ba1a64066852b138a08c48fe84ed16b2046c5b58b8b0d661a2c37c83d100d238141a5833505da2db41438b630ac63bd24e2d1ab18ba147c2eb80aa8d6b029c054851c8d330f3400a833d15461ad45b0869916ca06cc8ed8b728d33004c35986990446487235acaa303560d845b9469982ba2d645c5808f002a48941138223044a08845ba8b6116d22d8c08f89c51d1e1c045b7833d06c62dcc2788fa70d6a1a64544522582ba2d645c5808f0d6601a4035808716ba045c73b521d8b622dd428d819e938b3afc4e28fa6a42308c45b08227249905760508b5b02ba48445b2920f844a2da4110920ea423487c9154a6d94da2d9a0aec15d243a2da20aec15d07a205749128b61014a028c4bf897d242214145b9924783562a8a908c15d01422d6c009921116da493c9235211802a05749088b6b23fa02845ad8b8b023a028c052924b0d1619ec00982ed248e1acc4bf897d0aaa0dec22a92510bba158490752518c9a124a927c563241d492e4bf897d24222dac92583b916d9493690f8b64a49716bc2d9855f249319342ee51fd8d6601ac3808069078a2dba0aec6b302ba0eee035870100d20f0c5b7415d96ea49241dd801513fe2dac9128b6109ee02845ad8b8b023a1a2435a8fa7032e2d8c0ae921f16be3b245b243bb877a0eec8fe52498bf602845ad80a50146004c4bf897d0bba131c923c1cf241f0a1c5b1451d8a2a14742ee4e0596de022c9244b8ba41e2dd47028b8b0d6625fc4be8251248e16742cf85190812124a923cb8b041648a6009819ea41f087c5b49221171538165c5820b0026073c5b18217247d1466289851897172d841078b650d66082c5c5821b16d201a410a8b63043a2dd40098df10482193c7024b8b96c2087434dc3d116e916c61db83bd16de16c45b5437196ca08c40d98b730a12388c9224007823e1c0434d83710cde19cc3788693018e001c9078b7520ca2dac1da8749245e13b45c543718e0225fc4be8993006e0d1c1a6835916d60dc45b9469b823e)) (q (ReplayFast.packedGroup 6 0x3f7429890d0a44b18d42ce91bd22724894034523582ee094a416c2931059001e1c28006a4670abc8de522d96de14a226cc53109b13c360668f0ca45740b4914c3110aa148960248f998c763e62910c72b1f0d487e2ce8a949e270a74789521b8a863fa2908c8fb0aea22d2786cf0d0575483e1e5838aa413067c799822303fd3ff62f48ffca40b168454a51fda0763dd222cc0d308b209527ebc1811fe53c4e0698f12845f285c1178fd6938700cc27489c28a5f14bc6b751f988e211e441051e597d62adc0d98bdea3c717646944f4b83023d2a8eec90308de24ba8edc2511ee93ad63c1890d0f81385675a8e14a3ab0d8427551b590e215cc43a51ab851e0a1210dc7d90ae61f8210bc21b042e340282ad05503fd1f4614986390c5e0c8456e479f8f3e1f428d4c7d30f4204dc3c14ef782ee3bda8ccc0eb230142be41188f1215e24e28c6c5cf0b8e17542ed90c0a2f317642e7852104d6194258fc115163d38162638e04a2e704548d45123826648b2876c29121d9252e2bb894a976f11ac5db4ced8a7633b2527c127149d41ae148906aa163175c8584ee180c6448a72dc1a71dc10dd61dc83748cf7170c33d42438116090a068ce5b01a128be3278a2e985f131c617516b8c464812716c16924112b0e0368ac296cf03ac8ea49438bfa250a4e0c10116cd14960948e2c879f188c31085c90ba216ac29283cf0c4a379c4e080269143021445041ef82ca07ba894c25122e5433e14791b49e9715cc7a550678be6419a858c40722f1198e31786628f5f1ee43d75097849e433a82bc47721613c0e4b68f03075d40fe2b3856d079e40fa815c0811b554086040902087cb11841f24e07805e381a58fc06f163d04fe0ea813ea01f0a4c8b54fe7805a0bcc1d283269fc304ac75242c185820b3431e4dcb845a158c6e54fd78b9a40aa33dc5cb0bb2174433d4fcf816e02d4804479fa12e1e7a375c1370dd53efe0cf8f2b098a13aa7d5c16516f93da6022808c9e9b271c1b64f358a8a3dc2791cdb7078601742484efda0661ba47914ef9833605d2778c5ed053a3c6c7e786449da3110c2104e718886032c04c80a50841276e32e82911ce2276a765c58919093b0e8cf82089d7717847eb4eb59df24602759c2af1f653ab6024837c9d5311d48f24e9b8a823dba74ac16909c2367a73ac93f0b1e251271bc3c507e53886242848700d138162ce8a950ade160c6cd4c7d8bf209e463e827c9b67131c26581ce911715b42b3822d0b651ee621a842f0f4d1ea644587a90f71368e20f8b7295ff00c457f4d93810e055a698c031083e37ac05f4d2984f609f41178e5299eb139c2a6461f8886187a26ac4b909a933360b68d78998b06047ab45b7896e16dc7b485689887468c0844b9997ee32545cc8c4319ea33e41cc8a9c86d70dac1f54cbf822e04ea5d8cb5909a237dc7d54ba7810e478a296c52d0bce3aa25c5c65705c60b845bacc330ca12dce018908d06512dc601c81d517412dbe17d833c9467017c51947bd8efe02c43de4b6d88ee415a5b5c0651de12da6086802902152d9e0408b658052014a33dc2fb068114e629485250b1a14ac6c945338ada081c1e58fb68a5f19ec29785390a6624ca297c52f12712d8e2c08fe096c3005c0e381cd045a1fba5adc18116b6095a5afc4cf11bd07860f084d695e32bc46948cff03462d5a578caf1163a06c465f4b5d8526042a5adcf5f09b101c62c481ff00e20eba5acc015002202e2551c3c91da11a263448bb11732074c5d34a898c6618ec17043e5825a0f92536c12d01c529661488110946f04b40734a178b9a176c13d49dd9af215a24edc65d052238824c3c58907dd25fe1e688e892fb022c6db490d88ee02c479a8418920b40b48fc48e98266124246fc385147d227604491e9075d1c0648688df11d11bce2c489048d7f17642e582788d670e9486c46af81364772351c07b17151a6614882e48d131a2469881d919b51a260ed81d5199919ee44e8ebb115116c60169098877716ac2d983cb0ad90a8e04181e71d9d05561c080078b022a52002c3a51e5100060008aa3000a2d84107821b042a068c5b28b6916c62d7c5b382c5246900160008aa30d6648845b48211247a1a645b24001800205545b5800700c200145b082a3076e0ecc5ba8b6d05f2491c4ed8b728547001c5518b6f0116069c5b24005800e2a8c0028b5f05462dbc04581ad16c90a8e0aa8b6b076e41945ba4155876a0ef45b782a316e900160b1800700be2a8c0cf800516ca06cc5b98fbd0a1244a45b54005800e017c359808b0b622dbc5ba83b50a362daa000c00116c24884002400187762d64003806b1546069c5b2808b010e2dbc5ae81170e5a19bc0aa80011ced0556003806b00c22a8c01b8357069a48da002cb69000a05545b04197894e2a220aac3bb16b2047c003806b0e5a3a3c3518e75032e0eec5ac811f000e2a8c0aa86b316de3ab40458b5d16ca261415b8b5b246633120cbcaa302aa25fc4be819716ca2d9c12d8267248a0d8e0b18e8c832f19ec551400587762d645b4811f000e01ac0308aa30356069c5b98b6501162dbc3968e8f1cee19bc75f8001000a00dc0cb834d09da2962173c34712d905762518db6800f001c7a68aa3000e06cc0ae8b72843b12ac544415d954606b47598b5e800f2d9471b8b73043a001c5b0850f0d35) (ReplayFast.packedGroup 6 0xa1439192d908523ad2391c44d0e460db241ac5f90a564bcc92b41c98a7614ac7f48585097e30d48168ea911ae20d415781c8964712fc7e382f121c920d629d852b1fd2161446b8633097e30d48168ea9237a07260e4852b0a7612fc61a902d106a17f422787af164606c4665530d9c460a02971c5f9257e19441188280a5bf14d449ec93d0aea2332772c30d1dc9217629f885c9b4319746d0510f8fc215dc3c850dda21e4374473510f88de443a754c53b1d524c6c754853b25be3aa429d84bf0bf614ac18a830d06424394592831b03364bbc9718ee4a5bf12fc2958623062a0c3498692dea6430eec736531f88ea22f241ac53f114a06f441a4ea98a7614fc3d683110f821f9c75487b2a63b027c8b0531b862a228a98cc05f1b554c5e0cf822304014c5629a88f908de2492989c5350fb9228e29f853511454c46122808ca61f1894971c39125c54c360cd8ee4a1cf0c8418690e725d10b2615f82c890f714fc43d4ee5897e0c84974472387e202247728f3d1dca1c8c1f84e37908e38da985c35306962b12976d2ed004d277679989dca613067c6bc8f80a60f1dfc09b87cea60b106c2ee52ff8bb24bfa981c5d926054bfe2e592fea6073ce427552ff84fa4bfc13d53018446031297fcbc923054bf66fb915a8f771f3421c87baa5f70c1444651d18af2474297cc47911654bde50b8e5297630f2463a4b6997622b7202ac1410522036c5b4805513c14bd60a082e2859f0b3c2b54c75880231d2408c46b1021445e02e9116a5e7132c978c19b227e36740ba52ef8bc6189420085dca5db19ac06852eba5ba0062974c5e31b1645da973cfb10bb947168e2876c845708ac6d952e5855e01a2971c02704be219a970c491025a119296fc5fb21ca0bc48d2524b8402492c10252dd8062108296dc13300d14b6632e848124b2120c94fc3e1253e01a296bc3d1206914ee29d87d8a5ab0c5c59252d388661f4a22cc46d08b14896912895ea5a310bc3dd4e7b84a639ec78d50d7815a435c7398c68a59f066c8d245a98b52169c0344ec19d820ae2301c29d0c05324e1898b2490fb0a9c03447ff8de600cc64947fd90fa1ff43ff52cd8712159a965c2932593013c086510ba216013c95752c78cba052c34c49db8296276a962c59f0b4201a27dcc59f1f720f1c54a529da53a2a5222dc1bd08b54b0e1028dcf24954b0678581cc8db7178c6d0445b86e60ff406986db08b54afe5c48650a57b15c470952bb9b16108243ec46d08f221f23fec46b0ff94ae68b8827690ff1d343658fdc8fdf16743f74801900211e4239887e9003200423887fc9503017c54047ef8fde0cf463052b78a1213fc63b52b580c201940a752b381de3cda958c02d1d054abe7188421080a3c7a545ca8b05c54ab632b82cb16e94aae1188b10a553089c1724f1f9e3e043a885ce31084210142018327221600b478f50ffa1fe1942953c0e713c14a9624191c2931b01a46eb898d22814a8e89c9140a54305dc85ac0ad216949661579258a217442c1935293870a4a4a85ace73216a49da948c293252116d62da8200a3ff3f048ff522d8bae176c9165101825644023bbc0b10eed4a7e0a684b480af020c02b51418caa450294ec96d0a514a6e2c48ddca5330ae40dd82351eed4a5e2c490949ebf3f747af9032a52b073c5be822b0ca146c626391b0a3db0a448f652938b02487a948c589009e081a702cc61185e36bc702528f898e16742b7528d908a1772945c5830c794a2618780bca0b3021c82c513f833644fa943c08b1f2945c68b880caa50b131c2c1856f1b36428270cc3f91c313a6632e82911d314a0e0d08958a5032c5c58481a1165549fe2c1856897f30d9c25a4bef8bc2161c7c84abd97f22af40d18bee9933111c7044c458346311264acae5088617342104aef95de325457d81a3193149f622a838aa4f7161c642527989722d6a93bc293009e49d62c48208a4e70a4c2c39088a243195489052718af23bb2937c41f22c149b6263859d210149ae0d68b18a21700c488542ad855a2e2a934c5670ada08b44a6518d84564632933cccf0c2a3362932c0a91d0d498e2f1915b083a381a5e4c4c502c613aa44fc89f17912e3e5c780ef01da2f9a5c7c00101d62e3a5c2c63502152dde2ad8d3c913f2e1407880eb16ed0bde17b853b0a7e227a17bc2f711512e4e0e98b92a4c30ca419285851fd1497e2ee918788ba0f248c3525d885e240a92dc39507191c2e1b9870a90b308e442c467f87660e641eb867f0081203e407881690bf0ff442f4dd59baa122a92bc62524ad496632a91bca4af177492ac409080e006235ac3390d6a00626eac4930caa1942407cb9108f222d2402c805101e2e446ea5253876e0f6a928ca5d00ce39d275cc09f1d71493e09384b4a40b4814445524d883a370a925c02b031d491e6c6892d08562402922c90d120130ee2fc85dc842b107c05e41c182c208540e04c2d92be11425c6cb8d022a046c61d4b8d971a30b2921c583099e07142b4524188ee02c48005073a0e6249a8fccd9b1c6609e2461d1f9101a11cc46151cd87964732055c409015548fe02e806507e5136625c818109b148f67ac8280a47702c43c1452f8a9e14ba91cc2451a7d39d604583f2929339d44a44ee99dd206e20f0c57b047205f40f040c39f62030c21052378af615e441d50d18302))) (q (q (ReplayFast.packedGroup 6 0x33be5858cf7069a33ba8fac03106512b7e2788adea0eb337c1a68ce09a5713a48fa4b77996a2e6c0ec8d0096432ddc0d38b2096ef34ac5bb8d449a3b347458b8349162934761a883571a352c6658c8d1d069a348a7fcc01f003a000257cc0d105c12a0e0458a82807700ec65248a391462be27b8cf71166e0d245994f7186a23fe26ecc31b07d52be659d8d6d069a357a579c5411ee122ae83a88aa93b30f5446948dd833631da43dc2270b5d1ade6ec907a83731adc0dc483995f62bcc57c446d91ba11b440b46c390f61b0a40cc47108d611e440c47eda49e27623f4c7e908f211ac3f647e98fd211b441c4f3b9e76208a929c40122f646661798464901311b42358808a25b49dc9488221218116ee8ca919904a9105e2dd84168fef11dc3fb48058c4e2012471c8e3225a11a4483518d8b9e2df48c68650a463017c0e74b358bfa1542590cb35167a156c59047f788d21fda42fc3f910bd45ee200917aa3d310bc3bc47a5886a1e928bece7320b349dc82c9290a2db48ec3e0513f8aea1eca83bc04500d120461fc9076900f2044403509f8efa427c3cd50e780fe494a09fc06d027d0bfe1e482fe9c3b0c2c70e4dfb8cba37ea862c41d26393f1e265913e949f02245274fbf802a45f2299c5330ad12276023889c9d8b088c7df4b71846a2dc263dc07b24610bfe17f8c7a9833020460c41938afe064a254c58309513b062c284ea98eb17349164bb198ea2ec41c64ea9815622c64588eea9c0b264c62fc031065524ae6eb810a924317744c9841d237123fe495846f11fd242647a846f1241236e48488da91cb10a425a924691c744b447148db91b623925c8c44d1add2de60a591a70136278256cc62d0bba456c93249158f9a11cc3be405580ba015245ec6330c6a080243dc469263d09360f9824c9037206c23c887a915f22f42ba8914900b2e44402847908da22ba408c467101120165c8881110092ab63128eba91b311e4411443388662472410c821102e11cc473482188de11dc410453b8a7622d423c881686730db419c832a91672b645bc8aad18bd21a686288b308d62362430c86908de2182405c80b25f22052665c8cb08ea23d2405c47708ea202a401c88108f2200a630cc751c6122ee2c48e12901b22ec406846b103922ee23c846d1179228e8b68b3706a6356a40dc81b08d6202a43dc46d1175217601691a6901f37ec4d391a68a7711dc23a880c815702ac29d8315101d204e186888c901f14ec75486210bf202ac45184bf0a56439a389c5e109ca4c1235ac2931d750e5e73689f70b460e2a138cf33262d07268ad80ba81573aa42fc86210a7617842fe852b03920e5c154880f04e202ac451847d1e7240ec8c18f750e261ad42608723850a44a2389c53b1d52072413880ab1146178431085f9101e11f479c83110caa3aec14987228d6b02ac45181c902ee14ec18892df1ead02ae295853b0bfa178475481c9072e0aa44078271097e0abc15884810d6a40ec2fc862101561c4c8ed925706223e8c391817710263d5c217921090271c8c7e347138a5612fc2c3903b00d21784591826b1326495c5348393227201241d746b58bf218843ae8189164a058c142812e84e34c4c29d8ea903920e5c40787130156204c66540ab8a56161c25f903b0bf218842f0921f18c230bc8f4896d0d6a09c4135915b062202ac70248138a7612fc29587132076203c75485f90bc2204c18891db24ae22c2409c53b0a561c4c25f903b101e3aa41cb82a9052e07240bb85f90c42178443d8b2310ba0c2c13583631d8a45dc92b915b026a02a45ae8812999714ac29d871320763aa41cb82af039e36340e481770c42332c760831123b6484444383f721153b0629d852b0e263aa41cb82a9101e0a5c0e481770bf218842f08b2310ba09ac7628ec114d208d47bb91a8999707240bb8f568e273aa46c6880f039205dc2fc86210a7617840c48dcf07ee332c98a871308224b6629a88f899970724407818902c614ec6a58de30eba3aa40bb85f90a5630bc872831121b6332a79ccd4b0eba06242058dce872f0e5c98945a78bf248f21cbc1c902ee3aa42fc86210a7617842fe852b097e0e5c32a848124b2120c23e865100d245c42ce880f25b23ce481d85a722920a1413d91db1f461c8c3d78fc6a293470c0a6828f05c93ce66a5875d081645da407c03303911c8e5c8880e872f14ec0e48ea90bf218842f085fd0a5600cc8a48723050a3ce481d8397110e3a34926c0a504f50e5e2fe844d1b1a0a140e481770a7614ac12891db164a47a443d83eb05e235947ab8d6b0e8a0e5c4404f3983123ce40cd82788e4714ac25f85f90c42178432b92d7206a493481d828f17164bc47ba91db1d2e33cc8328722a5e31784534825b16454b662fc8587249b352c3ae8189164a48960cd923ca29312fc2fc86210bc214ac1888b230616066c8bb81890032029450b929b05093f1e7ab87131d6b37b49084ccba1ba3d5a41ac02b005e04422d3c48124490726989852b0a7640b475485f90c4217842fe84bf1fd230d42b8863b0b0a072418c830722ee2c942d3829705524bc47ba925522b602a48868eb5085e45243cc880f0472369a2d3c53b0bc212fc0e483191d521884295830722ee2c947f485850c7618cc61a902d0bf217f432885a7106a102c92680a9014a44346798a1720ca) (ReplayFast.packedGroup 6 0x486c1b486230bc22f5c52486571b623d048b34abba4ca09fc183857f243632ec55d8657055240d41cb869921da049c8204abb898240b42bf85fd157532ee13f829124ca40b42bf921b06d214e426085e117ae015432b92f106323dd42d2d25501ba440a13fd26506320c1c816857f24360da429c84c104fe463c65d824700ba02f46ef8059164a13042bf85e10b4a004c06f8ae10f0516962d2925684ff4994816857f24360da4260827f00262774585427fa4ca0c64183827f164a40b42bf921b06d23dd499b82a9265509fe2bf86230bc2292413f45a58bf24be213fc27f24ca0c641838b250982188c2f08f650bf240d41cb85dd0b4a4d4a13fc57f0c46178413f82db05a618f213fd26504fe3dd402c902d06ce15fc90d8369011a4cdc81a85a51c414cde260857f25e109fe260857f243640b400989dd04fd4bc65858d9b256f06649355265a05a499429c85fd25e24a7e1f59362a4cb40b42fe92650aa217ec147853908a615fc31185e1149208240168a6904b62c2a932c57f0bc2188c5248b350bfa499229cd02d0a7213043118321061a15fc2f083150bfa4a7c95b4539a28e14e481685fd26724ade3118321061a2c942f0857f1f220c542a885fb256e4cda99cc53906420c3418a84c1205a15fc31185e10bfa4a7e2a8901585922c942fd92e9002648922d0c65d055240d496b84832292168a29cc57f0c4617847c8865d205a14e481a92d7090611f480a85a506d24a7a29cd3550afe188c2f0865d205a14e41b48bf905aa4da229cc57f0c4617846d0935500b2130481685fd237e154446b8deb0bf64ce48d885a10a12071c3d1856d1976412429c89c9105d4dce15485f917154d5632e902d0bfa4d5416882d326e62fe61b48bf8a6e740b42a892658bf649929aac57f0c461784260902d0bfa4d649aa8319060e3d945928397055217e424191711b360a027b2c57f0bfa40b49aa921b09822aee55d806724d6366c7b25355898215fc2a888d726aa167c2d08fb5038e15b279fc6570db5204e1908812909b436c4268f3f10754dc66d08dfb07860fbc1b38962915f484480e88ae898b161c2628de30096433a9b7c575128d3d962a88abb06d23e3458545b9816216e47b285fea43f120490f847d1f694db64618eeaa6d7161c2f08ddc807700ec5dc536999c62ce40d68d408ffb10d43fe536793921e0a9b2c4350f594d8e1ea8d6aa493188c1c28b6311be071400c925508ca029c9245361838a490c4fb859f07152cd659a902c90032004775535f825a01a2978c369089140562bf84c111ae37ac9aa85a5202a071c978535da05a17f499a535b9e6606642da5321838a12a2966c04500964b149665319a19e4c640e746038c062192932c57f205a113c9328b0b0a1246c2879c4c1205a15fc1b4824516163ccc4ee819926411e3e879878ea6b319745eb5357887640729aace6d1c56071c0338fb4a51b188c9464d09835634229a9d119038d4d0e2fc9342a6a3297423186f2a69f07142995131a26221329a6cde302ea495a9a4d3490bb94c8e99181cca69744e49978dbd09694d260ba8d8aa68f1674736534585624b929a1c2b101920a0294eccb7162a06845944877898e4a7242cc85910ed30be31084c70b3a30bc2859080a68315ac2d1c5a50b4601a2126c02b049915f645a857d10854cfe3108f0b25294cf632b82ab23794cee466857912654ce69328552a66f15fc71591b1062a25b299ac3150aa109fe13f8b0aa667019406f53318f2215f43d94ee19dc23b1a92fc5f70c42160c263925f243d4c6e98d891ca65f44e41d747c38f863d32996c2331cb935664748d58a65717e47ac827aa6530e5c17989f6a64f110c3b553259b3a38cc3285323838e37c403180670b4a375280ac011001e16942d181c7071615b25cfc5690ad613341c543d587aa1eb244acbaf1566069c5cf48839326405241ec83d11052116422889500314b3642292cd0031370637a9316903b0f44445460392063704301446d88da11dc234881ca23717dc29050cb8b02257a485d11b1215232e2bc8628914f432c6304883919615f442946698cd22b221b9c8a711060dcc449531f86160062444c05f11120b3a290c4c71d46366c290531da28e1f924a7c94f15654c6e2bd884ca62f493c0a784b4a62b42641d753138af61fd2343cfbb0d0d41ce6e0846f20e537064818dc111f52d86266889596c20e0a444c05f00c216ca21ec889087a22527eccfd904014c1e2c08a3f165a159a982c6590c3526de3d985790fb122e631189b688e711cc45c479da60e1e7297cc1c724d50e0e1c18a3ea5e70b744f05237a46e213c2be88c8a5bf1e442bd87d8a29707fc1048583218138d62a992de96432c847b94bbf9f1a39d25ded14b1add253e5de8bbe8743045408b83a11c6a253a96fc2f712c53fee25a808b1ee30f0c1f7489f913e2a9a55dcfb511152ae655c81a11575358600a8328916705d48208528913f227c0d188b2977b0d5c1a68bbc963b3dc47fd43d587aa1f4a455d2df162513ce019832689e322ac45243d587aa1eca277c4ef09e213cc6b044ef9a1e13bc68c4adf95be2c542778b1ca5e342644fb4ffb9aba3fec59c52df9a1e0d34689526b877615a2932c96d0a0e38aa65dc087235d2cb611681c6961732ec5968b0b034e336265dcd0924d632ea0e4c0310391)) (q (ReplayFast.packedGroup 6 0x15c02a8321061a0b040f3838f002621721c7c4c5003230d41fa85508583161c11f82070582154483f40558bfa00ec02b8215039a09fc05583eb1f1a01541c786f501063ca237acf7b0dea039c009800d002a2176228888c8deb464414889e1021e391405b80b51bc61bd2400c29105ae278408880b501cd01567c6805509211bd642e8b4880af073401d865d052209fc2f080570b0e3e4455684e3a1b2009c162886680af07347c684e30dea015a271c03b039a2a0c10a865d029612d414885e106422f5c741841f234d08562fe82150076161c46b827f219e012c19282f50bc245646f584e308a625ac74483eb07aa2d4467b81a31ad6096c69144e38b0e0a442f0814b1b424d6433186b3004e391c893421584fe436c055821505a343747754215839a17f401d8a830cba052c22784b48077073413f803b042a09046d582d10583161c1478207097e17ec2f08321061a2c9477a92ef21b219ac16042d1842a161c14781cd048236ac103823f04fe235c0e74269a42216e43c14215859200ec25f81cd04fe46441fa821510ce3b9210ac2c51f1a2f0c77240579ec2124a01dc1cd04fe17f401d8587051e090411f85511b56388201dc1cd04fe36742fe803b07d609fc86d80ab10021544932403b84fe3aa410a894321b6073402b80ab0bfa3e342a8803b0596021c0a28f9504ee2a4c929880d1b9900ee055803a842b3aa432e827f039a015c2fe82c505ae0b447c68a830aa22f0c25a87e9208602ac2fe85510bc20c8418682150836138c3c88b250bba09a40bd8b989d53073413f85fd0592161c147823f22b21544710d07f040d36c686d8e209b3b40d463bc227171114e62fc92be859309fc86d80ab04cf14ec77541cd84fe178413384bf0bf6073414885390b0e0804104804b16fa0c3477a8b2525de43641648d9d10ce31da6cec2db058e009c93d42c98bf64bbc29282c918ed149634a89570342256a164c5fb05922484679852516b92df62fd88d7064a0bc457ccef516fa14a229cc27f04ce14e4423c321061a17ec25f85e1164a4bbc86c91931b1114e613381cd0a72195c15492d7267a1a64876814100d114e613381cd0bf617842fe8539108e114c9b4484784fe07342f082670bf614e42fe8deb21b60a4425f80ab08a645844b5884702220b6c7548bd709ce2d5467e81ad1aa1211e2fd8f29005a211c1928a6905e2096c29445399bd60a4474c814b258e449c12c91611c8e04440168a68839b099c2fd84bf04fe17840e68587051e08041048dab005a14e41868b2525de3bd457c895f1bbd2be62fd8061108e0cf4294453991ae4c620e6c0ab04fe073486d936c839b099c29c865d039a09fc02c8d9d0c5e2be26cec4bf0bc23626139885d87ea3b9229cc26704fe17840e685390c5a09cc42e4905901a3baa42ec4bf07ea18b47724539897e1784186832110ba0afc169853890bb19742f0863d26b243648c945398cba0b94317901487eb093c77c42738bf60fd40e58d9d2582019c91641cd84fe02f446b8059039a14e2133c5fd10ba099c14882730b0e0824025890499773bd461a903b1d0a1afa482c30d0b0e0a442a8903b0fd2223432e845084e7099c42e829104fe178448286210cae0aa42fc9035257e18f49928231061a0c845928272920b09fc13385fd10ba24141f580ab169315442d5830d08a20d046c4874509e12416148865d1d324b1c12c826304be38cc2a887e904e718b42f0832109c64d22133c27f0bfa099c2c3828f1b620802133c27f04ce09cc15482df024e40d42fc86570c42178495f82310d7e4ae2139c27f21b6217413380ab0bfa15444b18273101a41743f342738bc21004482830d15260c8465d8b25151234a41398b4884cf09fc2fe855104ce195c15485f9206a4aac95f42678bfa154413f90db0156099c1f5880124cb11443c7ce1b0e89099e2fe855104fe02ac2f082670c7618bc27580590bae172c96086890f21099e05589430bfe1d34365827f04ce43ac3c742678bfa154432e885d0fd20c342718321164a4bbc1338b108fd3178427585d10c791e3e3f4878f1dd946fe86c802690bb217405585fd08a60fac2a883d51b0d45662a8802d09853d962a88c349c43250c6e64ddda2b23d6413b4db18aa240ec98c4cbba5fe13aa5fac55122da30a255dc14b16f24a9a42ec5e11bd62aec1488e9902964b1c893825904c64584723885d14d12aee46b827f1576161c147931904012aee13f80ab0bfa235c0e68059237e1544344844f0f1630a229cc5fd089e2e5c3c58c09158e06b45fa427f8a7209fc18a90fd04fe0c341908b25098215fc31185e1157617ec974819b19760b061608a4904f132ee55d86230bc209fc260830d06424ba48bb841b03362c2a55dd35d04fd14ce0bd90d484ff14e46c684c10afe499490d8319060e2c9413f828f157641ac65d8db1269e3dd44ee8533206a4d0c2d14533997609fc2bf828f09824994816921b157636c429981e703764d3c4ee83690156250c2ff916705ae37740568ada9bbb1d3436b908f021136c62bf84c1231e0a3c2f08aad1bba49ac0e281e71eea03749794cbb84fe0a3c932902d0afe486c1b482011e662c2a55dc27f051e499418c902d0afe486c1b486230bc23f647998b0b1492459a13fc57f0a72130455d918f048e377c55d902d24ca15fc7c6827f0522) (q (ReplayFast.packedGroup 6 0x14ca10ac23305c9033e1488bd6807700ec10a85fd019e0c841868b250bf612fc142886711ba3b92133c5e1097e0c8418682c90c464d8477240cf842a12fc138803b0b0e486c05585fd04ce0f840678293085e0fbc320827e87df13149088eea87c3161c90d921f08920a1444b929e84cf085425f82710b0e486c01d80ab07c2033c14987b904cd033e46b85fb1e2e00b45be83251fb2080417880450496033c0ce852887c30854138858724361ee401d85fd042a09c42c3921b1bd60a148b083ef07c20a4c2548f1f089e079c9b443ef842a09c42c3921b1bd6458446b803b0bfa0f8414984a9155a070c32f83ef00ca036c49543ef85264b340888f0504110f8610a82710b0e486c2fe844f042a17f4138803b050a161c90d8deb22c245b460842d185262ab2138c271062a085413885fd00760a141688245108d0b462fd84bf0c463b9412788dc85931894200917684e308541388543007617f40558245050a33946a185fd050a150c1644271807617f43dc8285048a113c9b44215842a0c541f785fd007609c405583e105a20a4c10a8881050a2e4223cc17b199d0b4610a831504e2363405586050e9a1c34138847905a10fbe1388d8c842b0f842fe82150c062134190830d0526161c2f08551207630b444642158bfa00ec1f082710cbe08542c382930aa21fa210ac2710156250c300874d166a0852138c4f9062a17f498e83e104e2188432a86b507de436c05586c308fa09c227cc27101560f8401d86210caa1ad42fe85fe84e309c418a83ef007602ac4a186010ea61d2c3a787331b2222944a187fd09f24dbc8e0891689f322bc2ba91c1112213e448948af9c2221d2452c5fd07de09c41f0860306423efc6f18f648c0700ec2fe80ab0bff1544122828519ca350c164c1ad167509c68a383e10c060a4c01d85fd109a0fbc18c8881186a378c61a85cb0b0e178414285ff04e232ec35f80c9059122062c38369050a338c59c81a31a2a09c69ad82708c070fbc01d80ab0c06436c4588eea8cff01cc33f484d8f7200ec05585fd1007113c40147fd91aa234444084f911991b0e3618eea87df0f8401d85fd205a0fbc2a885f9098240b431185e106d20d9c1838319050a11f48a08b25025e08a499443efa05a17f499a83ee8afb0f0c25a43efa28e0f8431183ef0afa12b435a457d807643cc59a43ef8bfa0f84816803b07de4c842be8369050a4c248b3457d9bd645842be43ef80760f842fe84c10afe43cc46b8deb089e4be48b0805f00ce3ca41f78cc3096915f614984c10afe0444724881d1c5514e62c691ce88f3189c6f6857c87c30f844268479062a43f223cc84d0a7211e41f080ab08fa0c543fe827e909b14e4055936d0a7211e4055847d120914e629c87b30aea1f82401c5510deb0a146b7447987c20c541f0853908f21bd405589431dda10d440146f5862a19063d28575086a229223cc3e1062a11e446a84790a7202ac302874b1b22234432088cc88f314e405586050e9a11e44a3904f105d11e64a1803b0a7202ac302874d0eae1bb43a987330dae1b2c37a904d08f220a440184f9104d1bd62ba88750b7620a22ffc285058114e69ae83e0885f14e485643e18f820f8405585fd085e42ac29cc47d100910be21784c5a38e18121f0c3e1128602ac01d86010eae1bb43a686d70d96240c43285bb102d0f8621783e10076250c05586010e9a1b5c4818865102e38548ca80eb21050f864a180ab0c021d34386853b1bd90e3e1fc8660859b0ff433042c99e5a0802134c62704d109fe2f48eec839b019c70b4043996e4a74583403b84fe00ec0e68291008612fc2a18319243617ec61a82c91c660fd418385e1164a2b647ba42c9860e17ec25f82910bc22c9456c92251ee90a360cd8280808700ec18a8042842b1d3c36590eb1099010e0e6803b00860a3416482c5042a36340e6804304fe0a3401d82c9058a085414882cd155a02ac1c742158b0e17844ed8da10ba20852164c27f039a010c14682a50b0e41ac148803b015617841008f3320fe0da49b88d8d16150a36021827f051a08fc16486570a710b2613f81cd0086161c1648d8d04fe010c0e685870592437405586050e9a1c34262438f8c0a1d3438690dd115e3baa164c2910bc236849ac91be851b07340218587052208042fe92c71e6611349238b0a8087073413f80ab071e0a94154804305960b34123808b0bfa23941464043871e0aa413f80ab12860b2413f90db055238cc15382a5052e073401d80ab0bc217f432e814b07c23a64472825f04b2098c7f88dcd116e3efc23d934d00d2010c046438f84fe0e3c6ce81cd04fe02ac2fe86f50bfa052c98e828d92860a442ff874d0dae36c43618fbf224e033445888fb051a210a458c4750f650e3e0e6829101564b1c1c7865705ca04d486e85fd248e18143aa872b093e1f4a42ecd8d21b622c21c7c1cd258e0e3a37ad24721ba436c77544c592863ad46e6438f84fe02ac4a182c98592497429991ee8593436c86e8dcc8583175c2e891e284cf099c90889830f05073601d8315228e00ec18a81cc842b0da461a41cd8592161c01d921b04fe02ac0e685e7127a099a0e6c53b04d2373202acc611c620bcc5d8403ba6ca09fc2f081cd007601543108657206a089c10a927b171212fc6c44057a2c2296202ac03b0522073413f85fd042a) (ReplayFast.packedGroup 6 0x31fe11c8790988b08e43d042fb85f627fa568cc7f084a30fc6228ad0968b37fc24185a2964f07d41224b05960a33ac6a381ad16892c165828b270362334271ed28f12da49b2582c1af03662c12712c0671c7934b60888d2d021d38866c980631e0935860068d609c2f3eec83d4e15844a37fa708c349165531fe94e8cd2976717d49824ae395c6320c1a68c7e955f2ecc557834d176937de7808d5c922f048c48b45658aca07fa6f9c3c50b6536fe2fc82a91bb936d622087c292271734489495187a225426cac0ab1b2936c62a0861898cf08e442749db8852276c9234b8f85263b0a5c0cb8f18ce2e3c5c08bd49b3b460c6bc8dfe9b1b36f41044d89a07600640c38e1c96930a3c8f582df1cb20a945a44d438642362a46ec625252d08be11788dc9a5b04846c94bb18bf218842f084df176133de2ef8cf699f749342ee4cf78c42194c6594ce3870a064a028c051001a00ac70e4cbd8bea196430c4b898bea2e2265dc6230afe3682658c29126e532462008c908ed302ac3b485ff11be0a5c6cd88ac98b7163462d907299231894638c5e30066437a637c1d91a59316e2608b62986f0c845924c2d8b0a3c92458c8b112ad2e66616819e904b2e644124c2da232394a608c30b063e2c925d8c32108360c348ba4b99816223d23b9c7731da923f641580b111f92e464968b8b88de24025c4c65920712df6024808c969301240344b3590da11bc4324ad99caa38947118f0704f52ab62ed824f04a24b7421092fb01712a5628191c8950717d42ef92f704ed2966009824f265527ce3b291fe93b3034c14549d5a2e237dc06549439f5e0e4249ec29104ee2a2416f8ef501ee0812495c6330c760ba248bcfc122050a9e14882a725e9244e2eb85db025d243e184831d111916f621585bc9153471481b45bd87f217bc2de4819925a276445445ff96c6237c6519117025a4102239c8190bfe1334239486b87020b3a431c86308de21aa124c2491b6a33ea3b7c6230edd2416311928a91cb066c72a42799d0a3bd413c48dd8566285a46cc04f052639cc45b810c91ab071494848d1a58a055240ec81d0acd233602782930b02416494892771ce604340e181c514ba026c7d483ae916327cc34a42e58b120a4432b8df3009e39cc4f0809b119a22c417248cd9b76193c5b148b781364582458c8af0ca204b4113837901ce11841d746b19122381a1b8c6b106e2275437948af8b9241b2452c099224d224600b906e91030954888828a90d3062c04b485d870a3182426c04d0651211e2ce911a907b4144493905711f514e67f185391ef120de1f08b628ffb00ec3fe87d8901f1d343ab86cb0dae1bb42dd480b8bfa4b4485748098caa120c2d18fb3100f120497247fd986e00ec4db47e98bd2366213fc0ab04fd1dbe26391768d8706ec8b146418cba0b1c5fc460388424b7441b45ff9032201a2d0c171231914b6128934287eb132c1fa44cd88ce202217fc5d705fd0e0e26683828a4f188c934449d8526442a245c65d101d116e9428a948867046c73c43ef8bda1272138c24f23b5025e01d82710c42195c05583ef0522116c2938433012e32140fc848b02824532245c271007602ac1f7903508b6089c2938433048214b42d092d70915025e13892d708b600ec05583ef0a4e10cc1209035044e17f41488657055214b42d080e9056a31bc65e812d0262113492380970a1233cc12891268b434b5c2418fa28a5b121c5074433a06a167411380ab0bfa091c2c58f7b010614b43108f3f206a167432b847d019e10cc22692470a122a7a293c271206a116c96b803b01560fbc2fe854b10f6149c65e86210b063cfc81a82270cae0aa496b80e9056a31bc2d0812d02621134923809798b6324465880971e222d52293c27108b640d411380ab07de091c7bd80830a4e14b655d8dde8a4f09c42fc82a9007602ac1f7829108b62e2c81a8227048e020c04581470c4211f452c810d01ba3ec48b085e3260217f42a5841f0f8643f48cd445b84e200ec05583ef0552195c87690350d32050482092d7258e168c034823108b607fc02580f71b7e40d4154865721da4b5c34c814100d208c42d18fbf0b4e176c8cc8b2488b70aa496380ab0c42162c79f885d08670aa432b8fbf019e171c2d3442f8222026c6dd43ef84e240d401d83ef186e31a42ce81810a5a4cea1f7c27107de00ec217881f136e10cc775442f88fa206c13f85a118d10fbe1f7803b246e30da1f7c3ef007648dc40f8f5702f6213a1f7c03b04e20fbc23e881b109e24d4464882308b6243a1f7c03b04e217f4154847d059229b42a5884f1e7605ec63842c98b3a4482138c0ab059209c461b857911a90b26138803b127509c6676803b119209c4238803b085d09c6138803b123909c61f78ee70e9a1b5c3658271007617f4164814b0cba0a3c12a80ad234e042c066828b052e4b1c0fc8c850ba63d7471a42c999da00ec1648c6909f3232482f847511e10b261f782710076160c83582c9047e1314434842e898b11ec8a943ef80760fbc676881f085d0fbe138803b098a178c45f8c69186e23242f188bf11b20fba262c4c522da149a262c03b101610be2f289b71dd90fbe2f28c691dd90f862c6876e85934b1c14b8ff084e300ec13882c9107a30da164c271007648dc0558ee70e9a1cbc8e94271807624ec01d884f0156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33dc39f477790420a4c06d868525911cfe4108293166a1cfc237828b125d1cfe149828b12051c9e478846f12390dc6359822706e11ace93b8fab1eed19ae0c5824519b516962f9861689e31ddc3d344b395e22bac5884355814e0c6c8b6858705ba17846ed8587186a3fa4053831b017a172c1aa8617085212cc3d6853711f2243441344b38b0e3fa45fb8ac9035a068c6058ec518010d56053831b017a0b742f0828518261ebc44780ab248a20b2185cea52082375216ec2dd06160c4425983a912d2258c3d6834b06aa259c81e896a896718942e885c90c42188c4b192ed06de379c1cf839312e225a41e5834b0a3e13c448842dd89d20b7431785870616255c25982090e7e19aa259c6231dea256c0f381a10d290b7631786250c46161c27482070e4e1acc33542218742254a090cc7b1379029e2f08293009e029c73992c90136048465982d1185a36ec0328bc28243029c73982932592026c090929106363aaa090c0a71ce60a4c964809b05ba029c73982932592026c0c392770b4a49dc1108293014e4b24739809b096618ac09081870bc24d4486044b38c56029c73982932592026c2f085cd0b960c7c2598e1d0c0e0c4418591770aa11d1602d86f28b4b3c9c07344b3814e39cc14992c901360b761858d04814f178405382dd0c461304090915b030e12cc7dd89491b1202d4185829311720c441cf84e9067a17d459484530cbe225c3a285f717790486185831f1a0a235400c40a786160a4c027810f02420b74259862309820c7c2f088b9030e029c32f92491e3e3a4c0548c3a89670b742f082931172188c0c3804f0b0e257c25984a91efa070c6eb40a78526013c08782dd0c46178426085a50152029c7c542dd86160b7402782930b0e178446883df09663b8c8c448d1809e161c1d782dd079223426c4c18720b1234614985870bc2199c2568bd685bb061c7dd894905ba0c2c1c988d12076121c6c9815724623dda4a4c6f301123922468c18709d241622d2c1871a0a416216ec1871f761a120c3c18709d2013c93b831b11b20a4c2c385e105aa3c648c5801322c2043a0c3c8d1009e161c81d90cf06160a4c6c481871ce6026c964418791a2178494d85870282061c7bb823f05aa0b7416b91c306e217242e889631222391430c83c70a3e25220c3c141028e013c1858d8916f2061c81d88d10bc24a6c2c3907f00ce39242d283929c931bcc18883f291a3178494d804f0526161c31184c11172392418d8c3511a2467c16a814702823ddc0e1806907023df46f98e2a9c930c7c1498e491ce64b2404d84e92522071498f4e498c46161c2f082d509d249da468c3110982188c02782930b0e1784185831b186a467c16a814702823ddc96288d123b2441a6d8c1770dda42d2440c881015a095436486cb1d5e1b9c94c82889103013c1498e73021e04d47864711826a2202145c29d009e1c4437386cb0dae0954842828a8e23460478d8135046a4b2493b80cd1ded0f761ee86f2882f1c4420b4cbb8bc232ea6a6c39f1b520fac4e883231ec63ea472749cd80ea2732691c31120853476274832299df348c6a681a716a1323628482311c452b365668b0a991711848f84c6787864b6a525c00f14952c6668e8b18929302ac4a44c5988aa1222297c897089214ba62bc835031121460c0817b10a1315614885e10c42195c4474c398be643ba60ec2530da61d5c8a849e793ce09525ddc5f31b612bae712887a95cf0a0c6584ad78d9646ea569c23911652ac63a689cf82ee3af24a7c5fb097e0c2c18d831f21ca47cc930494b9d8200ea459c17b0eb7252c3ad90ea90770d343c244dd98ce21c224eccef18720d5c1a48b0682eb10047248545107605d40a986e109390a362ed85cd051912762218405081a1eb47ac904509ba22cc4a7849d15660d24558494f95d60d24573449d929e0d2456b849d158d253e560849d15a522ce5a38b51084a2b5226ec4dd139e22cc4a783511775273e6458351191d22ce459835118aa127460d48b398b2127461144dd86ae0d344a78c8d18ae307424ed003139e26120bace490a8a391c20d8175093a09120bace490a8a391c20184dd1b160c9c73c8a4f1c92391c20184050802176c2eb88b31f7605d273cc1651eee062a0bad05902ea14240b58ea31f323c7a0bad06702ea08b40e58581240d22ce2a2883b0bb6175c2e985cd0cb2050c0a48ecb0316066c459483b880627b226ece471c92151420d831d0802127409a84dc8e6b06043ec44dd89ba1e82398cb0119a60d4466c44dd8a5648dc3ec818109ba1cd439886ed057a39e48e08239107539e611c88489c93173457281530836185c31a92ae9c8f106c20185cd0bae0c542a090e5080a176c2e985e30c2e18cc1b192009a931204241925900d134160c3818500312ca62fa82848f0b3fe401b477993921e144548778962b2ca46828b4b03522c52682c1b3034e347a594cd49165206ac68245198462031412d85189a8f0ee474744e189c240c2675c541186920fe0bd883e99a31b0c2db4c7f83462cca5e5c65d1bdd07f60158f09179607f46d64c4593a23a4229cc74d0e961c7c6c885388757141c1d549dd9e664adc4ee4be1817a2f8261ec5f909252b4688c8dce959f311463f8786959b2b4461e8acd03424a742128ace959b2c1c2128acc987b32dc0d681a71879) (ReplayFast.packedGroup 6 0x61c1eb8b1f072a0e641bfcc7305331e246884187804a344c1da806b092a12646ef8455030e0e641ce8d1108c231cc076811502721cb414c8da6830f01ac02e9007007e0dd40c3437181060c0644d804106d21eb2172cf55188d0b861ca82f3239909e602082738ce62b0a0f7c4551f69077e02080251a2601ac1eb83991736020c9138d02808300946898061068e010468a83491e02343a0c3cbfb028f0b646884041808201846dc4041915600960358a2b145a022c04280891a062e6c64b8b13003a061c68c8025035a00dc65a834703be0b6c72d91850082343c0a384e903de3a842a98d011a9a083468883b91e8901060c38d190116340c58980851736009472d801d00d600dc1a383aa804b061c68c8b130112325c0428b9b0116340c1e9806b0ce23a8413c81df05b609cc5fd8b1305b6345400e84a305c2343c1a980311a2e0dac1ca8025008232d40e881d509d2063468042e185b640f468a42db86b60d4468b868b1a1d077e0ef8d1505ab0d448eb8d0e84f3061c68c80851736022464b808b1a060b5413c42d981d203b4639809b20310b563388ea1162622146d485631a0204fc076846118e50a9e71c802503a2075465a8dcb1a0109e668882791a1e0d743d642798cde1bc40c38d190112325c0458d0307722f0463d84ed13d63432139c6750d5219c475080f1200e2f3c09d84710ecd077e08c91231a19061e0458d0304262c4c0428b9b003a022464b806b23ae343c1de81df1a2a0d4453f866f030e1cb20efd1d71a1e0ef40458d0304262c4c0428b9b0112325c035836503be3d1475087a3028f00cc00e8e5b09d2051c8db81d100822a641ca8bfb083e34720efc089192e061e08a811702fb31cc7e08c46828f0c9c57f8395200e2fea06dc7032051016e4d889af0c79015e06d890b00ae016c0c388fe80b7015c02d818703bd016e13c805a80af47740a3852b04e643742c0805700b6189c59a8727174a0a740be86e70dca1cbc36b8d9119a2135a139d0dd070a015c02d89f703762cd45d286e70dae458a0a3c273030e0a9c02d823921ba074467181471cf64772153c05b11fe09e614e917e83bf015c43141838dd240ca06dc18301562e4441090dd00b6074448581df0a56015c7f782450896036c0c382a716c2338c1c28313031623445af816b1621036e485852b21ba016c0e8853101b6338c39341df8a56437402d81d103be211c0c388da83bf437494980da8307060c06d84c121ba015c02d862702f643ac36786c11216237c0dd81df04722cd206dc0db030f015c02d8ad31669060e0c18727030e016a0c1c05b0c4e09e40c18ff284f3437402b805b10c2238c180929315a60b52139cb3500af015c86e414780b607440c0884b08de20fa02bc14704f202ac02b82e51dce1d3436582e0828f09e4055805700b617f41888147086e1b7c3024147828e242c16d805b03a21d7425f83110bc2189418f818922ee058c69590b0828f2084148890b0c4a37bc16d84bf062217842fd805700b6074413c85fd063e304492b8449112e0fd40cd82730ed20b64585405785b62084485933d090a121c03481471bea011c06e80568603246423788ec85cb3fb448442e1a1d6016a16dc2db04f23fb439342db904231548ee827900b60b6c49285350a650b6e410890b18aa477462d827908de4b64870427984f22e44410890b0c4a1784148865b111e437213cc2790e4d0b5648d846f11dd09e6410890b0522189413c8e57172109e65c890dd00b6060c2c080db037a09e414b89e884f309e411a828315110a9e491846f11ed09e602d81830eb5061e0c1862702833f5473740db91f611bc493405b91ba016c380873f1042437489881871fda238a02dd13121ba1cfc410805b028240d465880db0d65050602d88210e7e4374898804f0b12061c14882790b8a18c42e385bf054e036c7bb92771cb22e3c77a903102823e5a06dc04f0b120a44120823f05ae4b248cf80db0e8a0dfc81242a7809e162414882a705aa08fc8e1837f0e8a440a16ace5905c109e602d88210e7e189486e9131009e16240c3829117ae0b6c17285d70bb2172c8968dcf04f23ddc11f92f305aa1d1406e883511c20c02172c8210e7e44c486e8589009e18941488bd705b6016c1b8818711ba0b94033806506fe0f742978f030bf6450a172c8210e7e44c486e8589009e18941488bd705b6016c17284630bfd0b6e52482db171d17fe2c482910bfe4b245a480db238517fe312814105860b5448b893d2205118e2c4829117ae189402784632592043c16182db1eaa285a172d13121ba1cfc41082e50b9a176c20485ff24ee1ddc8e145ffa1ba44c441086250e7e3a340b2877723863dda172d15f0921016e410873f0c4a43748988589030e0a441c287a705ca1bcc48883c50bfe2f5c49688df1292016a2ffc5c50b8617fa4a4c1c520e1016e2c48385240a1bcc027927700b64bca496c5d90b96133c2b08e8d2521244602787a7070a18942c48b63248615ac2eb85d90b86172c0e18ca30e8a3a348a542e585ca4a6c0a381410b86168c5b148dda262437439f88dd12151cfe39f90dc91ab043c0dd908e8e7f1cfc46a8b8b0e7e24b446ad1311fda2352486c60515b641e46d8875691ab2084053872691a349548b280188eef121c3bb473f8e7e44c23d3c0dd0812328a39fc82121ba)) (q (ReplayFast.packedGroup 6 0x49c0968c47192e31cc0758cbe8007000c68781fd031a345206dc3c923e23edc1ca8b9b00e60f5a001cb130006027e8eb8d128007000c5cd801d01da0bc40fe8d15013e125406d8395073234441e38daf2146290c01083b71a3211fc962834481b707f468a8357158619dc38486750d5219c4750806d0202027c24a83d7076e0ecc68c8d1120920a9c6398d03163e036c64b400383fa345408080211c522d9445083a5072a344c68883b3162601e41ab82030e0e1c1433989951efe00dc65a80031d3a07b41bb889b0d162c82076c2f10202027c24a80210132026c6238c73023603b45cd8b651142344c0e389ec840704044508d1300422d940fe8d15013e125403c83570585071e1d28d1107660d1c1b08b131a2e01e416187030e5a082c13c8dc881db0264623809b18e6046c178809f092a00845158a2d13da0d1c1b0835d1626345c689806d1586071c33780ed192e049c1e6851100d234641058a1a83fb107c08080bc827712944e94101855a2e6c0808c9701f631cc08a8107005203a404f824d23ae2c4c6878495145628b403a813b0d4e19cc0fe8cb51efe06b41a88d031a2a080c80b41fd875228ac51681fc849b0ab45cd8101192e03ec639811501d2027c24a8d1300fa04ec3568709049a343c1da88ab07b5093658982ad1736040464b80fb18e6045404f849501d2344c03e813b0d5a1c243538673020e008451682e11efe32d44c890890586093444d836114990b0e1ca83a505860f5a170c2ad1736040404f8d1305c20d5c2528d14855b027c074849500722c4c1568c9705ca344c14c834705c222ac1ab863305e2345420f8f0323710b961728c73055a325c589809f0602128c68a430180da03a424a802123ae343c1a88ac30ce219d475086a90276046468683c31fc2284c09fcd01027e340a172c2ad192e2c4c00e806d0072027c07484950042033458f810d0d4e1a9431a86731d422b0c01f8347072a3dc4170c4b505b340f445542ad81d2027c07a8c7305ca12ac4d98d13162601b433c866f0d3e2b0c688834712da22aa0e3c11b003a01b41ac818715860e541cc866f0cee34440df870914a211547da83b107b5061e561806d148d027e04f81c706ca0d7468a8d0f030e10946234187830e429204fc18700622e0c623809f1a2a0ab42128d0e855b344c3e9809f1a2a126c64b8187079a1a143b59246853301f400e8ac30ce219d475086a9007e1a7c58f839506fd09b601086a3042234644fd8d0c8177345c1978b131d1619cc56180371736000c44d8b7f0e9213bc1138eee813f344c1368c97013e02ec0208c468177071c1af8d0f076a2c4c1b4807d068e061c08b844d12f20a642448455022e03a40c386a114a222dc639409f838e0d7c68783b506d200c464b807d068e061c01080bb20a6023c04f809918e62e3422689790912115415686a101b203b45cd8dab074a1192156cb13053319d4340820b15862e6c44d82799dde2dfa136c1c7068e00843638d13162601e4074810101ea2e6c639801d158619bc33881bf1d4200fc34f83951a2249bc020808f188e046c35e80d8838f071c0c387a91a29071e2258187830e343c17881c713d9077e1ab8b12830f107c68a81871a260d243d681c783be107c68a8361038d077e20f8d15030e344c01081df04da1f0c19d82790936325c09381571fa61a142fb82ac84f34b4c3ea426d82b21f0a0efc41f1a2a071e687818d884a3d6c6234187830e00841e183f0830f0c3c0108db682e3325c01086c6828f0d643d640db876e30cc68c4041813249ba010c0211625009608c81171a1a09b462340218082325c0128d1300c201740108c47022e061c68a849b084a343c178833d06c2051c33a86770d521c2480281711a22036c078827882e3009468983b303bd008601080a31eb10106030805f1da6340c02e8dbd17362c4c01085cf0bb601040128d13145628b4561866f0d7606341ca83991a220bcc645911318e615540e38f3701de2fec04e80310032381c0b88cb502be34020e3c02100be07440ed81d5196a34040b381c6828f2c4c0208ac301b72e6c041889a8043061c68a8b13028e2e6c0408c97004a344c24d80831a060104035805d145628b414c8d0f076a036c68c821321ce10945218703188e007c0108c7b0e5a2fec65a8d0d022a026413a8c731326381c22f86ae81b7009468982991a1e0ed40a38b9b030e34545898081192e020c68180db05b2343206dcc7b01b50b66030805d0c9e23a425a865d0c910a660a38b9b01060184178833d06c2226a0a3c29900c2017c0a38c971da6340c589818d808238e40e881db03aa32d46808033031a13a472d42c38766344214cc06100be051c64b8ed31a062c4c02080251a2601ac1ca839907360e7468882f3226e322c2aa8c73053234641db8213158619bc37d872d0b36166408e912e85330e540128d13073234441798c8b18e644dc8c38147192e28ac51682e11f3a157468085dd0c9a28ac51682871a1a0b0c9964147962600740c38d1500820094689849b14fe19c433a86771d421aa43848b1f18e6051c1ca83990531051e02080251a2601ac02e9007007e0f5c5fd83b3028d09e616c8bfa830f0dc4030805f207a343c0c38c971da60c020c3cb9b162600740128d13076a0104035813504f2023433e86a70dfe1c1c11a8ac30cde) (ReplayFast.packedGroup 6 0x27c4005c073001601ec5158a2d1226000c2108d15004a325c09180d917f600840a78fc11c1231cc232906323d2034c3db4073801600940b8400b804a325c03d812300163d4407180a5094e009464b8021018e055a005c07b001600347ac400b9a2a2c4c0018a2b145a02540058913176610843d7400b9a1e34541a880bb00f602940018bfb003e03a40128c97024603646888d0f05da22b40398b9b01ee02846398d13012601e401b866f05ea002c0ad80188177345400184210f5102560128c9700f6048c5158a2d012a02ec7e08913018f36fc8818488817702540128c9700f6048c01081568143145c1578aa080e7009464b807b024603646888d0f05da0ee4010807315860f0c37085170cde3e2422a864f0dde3dcc1bd409581d2009464b807b0246000c5158a2d095612b4065807306da244c00a8b9b150e306480683ad065501ee589807b188e343c0128c97084a345404a834712ea22aa04ac00317f6007c06c8d111a1e0ee404a8d1300f2164c01b40959a1e009464b80d91a221b8404a845507520dd45cd82730dfd027e2559168812b009404a8c9680f7311c03d8d13072a343c0128c97084a345404ac36514e101ee1ca80d91a22009464b8399173600b48108c7300f601e4589407b87a6000c5fd8b131156007c90e8036804b0364688802507720ecc04f8d0e804b025468c80251a2a01ec16d8b1280f7025468c80bb1a1a04640128d1500062fec0108b13003e01d453f81150ce219d410882171d421aa4681904100f603b45cd849b03ce269c689407b8232000c5fd80f1018e2a6403d813903a2340c15a8242812b02ec686811900062fec10f80a11736008c0378095022a2c4a04ac0251a2a0d1c5898351012902860128021145628b408d83470142344c1e189a711420ea406d411b8176343410f811900062fec589801f00ea04567348a7e81b70a4c4c38dad07d902ee58980bb004a345416a800317f6007c05d8a7f0cde1aec3398075026600841e18ea51a020a5c06c89fb142634647b98d03144a057c08a8eb08177009468a800317f6344c24d8b13003e290a050c1df1a2902564f88d0e804b40f401288ab017600840ae40258176000c5fd80211626007c03a80370ce23a8401283c309460fb41ca83a9038d00960018bfb1626007c03a80370cde1a4c01282a1188d00960638b9b005a344c81e8d0f01b234441dc82ed00062fec589801f00ea00dc33786f1066a17bc33b87090ce610a40108a2b145a04c406d8115004a04646398d0d014227ec13a8d19132613d400c815b001602544da83fe81b7036468883b900421cb4105826d00d2340c1e88d19144a340406d83d8818f000c5fd80f100e502ee1a380d91a2240f468782ed0772000c5fd802106ca0da46898b131a2e01f400f8037017619bc3788693066a13bc4fd8d0d023248bc6809041025a04c46398c470126031a075d2e10911037622a839281b70e5476f40d981b2000c5fd80db1736037403980f101de325c0cb8c7281c702847a840dd823a036206dc2f301b2000c5fd8021074a00b402980e91626007c075834706ca344c03c80370ce21a3c06e832b081a036a06ec3c901b203ac1b48021074a3ca481d85b1005a014c1798fb7071a037407140eb805a00841d280531e520bcc06c8a2d064a3f9c93d80eb1a260efc25783ec81d700841d2802d00a60bcc192840d00062fec589801f01d2036409f8d0f069a01e401b86710d1e036e0be80b281b303645cd83a501b5038e2c18293230e0f246398003004228ac5ae89051546049c25681c31a020a1c68689fb0c96440c5cf40dba30e0f2406d80d91736000c0108a2b1e5200b417991371b560a4c2108b5d120a0cac5518127095a3e042d1849081b703645cd83c91fd503660018bfb01b2325c078807301b6271463940db81b2325c0018bfb01e201cc0498115023603aa06ccd1500062fec58980e31a1e0d4456180db18e603bc06c810100e5036e23086e100e603a406d40e3824e2c4c0c68c7308c2087403980e901c5063617c800317f603bc17381ec81b71184536407380062fec0be8d1300062fec01180731a2a036c179818d1626061c5618f37072a19c40e8868f016610340fe81bf0066064419284e906d907f60018bfb0046344c0398d1501b606345898ac30ce21a3c059840d1e6e07440c38395214606fc019819109ca07f468181d51e8e34020fec57f004246ba0dfc1d1007200843d18ecf16ed06361a482e71a1d036e0398d151a26000c5fd80231a220e645898357030d01ce689800317f6008c58980731a220e6416c818680e72c4c2148d1300e6000c5fd8023007204fc68788ab1076061c3378671037e1a3c05981fd192e080c0018073007204fc687883b0cee1c241da82f3094e036c1f2818c84070e6c1ce84291ed907f6689800317f6008c0c3839d053212541f290bd16ce31ca0bec091012605f20f6c00317f6008c5618187072a36bc645818d88aa0364639413f86be25b208ec39f031903660018bfb01de024c3378671037e3a8406c800317f603bc010811d1a1a0f247c48edb027d06361df802109460fc208dc6a51cbe046a075c00317f603ac68a818d1625071e8038b9a831b000c5fd811513be344c8eb8da91a1e11541a891728237040406c407b80f62502080c4551b5103b60018bfb0262))) (q (q (ReplayFast.packedGroup 6 0x18bc642828f02a6129c02a412191461eb202ac13d137605dc31a863b0c5e321414792b502a6178c02a82c3084200cc2e685db080610141c98373075e37047ac83631a0a0c9c7ef8c7d052e0a140908fef0a563fcc79d8eb086e70a3c51142c38c6a18ec3178c85051e054c25586350c5e18ec642813d051e4ad402a89bb02a6493c16183150ea10b0e31d86350c5e32145ac8393075e42dc2728c3d0fa1015609e86350c7618bc64280551c620c6c3a8413d8c6a18ec3178c85051e28cc95a8153027a11fc76984a71b7a07fc7188a4b039d04f631a863b0c5e32141478153095604f2153cf2703fd06fe5948ae4827b0b0c31a863b0c5e321414792b51466054c09e8441262e021c0ff8ef5039e004c7ac81bf050a1e8a0dfc97b138e2b3209ec28f0c6a18ec3178c8505864ad451982a702a6199c1be87fd1e0206fc8d58443027a4c5c04381ff1dea2b320dfc63b0c6a18bc642828f06fa0dfc41681bf06e50dfe22193271b8106fe58e8443083e06fc416437386e6320444942c38c6a18ec3178c85051e28cc95a9154854f41848f0808720a904f60918f550279048618a8c68823b451c15387d9024210d43d69147061e047405585e924e21ec2090c57304fe04768a38429023a38c405680ab1ff9047609082c3023a11ac05587e90f61048616981208587048416182d3861e4d92161c11d08d61e940908315023a0afe23588c8823b0afc2f4811d0f910afe09087c7054f0c549b241218f6e11ac23488b5024217f496883110f5d04863df85e9023901e62fc8079020b0c0c649407987c60b0c241830f00f2111c7b5810522da0482082c63b08fa4a8c0828149055e2d141be412180f20a9c1618f6b05a60f8c31d84470626120431086550c72120c187847d174e053c519808117324d2c1be81210c9e0a54921818f077104863108dff0502157c8b8407987c61884161863905f618ec1878347092a12342a5837f22da309460f8c13076a0a1480d82bf05a6302c60b8beb072a2b2403c812086ff18e431d86210526368405042c389061954310837f0586257c865858913aa028415492e2858712041bf83bf09060f1c246854b14f20a1415482c303160f4e39a8a1e878f1954034848d0a9629e414282a9206a129c95443bf87c612042a58f4c86ff0c3c1f186550c42177c8f384471ed6422417d90cb249e16244ea83d30bba264c189837f02de0efc0c5848b078d0f4e31090890b12062c2ef83e30caa111c92790cb13aa0bec7b5830f08fa175c88c8d9d075a220c054810f077e0f1e956916d07710efe2c491df03162b321dec5610b5d0ee655e8ab9035a069c5f643b7a01225421d9c1ad19bd0ec61138e14873b360459b439b8a8e25e21ccc7750f0e04dc3c6437f8bbe151c84485dd06561604268437b8be644ea0fec4430bbe196445c8e4f080207f442e4377852624121bac21d25f5060e0c1910886e30a0c433435d88ee0d1605883358302095c5ad84170da10cbe2bc847119890c960188b59017242dc26f915a8603017c157880925c50be6223864285db1cd47ab42e78e6a094a16cc1550fdd061e2e282d8803b00740c342c18b960b02172c5e31f210b0e32e82c2813f022404f42e188d2298216dc4cb259d077e25f8cea825704ac74941558b3e055206ac2f9078e03543b140e58b820394316862f0c56462c62b81f31e4a04ac3128f21031e077c311919c84cf0c6c13342d98ba631d2160c5c305810b560198d2a858701748a442ad81620fec22c42a7888e1daa150c25302ee093214cc70d203909e683a8b02849318d412442758962385a139cee904a509b66078615184506e60c082391fb606e210ec21d088a1f92126c31b007508762f48429062a1f64700821d23a20c3c3d9421d88821f4a10bc9790ca6367412d825f04ca2f242bf92e2841715042d24203890637fc23e8481055e3e8a0fec0fd194504ee2f891e715ca25e42ef8621097e04ec4a78b231bd6096c44141f1897e3fa40f38f3882771dc42ce84bf24b217c48f38ae512f2195430b84830bbe1884675858716461464717922302764cba0f6c4f106661ef20f3c03309d5077e0f882dd1d75071e2f58fd0837f2abc57180ef1ffd065e6a28ce7035a2cf20c8c75d1e8e40ba0c6c18102f6214a0bec30925d505c623b85b882bf17b41fc842b1eda38643b3875f222a19b408c807d0e2a0edc10f9219084d04562f0859d267a17dc08a415d8bfa48ac01d415b815618020abc311007504fe1fd8538823b02ac6cc411b8c0a48843aa40298052026c07d80b8822b12fc310857f268e46c46188d9b129a3b1c8ea8c7481db0a4c02788d52521038e2ab80db853a365206cc3611c35031e016899e8177334c2128c3e8143062c050884f050a02ea050c0c70142060460e40c78156028205dc24509ba11e2050c24510b2062c4288285199d0256874892680e72fc460281ad157d00965888ccd004a01cc5ab81ad19fd01ce0d981af161d00966a98b3103623372010c63b0c662a2c495400b80be089c71f4003804a325c04a8395001600841ae8d1301b234441cc8b9b205600b4589834700062fec00f8079006e19c434780e9204231cc04980b30cee1c241d980731a2a10ac1ed4095962600841a3800317f6007c005835d1a2601e401b86770e1203648fb8d1080e700841af800a8043) (ReplayFast.packedGroup 6 0x1784229862115a20c7c0c4411585ce06442fe811502b61d344e7922a83230b9c1cb803b02ee02ac96b82a9206a0fd40c88473023a21ec963916d21a511ce22985f90c420b9c2f0803b03222b44991869883230b9c1fa82a925ae00ec2fc84530cae11cc95f8321032111ce81a82a904621d746a585c524790e5e22982e700763b843ae83970d1e11cc86d85608d1f114c173803b1dc217e432b82910eba0e5c154937321b61a3c173803b02ee053602b8f56828b05340a28aa3265d1a663ae83968533241c14c88e68d2f0f44328442f852210bc4f0468fa1fe40d415486570d323dec507808310011a264e787fc8d03212c129464d912213ca1b9d0bf06e50856113821488a7114c173c15b0e9a1b2c17345cf80ae09fa2e2c033164915de875811d0b8a1fac40887f0894b0fd42a844538b9e11f432680570bc217f4055803b253631542c284a5017a0c4422986811fd240b461487bd1de61e2c2f385771b991a0601d86798bfa0fd4278464d849a1004019936b0bc217e432641eb88021d746a581eb266645ea297cadf0a5d0d6660d8ac106b2307a1c7c5ef071d158605585608a5b0ac429685a68ce72aac5538ae10cdb0d443d6464d8c42437a302c8f102e2208a2e2c7f302e221021fac5c502b61d3436585fd0bee18141fa811d112e32ec1298177007623340bd883287eb056c3a686cb04a605ec302864b0bee193405383f508d2210a1fac6050c96056c3a686cb04a605dc2fb864d00ae1b5c2c284bf063e029c2f085fb10923044312847d24ae368442d83f50d8620c2326c64b02b61d3436582530c0a029c2fb870d02f637b4421464b82b61d343658649a46a00ea16ec2dd17dd18162fb815b0e9a1806365916d04a917fe7a7815a8bef056c3a686cb0541173e558815a8b8b056c3a686cb246a055a0adc5e902b5166618f803a87db45bc5e1410b82960a446d0810b2316315a0e4c5e103910e2e1e8864f11d1064e1c58543062212fc2f085fb060e0c6418a8b2510ce221c1f682db1af646947ba858d033a02a467d915b03263dbc8f389790c32056431a842900ae45bc1599157220242a43bc4193832602ac3f243ed832602ac2e2438b832602ac2cc87e48327150c2e781931abe0b6c1c583ec8327173c2a181932059173e1f685430b9d0fb61f685431af617161af854302b21f921f6c5c50bee055c2a182db1abe064c1c5c5430716359c1e58d2287170d1c2768bc10dee1a5c138854314f6221c7ba808f014a02a46288e65190d064e2a184bf16760b6c53d8311068e17842fd857f1f72079c183827122ee3dd492b80a922b60e2c1f68c871826064c7a481d125662ee22fbc5430b8a173e25f8a7b0bc217ec28d8271025d171625f8543062217ec6bd8fc70b8a0d7c6b745c58bc20474715831904e2495c6d745c18ba22f0c85980268b730c746c545b18d1234e408e87928b4b073401345a39e020194065459f89020c2a2cdc62305ba46fa23fc47f051116665dd86332401164e14182a90a71159694480788ac30474775455d80be01847d1407180e21ff22abc2a91ede0a0c2a285398be229646ce8ddc83b707540ed8cc683b314e40ec81db148114e650081d5140914d65d08b7103b2333a299c533034e06cc69345339a1235421a4c3490f5914be58d8b4b09ee2d5a288c181126d13c6914854a83d71d746a581ea89df318c12b44eb961a33e41a68cf089af0f0c9af44af829627840968aba895b013c8d344a588fa491a076c0ad01d9127631d83ad17ca044404d926e891702f42f18adc89131b5478d448588824bea23fc6dd0ee511e62848d7888c717f4050446180ce21aa22cc0ab123d1126152887c886f0fec0c7443585e242da216cb1d0f59109e9618200882f127458c81a103462c2c708804287ff3d4c10443fb802e160c26781c507d90fc68e1892a87db15a4907856c87b734ec6aa82b719390f6679e82e887af268c4d2863c878f1f7429887d8877f1e3c3d64393872627b21dac36113d90bee2ef86210be20bea1c9c3cd13fe15143b0438d817a3aac6a5903105ba32ca1bfc17b0302213a1b9c323065200b493a434f898e141c6d78566866310b43d64267a0623aaa0fec3a707d507ae1c6901282a305440f5828f0c6a18ec3178c8502a64ad47808267088628cc2f181fd024e3fbc2f88dbd265e0c920fec28f0c6a18ec3178c8502a64ad4780826708860544630869c82a3049c0f5828f0c6a18ec3178c8502a64ad4780826700aa28cc2f181511b7a02240438b89088618d431d862f190a0a3c2f183311b8207f420088a7069e4b742608013013a2ca492b43318c5e3fbc2f880310172004c8ad8fe50ac907ae14786350c7618bc6428153256a3c041338a331da2393c64a81271b7a05d40f5833105870c6c2a641eb851e18d4317863b190a4ad4780826702a63b445198373024e36f40ba85e302a2022464a844300aa175c2b3856d03d60b0c2a64373851e18d431d862f190a054c76885d70886393c02a8a331b8236a4450856702ea37ca161c055051e18d431d862f190a054c98b864d0102021c0ff81c50ac21f446a1842084cf0a3c1b98055050a0b0c1338550858718d431d862f190a0a3c95a831b05850dce14786350c7618bc64281530aa60a143d684ab11450d8e76d8b7485871a0c090413d863a4ba202ac6350c76)) (q (ReplayFast.packedGroup 6 0x6b45334211835a287a0dbc01d035606a44b041b58bbe178c98e4129a496062a08cc033003a178431c85e30c6e062c4488a9706560ea41ff401d823204a400e85e10bbe0bdc4bb4129803a04a431b81b51a163c0a0dac01d0bc2178c1914129803a371c00e87ad0bbe178c0948a9106a2113c54f41298bc600743d685df06b60d4c2278a8e8233371c00ec6390c62178c31b8119003a02f402d82d722da0f5a02dc08705f9007608c805b025203a42ef828512ca00744c78de5210e068c77f8002803b177c142852b068e17842f1836914ea1f9400e8f3725a205ec74f41298bbe178c16b81288233084402d823b01d214ac1a382350b7e171c2ef827f050a0ad4162828b13ca25545068119036a472c0ca801f050206dc4cd428b8bc21cd213fc5e10e6a282211dc6390bc637948cf421180b618c45fc85e30bbe1f9403880bd0bc2113492389ad1f2633b43e241b78c72178c7e088a480b7177c02d8f4304fe0842094c14b13b6485a02dc21104fe016c10885df068e0a1416280ab02b627e43a687530d961ae409481b704a904a62f08265019628f48188a1f034625da02dc5e304220d1c31c86310c6e3c9c11d827f015604a405e916d00b506de11a85bf0b8e272c1408e41032a06da094c15b0ea61ae43a686cb015627e479382c5046a16fc2e386390bc60a2c893812913960a040ca82551c8206da145c0ab0bc240c41e9427f815629e211dc06500c616fc2e382d70596262413d42118bbe1f920dac7e5036a056a0e1c9350b1e24ea0dfc1c3231e26620c8ceab1e3d05fe14e89968277150423e813a82f306fc30f417192da40fc263867a82bb1974168859b0d6904de149828a815f19a49858358812b025447d80af026e015c5c38345105104de2698071125220ac82d851116d902be03880af125223ec03888fd030213ba057c557012b23ec04a84d320a246d44938ad70e5210ac7c3409580ae3312038c071012a02bc269815d02b613c43a640af82ba02ac22c819102e205740ad87570dda01c402888650322239c09b82bb057a08443a987330e9a1b2c3a580ab0a6a02bc47d88f9097a08ec2f3825302fe0a6c3308179034213ec27e859105de39420c8c095102e02540ae815b0e9a1b2c05585350aee02540ad874b0e9a14d4365825302ee064425b838f104d05c608e817082bb09fc0ad874d0d9614d491a815c8a9337c46cd8fde8a6b0fd413f44f180ae1ce42b9883c88b301c40558095022909fe0ad874d0d9601c404a8fdd02af02ac08ac7bb0c09025604a811504fe029c22c8b61098201c40ad874d0d96015c2fc8621246a17840ad874d0e1a16640ab8b2520fa407a22cc15b0e9a1b2c875884284ff0454028827f10ca0f8c0ad87570dda1d343658253254209521f1c84308b223c213fc11502b61d3436b86cb00e2015c2ff817704fe0f8c98d80ed04a90f8e0288071022a17fc0bb90a7015a0f8c149804f1a5a49da08ac15b0e9a1b2c91a8071007626dc2e7409580e204540ad874d00ae0254239c0ab221e3baa04ac057012a1ce2236c15b0e9a1b2c231411582b61d34365811508c7029c324411580e2015c0ad874d04361ce2038c47d00e20454241846d08e618dc2e3855d100e0a4c23184830c42195435a85f90ca21a5c95f92e3045a21ec6e980ca88e7045431080710caa11b423184830d6a17e44ea8481022a01c423e84830aba195402885fd00d23acc1578231228911b6241865508fa48cc2408fa288c7120c23e855d101104560ad847d022a1b7c23144698dbe056a231c84308d2212208ac3e30c960f8c23e815b0e9a1b2c03885f904aa094c056817702ae0c7c3dc84630e721d34386811488c71784310880909822d840a48047164a4b9c08443e380a2118a038c65500a201c431082b907c60a546f743e382b61d3403883e30c4e202c989857b15ae210a1f1c15b08fa1d34236873885731a24134c74d02b501c60ad874d0d1209a42c1848308fa01442fe85f90c42202402f8049265e0bcc03885e107ea13049158b990e463412038c2691012014432a847d02b61d5c376874d0e1a02ac2fe82b9052e0b2403883e70caa12d42b2844e80e311f432a80ab00a209a440483e7009217e40ad874d0e1a1d5c37685830906017c99782f305720a5c32885630abe0b2403086211da608140388639006645c4592930c857317f415c813507c60aec3cc43e39bc20f8a15cc3e7096a10a41f182b9046a2df21f1c8650fee217c2084269823a014423e815b0e9e02ac2fe83e307ea09a4188880288a7113c37a42698bfa2014134874087c711f40ad874d0bfa0f8c63488050e710f8e1f184390ac90f8e1f184830caa01442fe847309e2018422944f18b1211f4756806888e717f432a83e300a2017c229c44f262d0f8e21c847d0bf229b424180ab0bfa128c1f183df07ce44e42a482af061634e221cc4810caa48cc2c4848308fa35240248667265d0aa61548592872f0f548668d3e85530aa47b7850920690aa614182a904ee45747ac424d974214d45c98ba880a30b9c9b58050832317f401d84f11869025604a843911d50456878901d11d501461738191072e014433c894a80a3114c173819118aa04541cb824d0bf2195c9928a6d015617f425f92d7055240d495f887b02ae017c2a88051089e16c21cbc2e703220c6c17381910bf2) (q (ReplayFast.packedGroup 6 0x17c422185e1088e1eb432c82cb0aee0a4c05e820306a915de31081870cb20b2c23e85f1088617842238ebb06ab0c8c0198d610b124c52101c4e903d907a62f88621090614720c3c47d0be2188432c81870762080c02e80610116020c2bb8447088616641f085891e0607a422c80bd1f3232242e1859f06aa130428e807a8b3f110c05e84470f5a153426180ae8b3315dc223820300c23c042bb84470f5a061c10184430106022c02e86210cb20c8c46b8deb24de077c35a9209019601ec0f6d16d015d01ee3d686151ffe09e403d81ed18fd15de0c382030116021c9014203830e12041d88069254a3c9a0f4c1e903ca11620c3c5f1040607fc0c3830b88fa120c2cf418780c2017402f847d1f460c2c1f486391fde080c0ff805f00ba01843b5863d030e2dec04485f10cb211f453686210c3e19cc3c141878be2196432585770ca2193c12f81870b3119462f886211bfe13fc284851d19e5192e12782590592073a185c63900be080c8a0830a8c7b18e4101927707ce0c2a31cc4a70406128c04644c3888645b2101c2030cb2130c0248483090201a431c92ab1d6518e630a8d49268a14e2261c203088e110c016832311ae161c0ef84c31b3a168630a87a28407120c240863900be352432c85a10be2120c240863906ee188435a8fef01b2171c1018231159918e66de8069010a480a2d0ce090cb2228420bc7ed09690c2e24186591fde0c2c3d6837b0a8e09fc20b8f591ce2035a20bc1ff1e661eb41b08acc86170d1c23e85f1090612040ff830b00be3c047f7876b0c42196420b8db30a3a18e42ce85090c9e168414046399bfe097c8504417868e12040ff8f011e66105a31bc109146e3ec47688d608c630aec85b461f864a44e425a410b8be245ac23e9323265103b6129825502ee03b200ec01d0215179e00e8b688bc7007497e438d803a0e32213c01d084d035600e80d486ef00741bb4325803a0c92012c01d004907c600e81f08a33007428c45e1803a2b422efc01d19f5177600e89428b9f007475b45c7803a27522e2c01d1ca5170e00e8b988b7f007435845b1803a1dba2cdc01d1209033e00e80ce8b33007499f4591803a30ba2bdc01d251915de00e925e8ae700747024565803a24822b1c01d1f5d158600e914a8a1700742854557803a22e229ac01d11c1149e00e8e968a4300746d0412f803a04ba28fc01d2581147600e91708a2300742934505803a495a27dc01d218113c600e8d2889df00745b744b9803a1472256c01d1d19127e00e8504890b00748bb4467803a4c0222cc01d12bd113600e8c6a87df007456540c5803a03121f0c01d19650f5e00e900c87a7007450343c1803a44a21c7c01d14d10d6e00e8f2486b300748ad4351803a425a1a2c01d204d0cde00e8a48862f00747c8416d803a05b217ec01d1e150bde00e8e8885df007476c42cb803a274a15dc01d13250ad600e8dce8537007431e428b803a177213fd13d0ac908f62338d972176127a11dcf03078243da114c01d1b42052c24e421f803a052c45f865d051e16242568cb3009e4b2c018918b031e3c5a109c01d117d08466f4926a841f17d430c4209861a30da0f0c447176507760bd8e7a83b30c5c24241b7815643520dad0c31195063621583ee828b00742fd876f22b602a408740f3a26a12e477e80f303c104a62a381198bea479a060c5fb01560f84290407f86da3d3419b832a8073490c14a401d831a04a401c8119028a06dc00e896f12b22574107807f0bc2062c0e884ed12ca0ad47d38ebf0d8a08f200ec637003a18e42f0818b2496003c10288912062177c72581b3034e28e451e8553068e28f427685e10bc6270c4799215146228d40278e2701821be40da899c836f063431b801d0c72178401c81450316492c0078205112240c409484ed0232177c2f18a6312c2289c72581b714ce154c1a38ed711e6485452f804f1c4e030437c89a1036b19dc7e5418d831a05940198a96831b00e40a2c145031a25540d389fc831b06b49414145803a258450281a3144d04a601c801d0bc2177c2a5848d12ee299c0d38a3c807300742f085df0072152c2468f3312ee299c108801d0bc218e431b8163025100e62f0818d028a062c01c837f12a900e613f818d03b205140da803883b304642f085df068e154c54d41b58bc2062c0da8509042106d63d685e10316170c2df851f06d206b40da8a1c831b00e413f850f031a25da0a2c27f003a17842e186390bbe18dc0a289770a12154c11d836912aa08244b9818111e624e42b3811c828b00e40a281ad047628420a2c03904fe0514284818d847608420a2c03909da046400e86390c6e08ec10488f3028a06b450c4145828a06b45104145842606b450a8a09006a097c1328a0d023e26e201cc27f09da046400e8a6714c62584287850914b629ac01c898b14a6097c1328a57137e087c08f8035053500e600e8a63047628141a685e10c7218c42ef85e30c6e00e410480a110a201c404b818d072a38e40ee81d920be08a402b814507b109fe11d801d04fe0a2c4b0429b91e6297a13fc1b3035e255411dc0330df9046613f823b0366046411d801d051706c4502427f847600744b08119035e255211dc27f051604641b3823a84ff09fc145c1190bc2177c14585530477287c00e823a851717842ef855312ed09fe1b389768477) (ReplayFast.packedGroup 6 0x188c78b918b021901164338291008a025c01380e501c23f9c0728291004e1894316862307fe08148488d9f1e3d039614882d703e6039408640e18c4a188c86c86250c460c3c0278f772122064204bc625058e10bc1628221027501160bb85d10c4218ac31686230522029c0c28045012e009c16382c504be3a1411086950cca08541dd8543079d025e312862321b1011602283eb12d2094c36987570506056c40c40458cba052c04b8bef05a212bc0ae804512a60e8407081f31d3204ac34a40e1812e2fbc2e88c3501c20626704861510cd038604b80a700761f9204bc0e1012e4b1c74c8641012e4b1c10980e1029628bc0c48f6903d211240a5865d05220cec1ec852283d3038404b814b258e087c1488db503d211ec06b8dbb224d07a60a580971ed21124963418987860fa4224413b8d2a0114095c9fb0cc9025e10f8213012e042e31284e2812f08fc120814b05220c5c0fc810d012e135c6fd409781c2090411f814b05220c5c0fc810d098a1f2c06681f51932087c10984290882025c48089450e16234a070c0e102160a0c14880e10296197409583d91c6a0b2c2a98b10825703840fc8e350a41042e74c886703f20c5a070c2910296043409680e10cba052c148835b16f2043470f91a71f42468c23d83f123864b1c13182a50b7e1582070c21f064502be2ea862323f2291203dc489232901662c48316804b10748fa40238a061434145400d804600940068f2900be01ea006c059004a00342238d31088637ac2538717021101ee0068025088e110c19188d700b2042c69884a70902120c070802308fa17c4310865900d201ec122808d005a0e3c09d81890be24afc6ce812b221a18ec2d0930280f72b9c02cc00d088e110c0128deb1eb234c4191903d094e0384011847d0cb202bc02f81e900b21d7403d405980b24c420f4c05f00b20c8c6988a0b011a091403dc5f10c423a6c2e1807b040625e2057c481090601a401180af052a4cf42c940af804a00342238443064640f407087ad08b2139c0f64025801a0384223844300461964057805f004a40f481181e9075e0abc8de87ad19ea07b20f4c025015e017c011847d0c42196473082ef168a0aac14a40258be20034057805f0616110c22384a70902120c011847d0c421964114849d048600b47db9341004a0ca48db93451a923acc2c682311bba18542594025815e017c32c800d090217c42418023076218849a28c111a923acc29c83010b1a18540f480cb014a38b40124243801a129c24e80af00be038423e880906f902be006844301c2111c2538481090611f42f8862100d202bc023849d075e0df41798199021218dc7498fb109820a2a0ccd1f524de13041ac40af833202bc00686150902038422387ad004636e40c581f18e6a09e2057c199001a110c05e80e1088e1eb4011818b207a02bc7c987350a7a13aa0f6c0bd03d906662c2819912f20c7c0068443004611f42f886210cb207c42e182030bc20622101d02d16224afc16282448333003481e8443017a0384223847d0be218842a084e909be07a42e1807a81df0d648b040e18946003203cc4df051500367f7800d002b0bc41da400d8ed63fbc24185f10c4206646ff80e10eca39c4065851d04ba003400a84df09fe0f4c03c832a81c3090c07781991bfe1dac7f7848301c23824011847d0be2188432c85fd092a12ac823814f1466105c03582030a1235e42e18f331496103414a845919ea0d1c1aa8b97155209fc21f43559fde3824011829508b2139c2b8852b05f33f5c42742038ed606646ff9047040503be0cc8dff0ed63fbc24180e10486411c0a48acd1bfe44ac28480ee848706646ff8fef01c23824011847d0be2196425a8bf9048636a43d68acf0e621cd410584df159a08c42738f330ada4afa101c0e1159906663b5825f04c203847048023030f091456640ef9b3a066403440e19fde26a4011c18704063fbc17c8023112203841b384f281c3080c07081870ed63fbc17c889101de11f401186e11bfe097c7b5854d1d22132c84042f984063fbc274818681c3061c1018fef09d2008c24182031fde061c070854d0b520f9c62240e184063fbc1b380238046080c0c380e1112203ba13fc6e30f0903be32c839281c3196410582f91c35008e0c382031fde38242f886210cb200cc2748891031e0ad40b481672406008c1a385cf24c60b2c0ba854c8047080c0c380331fde13a444892030c4217c40c7816302d240c424181d108fa19643d680ef0656498c73882cb09020d8c1aa80e1004633bc13f8ad5086f10945a3427f84fe2e740d38bac84ff09fc0d38d1b084a312213fcc07256631e2011c203030e3fbc2748033031e059c44887ad01de0cac31081690be2498c32c82cb240612041b1847d086e17740b181d1004609fa1aac293255d09fe24a827f1ff2225433f8d2084ff2acc5638577169d03be0c382031fde13a4310865907c209fa011c203030e00cc7f784e91122480c0c7816702d240c424181d108fa1f2c2f886210cb217f424a832b086e17742069263059612041b1835501d2038421f87190cea008c6c787848047166401180d31549008e07780230cfe2ba22ccc0d3156915de011867e86ab39c423e8187040610dc32c87ad06f6063c0b38055060226343c142038946111c10184811e01080e0c3862108fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9202cc1c31265014620087ca800f056c3a686cb05ce001c23180c0803b0a4c02788cd20e2160c2679243038a06fc1dd40078572014418880070bfa154400e8051205a05dc3d6853f1839014602c807105720c3c0ad810b00a202ac3d587550e5624744118f8710e102ae02c801d00e217f4028800702b6120c3a6854b0d96202402f80e3061e44e43d68e1b050a228a02cc0db02b61d3402c8689003a03042c1862305ca042c00385fd061e1eb42a787ab1c3602ac0858333126502ae05585fd18c9016606d801d0182056c3a686cb0156188c085825302ee1ff402c811481b7036c0ad811d0e9a1b2c0858255237620940c887f881b7056c3a686cb0156042c003810d032221bc12981770ffa001c2fe830f0f5a153c70d8333232d030623487908143215411c8872800f0fd400e84c70c4617f42fd80070bb603b406080510592167432a847d089a45e4050858301ca0d3a060c2b901560fd400e84c70216030441b893a8183007400380ed01b604143d6862300b209442ed85fb07ea03040278293119a16fc78f40c187ea056c06080ed003a188c06d80590236047608588f510ca203c40a411b815610ec09540db87ea042c00e80ed018216040ad874d0d96188c2fe80a10a4217fc12a883f016216b2060c0ed003a0c3c003824f04a2176c0be87ad07ea055431185fd0aa6030402c82851e02128c45140c18bfa0fd41878553003a056c3a686cb0182036a076c00704a2093c0ad874d0d960fd400e84c70bfa0ae42c080ed0d024c1c0508845070a01443e580db027e0c741f140ed803a0ae40038251049e176c1fa85fd01ca03b408d845102f9046e055810b0bfa10f430285fd0aa6007431183e10cbe00742c080ab0c4617f42288d6f16aa096c19b853281db176c18183130b6103961fa801d0bfa01c4187811c81b7042c8758852800f0fd406d80070bfa21a4050400781ca0c3c038801d01b6131c2fd86230516056c3a58d9107ea042c181813b098e3a8c0039119081602942a440e5803a036c1fa810b0bfa02842a98051018224ea06dc01d098e17ec311828b07ea17f406d8155023603b400e80e501b6188c02c80ab07ea17f4092855308a504ae0858604824b01c431180590216131c2fd828b06060c4c09287cb081604ac49d88231e2621c2095c4c70c460a4c0278144824b049409540ed87ea042c96882d301b703b406d83f50216055c96840ed81560fd4085862702ae01c40768cca81b7036c0abc01d098e17ec311828b080a4bbc1fd84ad0ff9036e1fa80e5003a131c2fd862305160fdc0ad874d02ae160c0ad874d0dae131c311810b062e057493f858d01b621c20aec317021606ec8b1887082af01c41fa810b0e1a104447a40e581ca0ae209dc58d1fc624ea072c01d098e17ec311828b07ea17f40aa80e502370c3c277811b0b7104762a982d88237154c16d40e5898e17ec311828b07ee056c3aa872b0e9a1c7c08587bb01ca0a4c15d811b0f960a646e1823c8237188c15d8155098e04941c2812b027639d41b940e58216055a00ec15b0e9a1b2c00e82a105cd00760ad874d0c020b9c00e8057023a11b4239403b80c20fb200ec2e705720c4400e811b05ce0ae42c285fd07ea154408e803b063602ac6a5894b0ba21484229401d8bfa02ac173811b07ea056c15c85510e9a1b2c2c2811d00760c6c70e817704ae02b400e845280770ae4173831b01ca00ec08d826921ea20bc576890282370ae401d82e701ca029c18d811d1206260c41740e38c920b9a01dc0ab1dce1d3436582550236038c0ae82e722da0c6c01d411b81c602ac887905e8077189c173803b0a7607ac0db40e385ce038c16e811a836f00ec0bb880d1ead038e0ae81b703da02ac773874d0dae1b2c8dd882901c61fea0f6c2e702ba02ac77387570dda1d3436b86cb03d906de173815d01563b9c3ab86ed0e9a1b5c36581b703db07b415085bb10c907b61508816836f17940558eed1dce1d3457688290ff6420c06d8dfd081e15643a1415d85ce046c173831105ce029c0ae87cb06361eb40558ee70e9a1c3436590eb26ae210a0aec15d06220b9a0aec2e702ba17f425282e70b0a189405585fd023a114c5e58521241a0b9c05585fd07ea113c5fa415d85ce0c6c173811b807605dc0db410d821624ea076c10b09f1038e071916281cb01c408d810d01da014431085fd01420a4c0f68655257a11f43e586210caa0f840ad874f0e96042c0ae91c11a92231c46280e483db042c48e411b821a03b4085891d00e204342fe8051014204740ad874d0c4202ac32a847d02360c3c2c48e130aa6120423e81ed0872120c32a80691d66089c118858d03ea3e642518ff483eb07ec25941ed80c201241f38f988237042c634881b0e7104362fb807081db01c42fb810d00a2042c438811b01da04740ad874d01561ce44868c6881db056c3a686d70d96042c23880ed1191046e0858823023a02ac08d8051021621c2086c0510bfa02840ad874f0bf201c40f6803b21b6324408641ed863601c20f4c62305ee16c20c8c0ab2015057602e855c8277162442683ae82570c4c2824125838a2d7a086ca3b0f95033e06787ca821721fc0ad40e58bd20b32070c1251db6363204bc2090e250116022862d0522025c1008f150a49025e022829101c2260404b40e1809e188c08540978c5a) (ReplayFast.packedGroup 6 0xba4112824701062782022c07103f20a4432d804504d227821a7d26f022107e6038865b05220b8c1748225019a0a5c4338353048e0d540fc834e86ab4254038435380e2196c14882e305d2033414b8083069f044405686d8869b07ac606434b80e2196c02283e0819f01c470484290042196c20c901d019e45b21a3cabf0402303219dc03124c108260f887d8804301c414180711c121114433841b1ede008403885f50a9a082403c42f79cfe0bdc3ee42a9855201c219cc111093a4ac219bc15323522f82120c24100e10cce03885f30a822c8a194cd250402347a0c3c0710316061a153c735200102ee0388e09048a2b3c39a80bb24cd097612e825b053301c40c3ce09030d0a3618a83ea842301c430b85f3077d038603886590886003407081512406030c1088221054a04c414c831b054e16e4146831f9f1e01c2153c07106363b44525907100e23b4418e80b9013a292c18d8443001a233c0a89203073e19640618221054a18bc31d82a715ca01547c742a780e2228403185cb0be620740e782a6844301c402881c306363532108c07101c2110c32c800d119e054406192030c5e18ec19088a114de2a04028822d06f2057430192dd149602e4260820b06b208440bc92090c1a1e8a070c0710886233c32c859b0442161c18d8ebb061a22bc09f81c515ca0c8401384e914664ad4070422180e2110c4678659063e0ca42e98ed10c06292c1108d9f1e310ca60388ae50cb2233c006844311760c941168321256a1a0c92781d4864301c432c800d240629bc152431f80e2196422185cd0b9222ec3014317804e0f248c4430b85de2a8a181c051186203aa17cc4e9077d0bde0f58d8485df018c705429982660a92147c3f90bda19820bfc29d0c5205fc36986dd0e21075e7e181d71cf502a605481d284ff05247b3426b8c763a1a0a2c587028a47f4717423b885640720afc15f0031038e53e869718b100860c485410a8a382432d88cf0c2a00841b5923f252e2efc0c580e305be0854028826b0f45038e1b586b7074e1b6a010c02105de382436380151c1215142a086150312196c36d85710a56038c94b818b047609fc14c8b0284ff05ec17c423b831608ea071ce090a8a1504467861513a241c411d854507a9008670486150cb6107c010829104fd008670482ef0a8a150430a88cf004218ec147902301c6143c6dc8f0305ed0086704841b05de15142a081890c2a233c32d85f305c6395c135802111763d8c00a8e550bb20e2c226427f84fe044217bcf8d072d09ae135802285df233c15491168457018402e8a7c8313062443386210a8a028c4b685a51e01028e30a896b0ba215042a285f312ce0d244b48d4d004e097c766852880ab16242a085450a5617cc94b82e7093e0a2c0118635052621dc25b90710146185421080ad01320154140822b05ee07fc11082ee860319b465342f78a8a02b430a82930c6a150429585f31e4e089430f82ee85eb20e457b834915e90bbe10d825516b61b4c48a8628814717cc31a861b083e028c13e42e786120c7494b85890a8215142f9829b2112184430782e708420bbc00c809d2062142c01187a324a210b2177c01305fa0ad41a292911f590b9e2c4829b0c2216e420285db0be623920fbd24b02c622f2051c6350be6186c20d86350be6186c7e0829306120a3c22181530a8218bc18e835120e2006405180230f4607dc9b3423b8e6a3382110c3a9082d080e11d83ea83f708840fd8203166d08861108b3a85cb1f6425d87e085bb444c0e142d9958a30940fd8c1a85af07b458042d185a2356c169c1ed16650b461a482cd8cda2cda164cae1154e07b45c0413b86120c3c0be8b25068a066c8c988b101aa04ea163c17b1ead0b162fc82b9964a0a2a155c3cb24f90a962be81d482bb01440e1815d20850a8628487a283b3004c0ec8f62850b304c70d8c0d03f62afa131c28504c645b214cc20119bd0a1605680710522052c8d3865d050609fe433826884f307ac678426985d20a6c04181f90041051e0a38ca7195e07ec57b4147828e08041018afa828f2bd40a38caa84c7233c03842438ca644ac95f806314f9090618a852b0be62c8c723831b061a0c8410488870b624c3a060caa903f6030211fc30506120faa113c735213e23043cf4007844e001c0fa8227062a123211ec3151bb1089e29587dd044e07d4187836516d63fbc28b422d80a21082113c227062a14ac08c848c844f14ac1138229919e05e2113c1f5000d08861008d6c843f049c53e4215878629f2109ccb70cda2c2a01bc347006d080e1a587ac84030d343d641fb86a61eb20fac5370f5907c629e87ac83db0d5c3d641eb86661eb20edc4310f59075622a849283a7115420541c588aa0e42073c45501cd070e23287ca837f0e143e541b7870e1f2a0c8c45d0f95057e1c487ca82bb11ec3e5415b890e1f2a0abc45f0f95055620387ca828b10243e5413f8c4a1f2a005c063001504ee2e485c0825708b41de4125801a2cba08ec58108c1042e215810a8077188401d402585ea009208dc4850b890456237815e821b09442ef410b88de22a2060c0c102162e8c0e98baa8217076c6374105993a185465440ed8c42036a072c78109b61df2071c18b03e21eb206dc2b520e103066638b9503aa334a055c50f0f4501fe19c807e800f001c49f4071800e)) (q (ReplayFast.packedGroup 6 0x91460384dd031606045f9400b8042002c61282450245002e6128123004201c407f80f90ca6002c919913d0be6064c1b182eb17ce053c1498110829f00848d440f9804201c407f800b227a053a025c29307c2044414d804b1d05002e61280f9180e002c1e34119823201c20c9c021184a389409140f981f230920a7cc2505de445c125812381f2301a07fc07101fe30941368123183619b4562413989d2278a091ce1b004203fc6128ac50a1e2ff47808e250237069c60340ff81fe03e460380211c4a3c0207fc52b05b103e60d98ac4801700840058e251e020b62005c02100e203e425f85f3184a26ac00d8315062209147128587186a002c18381e71d922b1460181ab17fa097c08d8c15028a02a41438bd481f300845628c25048a161c76281ab17f9016e010805a81ef01c429591e703e103c60108686816713a42b98da5031502960158fcd1a4900ae0d28fc8803f42dc116401b80e2007c00d8ce10056151c39a409182de2772015cd6d003633840d88b368037006c00f81931dba01c400f85451ada000c0d58b36803701c4052801f00560e6c7e0801a805702947e08071003e02cc6b685470037313c03885f5112240c40bb80a5019a007c5398ad90bb62c941f7801b00562cdc6078eb1176a01b4048811f1e6200da059c071014a007c539852b0e7a17d430e81fd1f820f1c62c844505820c440a282710515029664180f1003e02cc07b80a51a7e03e417780710042094400985f5033e09f4498915c81f301c400f8545032635b481881af19c1029601080710bea09445398f271e5a355c13d810d22ba0a1c05282231a6636cc2e240f180e2007c4bc83690ed502ce00f80f718b201c4010801f01ee17d40fe80b3194203c48d440b38042007c07b8d2f0166355a07bc1e100e103c60388293224e2d7422280fb0c3902ce3f38093853a01d601087a0803f007c6b580751c3601c400f8d6b14e617cc0ac8c390c3607f431a8b370cda356c178850f00060e744f1803305ce0c9a03ac2cd1ab500fe1d683d6803f00fc00f814e807f112c00fc0710042098c70d8d5b088610341268c0f085207ec307860b166e007c03a8fbb02a641a407481eb0f9e00fc641809301661a3434980f1130a313a078c02102a641a47dd8a73024626248ff851d1a7e0a4c71681ad19c100fe0748135081a29cc7e080f720c203e46278bb500d60a6c048857101663a9c34884710cfa00fa03ac0710042098c70d8d5b0886328403a80e903d61e7203ac24d04c6386c6ad826900ea2d740fe407580e2098c70d8d5b194209a4126840d166e03c403a8c0f003e07ec3078a731f8203fc627829b09ce024408b83391fce02cc69f8d630d22351c3538237027103c66508075181e007c5da80f104d204247e08c4f01222f3405989f50d2211c433e803d179e0b1a134c1eb0efd07ee1318e1b03f5098e13189f103f707ec6ad426380e2008420d85f3088609342148a730a8207f406d8b3719c20e740d68181000634fc3cd87cd1e4e388471282230dd601a47b3877c849b107c0388263211a09342f986190cb2112a126c3410499098e5398246849b29cc6ad81fb048f49bc6d180710c16137c1ac41f9976601c20a7c07103fa07e4607814f176507f60108acf247107e603880bd211a196453986b5037b0f8462f414f80e20084223865914e607f469f82451e4e06f40fc808707c2053a0fec021159e29cc59b81b3035a35b46708d1d00e219641f0916c837b008403880ad089609140de81f980e219644b4916d0d6a0c8a0e4c071089606f673984c282e705cc0ff417999fa2c343368cf082bb01c409f83e1190a1ad4028822d088a3b4430c864d02ba012c74183271622096c15d415d80420a4c0888d2d20d2158207dc07100a2057414980fb0c66181c0de881309d23c3c0bc41bd80a20574149813f016e036c0bc82fd121e4bec446909d086a1534264830315f105e601082ef0b6903ee038805102ba0a4c09f80b5016e1ad42cd8c8507c205e497d830505ba03ec2fa80211f82014409f83ef05fa05b40ff8aad1e5e0a020bcc07100a204fc67a90c90be60d14075861b04b60eda0aec02100e20a4c09f80510cb2110c939916b02f242241f0815d01f603d49018bf91ff62a0467a90b70be622442b0414b80424ad409381d481e714c407940cf824e01c401092b51466003432c81d5037e4d2a057c34900850116010916d066d00860388283008a00848b68071037a0fe47048429004202bc02b8412815f01c40228021017a052c70484291932033c06c8347015e09b20dec0210f81052e0388af30fb201c4010804522da02f45798f350302278c5f840af815e01c470484b1008a1ada067c0450042098c05e8284815f01c470484a300e20fac0fe839f075248fc15480450bea3dbc1b89297078639d416f80af15e6137c608888b051638cc54680ce815f0b7c02280211ac244cc06f8df1015d033e0228021015e13a426f824d039227243fa40af808a00846b0913324261aac4e4824d0fe9011603881f91ede17d401080450296015c09a82910cb6033c8f6834b0fc21e4489a81bd0fb202bc6f740cf80e2008402b80cf0a8e08964db82ec819f01c401087c100ae382421483d51d4e12842b887290e1a033a0fcc04502961f4a041c5710ad2443a022c071008a07e4148865b05c6) (q (ReplayFast.packedGroup 6 0x353a060c11f03ea030442a40a5803600240368111000200f40f1908d1a620e3419d406d80120004036801b12d20292077cb7309be03ba052c1e3042201641db854d006233d426f82690206122a036c00d03c6006c4b481af03e63d6c02c924f218a27c41a8802b00da008c1408a29159901b601881af0bb2027412d895121322a144eb402f84162dca015c4e907dd002e0048001003607a4035800b077e00ac0f882410fb100ae5a98d870cda27c46be400b803607040f4806b12d2002c5a98d870cda35f4178834123ea00c40e081e924c212fc1ac8eaa801725a40fa81f10fba1f6425f80ee801300240008227014a3d6c56a821d03421a6c58b8969043a002c091802f00562c243a8806d023d068621b8b50814b089c0008009162e25a4005801b04ce02f48468b09014a06840f48b2b037a047a03bc39100ed089e000800900162f6c39a8b0880e3090c03840218042089a02ac05500e10b9e1738070820b041403842f585ea01c20c4c18900e1028e05180708077008401d401d80420072006c00d00e10ec61d88070825304a403840a1804202821e9c021082d00e60108038841f083c0384229845201c20e6c02103990f3e0109068878f0084696420b841601c217dc2fb00e10dee1bd807084eb008413a439980420e62124c0210491085e10b807083bf077c03843bd9a9a01c20bac071004205d2092c071004204921dbc02116510eb601084dc8753008488f43a18042385a1cec0211c410bae01082ea873700843354397804238921c9ccf700e10e460108ace871f0084793422f804208ba1c5cb8900e10e2661c8070870f36740384385804245f21beccbd00e10de65dd807086eb00844f94373950601c21b8c02123fd0db6010931686d7008484f4363804239721adc02125690d5e010915686ab116c0384353a4ce01c21a5d27300e10d160108f2c867339c40384337804228ca181c02123f50bf60108bc485db480403842e995ca01c2171d16b00e10b7e0108a4e85b31dac03842cda3ce01c2163c02109510b06010916e8567457403842a99ed601c214ac021229d0a468958070850b190c0384283804243e213ec021223909b6833807084d34224038426380423c1212bc97900e109367f78070849700847dd42458042297211bc97b00e108660108e0c841b37fc038415982b201c20fec021052907ee223807083e7185c03841e98c2201c20f3c65300e1078e32c807083c3183403841c18c1201c20d9c5f500e106be2f98070835b17c403841ab804221920d4c02105650696010824a82a700840a9419380421e5a0b4c0210f35059e010887482c7008443941618a8201c2091c54500e1047e01082448237151c03841118c2a01c207fc61d00e103e630d8070816700843c3408f804221b203fc02110f101be307807080d7184c038403d888601c2005c0710a8e00f40358969001501ae010807116a62c240d78b2b04460914175903b03be482201ec0710a8e00f40528b08807b01c40108547007a0914017403d92d201c40598547011e00be5a98b1703522caa004c001001200f4035802f00de01fc047875101670c5405e408f804207cc00d82931652023c86283ee811f0c540388021164e4224710919e80ff029465c81ab19f101b601080311c4a3d340368375083a0d42036c07100420db4178806d0cb200c403f8e2111b101be0108245005d01b603880211c4a1d82017c02f00d6341c01e81ab1a9d01ae01e802f0012000400d806b00da006c000803d005e01ac12f819b00de01c431d86350e8e486c4bd80bd01fa403c39a8c6d19d20a1c664406f807a0004017806b0036002412d80710042088c1758245033617d401890c5057600640f48887097240c47d291df1e2d01ae6a780090362002c66b403d80e200bc000801b0a8e151401e806b17b601bc03bc73519ad01be004806da18a119a035d0c500e2006c2a3860d00120fbc39a8cb8807b01c40d1854504ae1b3c38d87dd09b200f202cd20300e100f603885470fb100be0d38001005e00f4038831500362f6c6cf8169112200240d98d250c1a498a01ec071005e01dc00081b3035a33e465c85451e663324106830500e2006c30684450012107496e816d006e0d841328479013631045f4843318d900de0b68018805f000444c8071000200c40178077046a002400d81b3035a33e465c860d0a8a0d8423c825f1e66096c5f48ce919820aec13280191882023c08f8e76805f0004038801b001206cc0058d250c1a18447f2854707de059c0598eb880172f6c272830700e2058c01780190bea0d62000c07101fe002c2a3805920e22b1402c816317fa046c038802100b203e40e880ff0016151c00d86110c1a3c9c71281f3000201ac1b1903117ce01bc5628ff9006e19c4750803d01d2037c5c0406b958a016407c81f3000203fc7fc806d006e008403880ff0016151c02c88910a8a47ec6138f2b17fa03e40f18c0302c207cc0008e2503a219bc33886bb1d42070410c8e810aaa496c6104059804201c407f800b01f22fcc0e885450036184430689ab0222301c712805906c60ec4175824b158a00047fc806b03462ff401b84670ce23a8401e8fb1170101666038181004201c407f800b0a8a47ec61380f90a8e01642c18f4117fa068c562411197e606b456240f9804201c407f800b0a8e) (ReplayFast.packedGroup 6 0x1fc0d980f90c5607e416c82ef01b901fe0d980ff023601fc16c806500ce03e431581cd0b8e0dca03fc067036603e431981f90016047c03f82cf023a0dbc045407f85b207340d980f90c6603fc00580bf079622b435f85108017002c1e881b3000e03fc1b0800b05b207340d980f900160e5c03380ff000e046c31a862b0c6607e403f88ad0d7e109c27d856706de0e04045400b83f206cc03f82d911d23772003c1f9000e0e5c4be801b01123c04005407f80fe03941c783971f3d039603f8169036603e431a863301fe07e407281f682d306cc07f81f91e660a8c091800680ff06cc0fc80f901fe01fc319863502d23ccc091850f000e0e3c1cb928705a105a61038205071e0e5c11192871e563ef400d8123001504160f1800681cb046c00340a582f6215a045c2d91df60b6403f8007020a022c07280a51ad20f2424884250262314a0b2c3c12209039616c807f011605940038105003605a407282d913de327c17783c901bb23a406e849082d3041416c807f093624bc04789250bda108c15b84f50e75059669e83c9092204c42128c4a81170b640458efb003504160918158811701fc16c808b093602ac64e408b81163274072c2d90157092c342408b811e0b6409a821907b5001e05580070036022c1df400780fe2dec1f587a90636001c2a68d5f0cda2cea055c07f05b202ac791801a815706bc07c863502b20e24433800b015e02aa06fc3b31a7502be4488033064e03940c5407f80fe0e2405780de81cb0b9c4f140dfa30a3b749b440af80fe0564091839712fa006c044c0891bed01fe16c911705de02940d28d7101ca34d4057807f020a359406f855b128d02be16c911705de06940528d7101ca34d46a080af047204146b281650ab6215c0d980f9117a388c8c2416581ca037a082c2d9222e0f241858d5881bf15ac2b786330b9603e2057c2d9222e0bbc0d280a514ee35c406f801b18b2058c04780af0b1e35bc0b38105032609f408d832f02d104160df85810ad60396799918481bf0b6488b82ef0a2e319c06ec13106e502462d580911af102fe16c8f3308f208c40d9816f077618cc07c40af8a5606cc07f40a585de3932045c08901b20b4c6ae40898692080459c408386ae09da02fc585096a493c1b6831715463064997405987620692024c0170026074c0c883ae808f012402381ed06922cfa024cb411ae619b46bb4047968608046ba400f829e01b2005c1ed06922cca004c00b00120efc042808b001e40ec4e883a707fe18d418f400f80160024126806100be16cc1df801705820cfc02e80130196003c89989d1077a001c1d3888905ed003e00b800f03662c940f982810c662f22004c00f0026020c05f800b0a9a0164004805d01961ea4023808b010a0fac1ca804907222ebc6268c9b153a3022024c18503fe05ac58540478012003c0098083011202fc02e800b0a9a18840f38cf511ae011c06f829b03fa012416487828113445c02cc0830012016446b4083801e005c59281b300120174009808303c6003419c82c1054a0c5c1408051006d020e00582c3001e005c59281b3002627446f1822b027e1594116408186420faa02cc3e700b1011e0538047023e0232005c19b001e005c592805d0026002c0658cf280170204009800f201206bc00b8b2503360184136800b1d9a0a2c14b833d010a022c0b0800900ba44cc0128c4300a21474566817702ca0b0471e8eb101a60392040c00f002e2c940058161002640240d7800900c20174899805903120a2c53e805080db14ac17a81ed0402041201dc06100ba017c83b8a648073047c3d1400b80c2005c19e82da8013005c030833d011200241df82db0013022400580810076021c030805f00da00242d9803900ae44cc27384e9001e004c6f188d7002e06cc592828b07ee074c1d781bf02a61ea405381cb172e210c0418bd0807301b4005806100be022400491330b66139c00780131bc6235c040803b002e078c6f78149075e029401c80dc814b005c007819103660ae2004c00b00c2017405281490011029600580610d0901b6040803b00d9002e040803b049a002c036c16122660d4401281748017093416c800d0102022401d813500c2017402f80170026003c2a68de309d2139c162815307ee4314005802f94fa08b2010c211015e2c2a005c00f002e2c9400681e7035a015c46b80a7075e0dbc00590fb04be4afc0df84570e421c9438786ed0fa608ec0d583910579002e1b7800d00ae06ec0e58ff7037e083414b84570e4a1b74144400983aa292c11640018012006c000802f014a0684036800b04160edc0f9852b083a25a41a8822700420eac24f809d006242640be83d101d649b46348fd70fb1084667780430cda4a02010c01b000200244b481a1005e0edc036800b014a07cc20e822706a200c410581bd0612084401091a11f9e054a113c25b0045084628092e8804300bc052800100120684036800b041606648d084c71f9e00820dec631086a176412d91a0805f0024036844b000200240d0800b005d0686000801b00120edc00580a503e625a40778107820e15320cccaf7060232b2083c1f30183431401884df061a0ae2052c06d000200247c2406d803600241db800112d2078c0368111007a02f484680a5068234c45b990c5033237bc1c680a7020e047c28f80c10722)))) (q (q (ReplayFast.packedGroup 6 0x1641d882eb001a0e7408f811100de0114225803b03ce18841f0829301ae0d3a034c00d073a047c0f38621218a012c01cd16d00722fac55b81b117b10166001811100de0114006844b00760d9431081b31622097c12d800f0522083415d90c50462055c0c8815b00b201a40418153011a2df4016832a81070a4c1414059800601bc0888b1104be0834118800d008a112c00790c505220d9402b8063050601a431d837f1f36037201dc00d06220c6401d8b11042e003c0ef82ed218a055c1358062807740b400681e70366047c1ce80590b0e40ec0a2800f252a2bbc01d814e808b000c0378111001a079c310841b083e003c022407f800600340f3862104be0116588811f073a012c022406f8c4206cc037841b012e036a039c00d073a0ec4175810880df0034225806507ee015c0bb842921161f02032c0330c4206cc15a818f09ca0c1c162406382a602f400583990f164792022c14f15dd0106001825f20ca083201cc00d029d008e00681e701c5006e00181110366025c816400f8006188412f85190419002e03a916d03a202f411c800b02a6047c0a78bde8017003403a87830f8205ec92081d70fcd001e05e83b91f263d2c77940038006095c0058369000d002e003800304ae002c5d8800e8017001c001800b001f0034225400b8006003400583090111002e00380030c42106c03f8351036603b412b800b00320b14592832700aa140c01c400b8006003418e80888007008c001800b07160df400381fb03c6219c020854d00c601cc54a8045072e01bc03283df0036003c581916d07c20dfa039cfc11ea2032c1c7808b015a0e2c0424045808201140418072810b2d748b640838082002c1c5800703f6278c0058041000602b41c58065070a45b2039c38f011501961c5800703f60c8a022c063000e002c0fd837d0082153400180ad071601940ce8045023e098c0e4832280df001c0fd838b13c501160208003015a002c034804504fe022a032d1a104ee08cc0d44063800e002c0fd837d0082153443381b30a1e1404283806304da22443d1838f068a0592031c1b300ca07340b240418016078c43380030716010435a916c8083002c1be84e709d201040f18379023e1e8c04889dd1cfe065a022c00b00060e2c8b6404189be0df2011c00b06fa078c433802306f2137c00981b30782460c0864023800e07ec1c58d608007001c0058023000607ec6d14003800e07ec1be854d071604e45f8837d000e07ec55f807303460e5c1c780030a1e4a1c1a3801a8047008c005838b06fa001c0fd81e306f2219c35a80bd01b20d1c251801a8047002c1be800703f6078c022802306f2219c1238040808b134c07c4041823e0df400381fb180a03641a680a080470df400381fb023e0eb452a82471809003e10080de8017001c005821d001d002e011804102c212fc005886700de0392011c73504a61b246c887e701263b52007c0230089002e02081b3001e002c13b91c9035208cc4bf852880170104031812300160224020819b00c6048c00583090a06219c09e40638046054c43381b3000e018c00580ff041232941b5841b0302036c6724063804604ba007c0230082001c031800f023a01be032923f1e020482007c1530246143c91f800e80c7018c1b18276804708644338041010a020c0378023247e02740728503041e18d41ba40238366041403280c900461afc2d185288047001c2258867036609bc27781210836008a082c867013a03942818515024103960d9851c813b06cc072406f8082020c10c808510ce001c04e806f02c203e41f08089064503e608f808a813b06cc13d8277033a083c62e8633000e112c4b6820301120ebc379831b05d6022a041c085043201040d980070246020c7e0827b06be3172041c007043208740208123041e03c431a81b3224e020c128827a810b001c04e80f906ca01044338219078a06cc0038e3707e60fac13a84c7010a155c086926f198503e607c8040813b010404e80f98c6a0a4c1078379023e062c150409d843206cc07c82b3115a1afc13b809d10ce01047a8851d071e041419980db0f450416003821d0246020c10740f9813a010443382190366001c284851b0a260484086821d22c20a5204ec12d0432219c04e81b304ee039635f851c813b01040ce91171b89020e31a88a5170901060728007043a0da41078635010601041b880448107001c0728369041e18d410e8083218a285c0229101045d020e177800701ca0da4433821d01f2134c0d9809d02b2041417980830626042a041c20f10ce06cc195802d19861714041415981ca04be003811d843a0112085cb2509e1041604e8105000e03941b4820f01f2134c08583dd0492022a085c00701ca0da41078635043a015c07c84d3136e1f9c0bf8074813b001c0728867036608748b0809d09e10416072800706d2018c43381b3071e171444d40f9800e03e422587d901ff0c6c04440f98fa61f64003821d01f239fc3e0810b0fcd03e608d820f0c6609c431581b30982277409740e5800e112c0d98c5905de04fc02885c504323772030c34300c201940b840dda6623d5a04ac0950fad02fe3ff818a801f003c00d408b83161cd41c88cce8113001c10e83eb07aa006a03fc54d04ad002e22580078016001c0d78159024603e408f8104800f001c0d980ff06c2) (ReplayFast.packedGroup 6 0x53c03681988023079c00b800d073a004401586210095005e00680070fa6003c0f3837b002e00640ed8b0a8033003c126800702c2005c00a926d043600440f3837b0a5600343108177015e3fcc149891505c9005600780150499004600781e7000e0dec1268161002e14ac08f839103161cd413983530cda0054021400780220034003802b03ce188408f839d00950046007824d005e26a4017817704a6001c007824d072613a4006801100ae0062017c00d0022015c003800f005e0e4c0198285044900ce00780171616004400687a8805f005c0078b0b00220934006802f02361ea2017c00d0022015c01d4011800e00ac00b800f049a00341168421080a004406c80590562039c039808313522b32011cac71812069c5ff40118056003c21084050021001e00382970056003c011817704a61b24757878313b208b40038297004605dc12986c91d5e1e0c4ec8eb1019a00cc0e18155005d00ce001800704b206cc3108563004600be007824d03ce188409c8367006613a44d48065031e0cac16585890091008e001800704b20bec1578261001a054c0158017001e18840d98299159a0e5c1758035005e010402280570f8200e401181bf0b5e0bfc1f2828b113e12dc3bf85bd0ef50116116842103de3f142dc402f872e001c158802b001e00342c4802e8083001c15782eb048a0e5c158802b001e00341d7802f805e00e600382af048a003c006805722da000412a83d5050a006201ac1e70c42079417e829a800f005c148820d000e04ac7fb803924163d647ef81c305220834003812b00720044011c7c1055a1e0a003c017006a00e47ac8fdf0b4e001c905800d0366008c03881c3182244da011c0350072005c007824d000e046c008800d0f520a441a1920b036627dc0208023037e0fac1ea80471a6e0a1c647404182360e3c91f82f9004100460158017001e3d6480840078056003c00681b30022001c038822c800f00441068c77001e093400680170a56015c10d8095000e3d2c0bb8f932001004614889c7002e00d401c8f591fbe003c905800d0056004411681c300ae06fc00c825504a606047c94019936e1b32008c019006a003c126854d001a079c0d980e3071e00441878a3f00ae0dbc020804d03fe05dc12986c90f821c74170404180160ff43c58df908ad004600681b303ce038c1c7805d0032004400b80350072169c007824d0a9a083426682ab1b5615b401981ff0ae22ab4005878b1ba100660018017006a00e42d3824f1eb23f7c905800f001a079c0d9818f0082038c02e838f00320e0c02981ff04b901060af81c28073000c00b8621036609442938280806b083400b86210366175c2ec852d05022a4c02c80350b8e157c0e14035801e137c126402b807200340158057001e00d4142803b86fe4b7c7ab4039805602f401c81e706ed00e6015800f006a0a140f3837b0c4206cc2f19160806b00ac007824d0c4206cc077402b800600ec05a80b7006a003c056824d03ce18840d980410056011401c8055052e096436c82bb0a6a033418f830f05b901560078017001a169c1278aad164a243c1ea823f00010116007824d002e00340f381b3008a0a44106802300e21a2c02e838f046e0fcc01040458006003c126852b0c4206cc12c828b0fc2137c7a587d8808309543648eaf0e3a005c2ed80510b4e0a5c3f08075224a2edc3c888810f6500ee00780ad002e00ec05c92dd0bb601442d382970db2034c3c1403b96b2292c01a8017001e09340f386210366094420283590132138426f84d1076a08dc14c8055064900d600780ad002e093431081b3006a014496e803900760c3c1828aad058a15ec25b80b5001e0934295800d136e2d6c40f8dd0807715344f8926c8073003c12681b30c42030201ad0c5000606cc01a802304b21d940078017049a0034310828b0b223a5417d8a7d072e2b3201ac00f002e09340f3862103660ac4296820d155a167408340178006003c12686210366097c106847902da431400186210366003c126825f041a11e40b680351f6214240f38231257e05bc0b580170026003401c81d30322056c2b6863b050500e600186210366003c126825f041a11e40b680351f6214240f38231257e05bc0b58291001a08b414a80230c76049c2b68109074a07ba01ac003001e093412f820d0a12079c0d98231257e11e40b7816b191a292c01a822d004601741c780390b0607fc707856c8073000c007824d04be08340d982310a12188402081e7257e323413281fd053615fc05d40358006097c31081b3001e0934106847902da41140068153149614240f38231257e05bc0b580170026074c00581910ada160c1cc878b178e2f741438be2801f000c088800d036601bc022844b007601a401a8311060e00e4588825f042e003c01181df05da02a402e8f8300c500e60068397071e29f201ac003022201bc01d8069008a00e401a908d218a317c00788d9023e2c42034c003001a06cc1ce81271622097c0114035800604440378045007600e4006844b06be0d940f38621036601fc106802302260e3c0968b11021246cc12d800f0576074c19580131b4a0e941c38b2d09da0dfc66080770722334c66a8035160100e60068153017a00e202cc0030366098409880228077000c006804500de044402c839d00d2003c577814f0006)) (q (ReplayFast.packedGroup 6 0xa740474005800a0094009800b045900960d9801105d203c40f9400583660014010c2e918b1001601080050012004c70d812703aa07341e88047004a0a740b1402583d6003c6c18d7f03da2d32010c0050296002400081b3002224bc01e82e9249e0524005852b067207542108067039a0f441e485d708063f7c0ca8f330ade1f8c01e80110fbe17bc0f584bd09fa1cdc397871f20962edc3da805f0fb5001600b8c588003125462c8495004e0004009802500a200b40a38005092a053a002c001092a107c88b80250042123c5ae8005021100860008013092a0144016841f05de04fc0d98011038603ac066839707a2057463883910fce2c4403d802106aa00aa016c3cd12da03aa013c4951e45000624a8001004e014400d400183b6009c012802d12d600440d981f300a208b405689f1000201b424c83c90386007400a829b0ae20a9a016c96b004e00440d981f3092a014411692dd11d20bbc0758f5b05e62c9414080030041009e24a8c58804b1254055401d813603f4905401b8786145c71d80ea802f004401e84b4802300640f1801100360c3c00b800907420efa00bc02703c6006c187830900320c6c31581e7002e0c740128b2501b60a2c01685351f9e026c0198c5904420072019c62b00323c0425c8397162100b600c801100360c3c0f381e31e460efa013c1e30022079c62c822c803b053c0a3401b83ce01d43f3801b0fb218ac00c81e300220c54186828d003a438c1df82db1dc90076315801903c6004418a828d077e3f1c772401b830200740c0801a803b163400787b30af2134c315801903c6005c0088f57118611c4235892500a208b47e392dd25f6009a00dc5ed1c05003e0078e7d003a00b400c801309da163418f8e6d1c563ccc196811f00261e440bd89a90426006a016c02d003a003c29585950b2e046c3c880750fb24b7c66281b901e6060c77e8497053e2732016c01d001e004c016811b023e062c1bf839119b100b600e800f09da0064009811f063e1e441c8817b09d20d4a00ece7d001e163403a829d003a39b40dd847e803b13b42a687d9030243448d689b7026a0aa400e401b95fa13dc583400f8066003c0fa801b006a00dc056916d06460e14016403783ea49e43ec40358066003c00d89e28067003c00d858f0fc207d4276858d1cda38ac2bf84c1205a3ccc764832d1c8614bc58a839f09ee0ca2007c00f00361f02007c075003600cc09480570b2a165c3e9842b053a003a019c7d9023239f403a801b00ae13b40c08cc525be26dc00ec63f003a053c8d6401b803608a4018c315061e00be3ec87d3065e1eca00dc02f0b1e13b42c681f5003600c473e858300c21f640c08278806341c492187e0803707d411484ed12c639f400d902d047a0be2017c0750b1e047c01781f5006600c481680a5006900c601784ed03ea00c401981b312c6025a01ad02d19b608e442b403383ea00b61bf802c806308a470d83bf07d60c6c0c5837f02f100be18a87d906fe14c4016c3910735003e0c68bd31cce398c03e811724310036007800d045a092c10f400d801e10842e6822d061e0c54004800d059a14ac093918703aa0f440168f330e6a10842eb856f18d208b47f982bf1ead00b600784210b9a0034116812703aa019c2028f590bb60d5c140400f860a00244ff800e8007089c0014027837a000a010c0c5000500660f48002802f070400140138222000a008c06b0005003e005830f060a27040088315083a00c400b800f05be3e92007c30f0026003c16e4013801e070c00181b703c20c541f7830f1eaa002400380210d0a004c0ec833700b6067c566401780160c3c1828315002e0064001841d00620784003814b016a0086556857a802f005c0438125071e0e5c0ea401980323e9200bc00b061e0c1418a80171f4a0c3c00cc1b3059a0ea200bc003061e0c144e08011062a10740188f55001207840f485e3006e005c96a8280802f000c1f789c10012179c081825905360a2c2c5817309a10046311813f038a009c72280d08017002c18d830d13820044311813f038a4bb2008c00b063600440818009002a027c1df4015800607a4273829a8023000c004815306b60034341814b077e04fc0f08324801f03d4849400b80120b7c2a683be8013000c0d780110222058409180190012002c0c4864d001e0c9431884351f9e096c8d090470041003e00180110246058400489d10222002c21080152575002e004800f00210026008812302c2005c00485d30baa00b406a80c725d90026017801700161e4400180110222048c017803303d200641b6800907a60cdc02d801702c216244f181ff019e073a019c153005f000c00b8011024605840f483e105aa006408f83910e6a01dc16b8352802f000c00881e9022206240178017006602d405b800302c2062c08f8111024606bc012813a8067000c008818903d200cc70980070222052c06180510746070a019c003002204440c481e9005e005c091801902c239ac0c5811f0c763c0c0128227004100be00180110312048c0f48151117500b6051800280330044091897480230044253801880570e4405988b302cd00660d781f303c6092c1268684802f108418e8175007e42e200ac02d02e9004600380aa801f048c0b08322800f00340038015001e079c1bd824d2466005c1ce82450022) (q (ReplayFast.packedGroup 5 0x60400780010006005c0048005198a4b7c31182e3001a00ba002c00b0a560604002800f8c4e3fca002c00521ae3312006c01907c100063ec80010f82002c295835d0f05001e00d8007001a0cc40014007803a001c00c800b00261e0c4b586b4800f000400380e9017a007400887d900021f0405887e7001a161c005801309da003c1988c2b06060244011401d803a001c3f3401d801e01d41c8829d038d006e3ec801180060064269801b000e02b400f87591ebe1e54149801d0f6a00441f0804f070a39cc087813f2062050c073401d830214c400e401f803e003c2f5818104a6380c36790c70165007e00c801f003602b4149802107c2013c7398f1d021d008600785eb030214c41298e030d9e064c38d84d480330064005401fa476006a00ec5790281006e2989278802f153400540158246002a006c11b0017000403a800d000e1f9c3e085ed002e161c14e800b04aa279c36481bb1b220a3c32385b70ab21f82005c00100ea001c3f38015001a005c094829d03c606cc0f980ad22da002c1a582e30f6604fc3f085752135005e3c880070fce005c03a401580ea001c3f380150f22005e1c881dc802b000400680070fce1f4c3e080150fc2005c053913f0229005e00087d30f82053c8b68414802b003400387e700ea40b40bb91ad1f86053c0dd82c6801b00043e087d9030200343d984750369003600087d9030206cc006839125be0e6c07b814c801b001c00687e7026e01d2008c589009e0a4c7398385021e0f1c1e7824b20620ffc44e9060801b000c3c1847701621f6456b86e7000201d400180bd036600141668153029e0af411a91e4801700040538e73070a12c405f400583e20cd2001c7c10003001c000821d001a000c00881b3000208745fc81f2800700c4000c0030366008400180010026001400a84210016005c00d8011259629bc1528214802f004c00a80010842000c0808011023e26a48c98017016a047c00984210016020400989a925ba06cc008831b02760c7a00bc1b3002e0c9200ac001002a280c001401b81c2316200ac0150002174c00980030022316419080e1002f07f41d3829a802b00040098003080a004462c83c303aa04cc7ac83211fbe243c0cd831b063d001600180011f62004c008842125ba2a1400e80290136424c33180e705360e9c5374003800204fc0288005002608b47ad89f10036005c0e180c301fa03ec134801519ea000c0c3401780a2004c96e813f03660bcc1cf8b2500f2007a002c1b305d23c8c000c001000a005c49780250432023c2f6829d1de2191411a876d0d96094c0bb8b04804b00040028017125e004c4f88219008e) (ReplayFast.packedGroup 0 0x1002a000a000c00100160584001c0070fb900063ec800b0a56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33047 : (runProg 6 (evenMask 217) (s33047,get4 s33047 0) p33047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z4823 u12 12) u56 56) u76 76) u93 93) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s33047 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4995,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1124,Z6354,Z1124,Z1124⟩,⟨(R u121 Z2115 121),Z7105,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z5660 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1393 91),Z6580,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2435 111),(R Z7356 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3382⟩,⟨⟨Z689,(R (R Z5786 u56 56) u120 120),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z6795 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,(R Z7568 u28 28),Z2642,Z2642⟩,Z3670⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6040,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1900,Z6927,Z1900,Z1900⟩,⟨(R u126 Z2806 126),Z7828,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5039 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),Z6398,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u110 110),Z7158,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u65 Z424 65),Z5696,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1569 29),Z6712,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2480 u64 64),(R Z7448 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3446⟩,⟨⟨(R u71 Z733 71),Z5842,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1758 98),(R (R Z6819 u28 28) u68 68),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2661,Z7619,Z2661,Z2661⟩,Z3737⟩,⟨⟨(R u20 Z971 20),Z6126,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1954,(R Z6972 u28 28),Z1954,Z1954⟩,Z2864,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5273,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1222,Z6450,Z1222,Z1222⟩,⟨Z2279,Z7210,Z2279,Z2279⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z491 u90 90),Z5732,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1634,(R Z6741 u68 68),Z1634,Z1634⟩,⟨(R u121 Z2538 121),Z7501,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩,⟨⟨Z787,(R (R Z5867 u56 56) u120 120),Z787,Z787⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6851 u68 68),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2694,(R Z7693 u28 28),Z2694,Z2694⟩,Z3833⟩,⟨⟨(R Z1046 u5 5),Z6192,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u71 Z2010 71),Z7037,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2950 121),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5611,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1373 91),Z6512,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2336 111),(R Z7297 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3317⟩,⟨⟨(R Z647 u69 69),Z5767,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1654,(R Z6768 u68 68),Z1654,Z1654⟩,⟨Z2590,(R Z7526 u28 28),Z2590,Z2590⟩,Z3611⟩,⟨⟨(R u1 Z823 1),(R Z5986 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1847 98),Z6888,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2758,(R Z7753 u28 28),Z2758,Z2758⟩,Z3875⟩,⟨⟨(R Z1102 u30 30),Z6276,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2061,(R Z7072 u28 28),Z2061,Z2061⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5005,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,(R Z6362 u28 28),Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z7124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3104⟩,⟨⟨(R u71 Z369 71),Z5666,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6600,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z7366,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,Z3388⟩,⟨⟨(R Z700 u110 110),Z5819,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1743 98),(R Z6801 u68 68),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2646,Z7584,Z2646,Z2646⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6056,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,(R Z6936 u28 28),Z1914,Z1914⟩,⟨(R u126 Z2818 126),Z7851,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5051 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),Z6408,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z7168,Z2242,Z2242⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5705 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1586 91),(R Z6717 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u111 Z2488 111),Z7470,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3472⟩,⟨⟨(R u71 Z742 71),Z5848,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1762 98),(R Z6832 u68 68),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2665,Z7632,Z2665,Z2665⟩,Z3759⟩,⟨⟨(R u20 Z977 20),Z6148,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u98 Z1963 98),(R Z6982 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2869,(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,(R (R Z5289 u56 56) u120 120),Z289,Z289⟩,⟨(R Z1232 u120 120),Z6468,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2289 u107 107),Z7222,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3246⟩,⟨⟨(R u91 Z531 91),(R (R Z5740 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1639,(R Z6746 u68 68),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z7507,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3563⟩,⟨⟨Z799,(R (R Z5872 u56 56) u120 120),Z799,Z799⟩,⟨Z1823,(R Z6865 u68 68),Z1823,Z1823⟩,⟨(R Z2713 u120 120),Z7716,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3854⟩,⟨⟨(R Z1072 u69 69),Z6212,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7054,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z2954 121),(R (R Z4879 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5632,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u91 Z1377 91),Z6528,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2354 62),Z7303,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3326⟩,⟨⟨Z652,Z5772,Z652,Z652⟩,⟨Z1658,(R Z6773 u68 68),Z1658,Z1658⟩,⟨(R u98 Z2602 98),Z7534,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3616⟩,⟨⟨(R u65 Z847 65),(R Z5996 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1858 98),Z6892,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2767,(R Z7758 u28 28),Z2767,Z2767⟩,Z3880⟩,⟨⟨Z1106,Z6300,Z1106,Z1106⟩,⟨Z2074,Z7078,Z2074,Z2074⟩,(R u57 (R u43 Z3021 43) 57),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5013,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z6374,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z7133 u28 28),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,Z3115⟩,⟨⟨(R u1 Z389 1),(R (R Z5684 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),Z6646,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z7393,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,Z3415⟩,⟨⟨(R Z704 u110 110),Z5828,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u98 Z1750 98),(R Z6807 u68 68),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2651,(R Z7591 u28 28),Z2651,Z2651⟩,Z3713⟩,⟨⟨(R Z915 u90 90),(R Z6064 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u69 69),Z6942,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2837,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5244 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u71 Z1174 71),Z6422,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2247 43),(R Z7178 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u26 Z459 26),Z5710,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1598 91),(R Z6724 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2498,Z7484,Z2498,Z2498⟩,Z3501⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5852,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u43 Z1770 43),(R Z6838 u68 68),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u20 Z2670 20),Z7641,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3778⟩,⟨⟨(R u20 Z986 20),Z6164,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z6990,Z1977,Z1977⟩,(R Z2875 u120 120),(R (R Z4855 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5301,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6492,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7255 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3259⟩,⟨⟨Z606,(R (R Z5747 u56 56) u120 120),Z606,Z606⟩,⟨Z1643,(R Z6753 u68 68),Z1643,Z1643⟩,⟨Z2556,Z7513,Z2556,Z2556⟩,Z3569⟩,⟨⟨(R Z806 u76 76),(R Z5968 u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1827,(R Z6874 u68 68),Z1827,Z1827⟩,⟨(R (R Z2717 u84 84) u120 120),Z7728,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3861⟩,⟨⟨Z1076,Z6240,Z1076,Z1076⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7059,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u121 Z2958 121),(R (R Z4885 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5640 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1384 91),(R Z6544 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2362 62),Z7318,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3352⟩,⟨⟨Z663,(R (R Z5776 u56 56) u120 120),Z663,Z663⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6780 u68 68),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2620,Z7550,Z2620,Z2620⟩,Z3642⟩,⟨⟨(R u65 Z854 65),(R Z6012 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z6897,Z1876,Z1876⟩,⟨Z2772,(R Z7765 u28 28),Z2772,Z2772⟩,Z3885⟩,⟨⟨Z1113,Z6316,Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R Z7085 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z3045 121),Z4932⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5029,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1145 7),Z6382,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u34 34) u58 58),Z7152,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3119⟩,⟨⟨(R u65 Z415 65),Z5691,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1555 29),Z6672,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2469,Z7421,Z2469,Z2469⟩,Z3428⟩,⟨⟨(R u7 Z713 7),Z5838,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1754 98),(R Z6814 u68 68),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2657,(R Z7596 u28 28),Z2657,Z2657⟩,Z3729⟩,⟨⟨(R u91 Z954 91),Z6100,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1928,Z6957,Z1928,Z1928⟩,(R Z2848 u56 56),(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5260,Z247,Z247⟩,⟨(R u20 Z1193 20),Z6430,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2254,Z7186,Z2254,Z2254⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5725,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6734 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z7496,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3512⟩,⟨⟨(R Z779 u12 12),(R (R Z5860 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1794,(R (R Z6844 u28 28) u68 68),Z1794,Z1794⟩,⟨Z2680,Z7683,Z2680,Z2680⟩,Z3789⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6178,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1990 7),(R Z6999 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5310 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1368 91),Z6500,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2318 u47 47) u61 61),Z7283,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z621 u5 5),Z5762,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1650,(R Z6762 u68 68),Z1650,Z1650⟩,⟨(R (R Z2584 u34 34) u58 58),Z7518,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3593⟩,⟨⟨(R Z810 u76 76),(R Z5978 u68 68),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1837,Z6884,Z1837,Z1837⟩,⟨Z2732,(R Z7737 u28 28),Z2732,Z2732⟩,Z3866⟩,⟨⟨Z1082,(R Z6256 u28 28),Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z7068,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2962 121),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5651 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1389 91),(R Z6562 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u62 Z2368 62),Z7348,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3372⟩,⟨⟨Z681,(R (R Z5780 u56 56) u120 120),Z681,Z681⟩,⟨(R u65 Z1698 65),(R Z6789 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z7559,Z2634,Z2634⟩,Z3651⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z6024 u68 68),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1895 u5 5),Z6919,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u62 Z2789 62),Z7792,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z1118,Z6342,Z1118,Z1118⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7096,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u121 (R u91 Z3057 91) 121),Z4985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4999 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1125,Z6356,Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z7113,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),Z5661,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1427 91),Z6584,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u111 Z2437 111),(R Z7357 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3384⟩,⟨⟨Z690,(R (R Z5787 u56 56) u120 120),Z690,Z690⟩,⟨(R u98 Z1739 98),(R (R Z6796 u28 28) u68 68),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2643,(R Z7578 u28 28),Z2643,Z2643⟩,Z3689⟩,⟨⟨(R u26 Z882 26),Z6044,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1903,Z6928,Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z7829,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5044 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),Z6400,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2191 43),Z7163,(R u43 Z2191 43),(R u43 Z2191 43)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5699 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u27 27),(R Z6713 u68 68),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u111 Z2485 111),(R Z7449 u28 28),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3469⟩,⟨⟨(R u71 Z736 71),Z5843,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1759 98),(R Z6825 u68 68),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2662,Z7623,Z2662,Z2662⟩,Z3739⟩,⟨⟨(R u20 Z973 20),(R Z6130 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u98 Z1956 98),Z6975,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2865,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨Z284,(R (R Z5274 u56 56) u120 120),Z284,Z284⟩,⟨(R Z1229 u84 84),Z6452,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2280,Z7213,Z2280,Z2280⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5735 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1635,(R Z6742 u68 68),Z1635,Z1635⟩,⟨(R u121 Z2541 121),(R Z7502 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩,⟨⟨Z788,Z5868,Z788,Z788⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6852 u68 68),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2695,(R Z7695 u28 28),Z2695,Z2695⟩,Z3835⟩,⟨⟨Z1053,(R Z6196 u28 28),Z1053,Z1053⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7038,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u121 Z2951 121),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5613,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1374 91),Z6514,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2339,Z7298,Z2339,Z2339⟩,Z3319⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5768,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1655,(R (R Z6769 u28 28) u68 68),Z1655,Z1655⟩,⟨(R u98 Z2592 98),(R Z7527 u28 28),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3613⟩,⟨⟨(R u65 Z840 65),(R Z5988 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1850,Z6889,Z1850,Z1850⟩,⟨Z2761,(R Z7754 u28 28),Z2761,Z2761⟩,Z3876⟩,⟨⟨Z1103,Z6292,Z1103,Z1103⟩,⟨Z2067,Z7073,Z2067,Z2067⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4900 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5006,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1129,(R Z6364 u28 28),Z1129,Z1129⟩,⟨(R Z2131 u107 107),Z7126,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3105⟩,⟨⟨(R u71 Z370 71),(R (R Z5669 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6632,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z7378,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,Z3390⟩,⟨⟨(R Z701 u110 110),(R (R Z5820 u56 56) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u98 Z1744 98),(R Z6802 u68 68),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2647,Z7586,Z2647,Z2647⟩,Z3707⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6058,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u69 69),Z6937,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2821 u120 120),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z6410 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2243 43),Z7169,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z3195 126)⟩,⟨⟨Z436,(R (R Z5706 u56 56) u120 120),Z436,Z436⟩,⟨Z1588,(R Z6719 u68 68),Z1588,Z1588⟩,⟨(R u111 Z2489 111),Z7472,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3473⟩,⟨⟨(R u71 Z745 71),Z5849,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1763 98),(R Z6834 u68 68),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2666,(R Z7633 u28 28),Z2666,Z2666⟩,Z3762⟩,⟨⟨(R u20 Z980 20),Z6152,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1966,Z6985,Z1966,Z1966⟩,(R Z2872 u120 120),(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5292,Z290,Z290⟩,⟨(R (R Z1233 u84 84) u120 120),Z6472,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7238 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,(R u111 Z3247 111)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5742,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1640,(R Z6748 u68 68),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z7508,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3564⟩,⟨⟨Z800,(R Z5956 u68 68),Z800,Z800⟩,⟨Z1824,(R Z6867 u68 68),Z1824,Z1824⟩,⟨(R (R Z2714 u84 84) u120 120),Z7719,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3858⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z6226,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u71 Z2019 71),Z7055,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z334,Z5634,Z334,Z334⟩,⟨(R u91 Z1378 91),Z6530,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2356 62),Z7313,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3328⟩,⟨⟨Z653,Z5773,Z653,Z653⟩,⟨Z1659,(R Z6775 u68 68),Z1659,Z1659⟩,⟨Z2608,Z7537,Z2608,Z2608⟩,Z3618⟩,⟨⟨(R u65 Z849 65),(R Z6004 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1861,Z6894,Z1861,Z1861⟩,⟨Z2769,(R Z7759 u28 28),Z2769,Z2769⟩,Z3881⟩,⟨⟨Z1107,Z6304,Z1107,Z1107⟩,⟨(R Z2077 u120 120),Z7080,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z3029 57),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),Z6376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u58 58),(R Z7135 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3116⟩,⟨⟨(R u1 Z392 1),Z5685,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),Z6652,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u111 (R Z2453 u107 107) 111),Z7398,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,Z3422⟩,⟨⟨Z705,(R (R Z5829 u56 56) u120 120),Z705,Z705⟩,⟨(R u98 Z1751 98),(R (R Z6808 u28 28) u68 68),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2652,(R Z7592 u28 28),Z2652,Z2652⟩,Z3715⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6068,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u69 69),(R Z6949 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2839,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5248,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u71 Z1175 71),Z6424,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2248 43),Z7179,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z462 u12 12),Z5711,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1603 u93 93),(R Z6727 u68 68),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2500,Z7490,Z2500,Z2500⟩,Z3503⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5854 u56 56) u120 120),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u43 Z1773 43),(R (R Z6841 u28 28) u68 68),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2674,(R Z7647 u28 28),Z2674,Z2674⟩,Z3780⟩,⟨⟨(R u20 Z989 20),Z6168,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1981 7),(R Z6994 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2876 u120 120),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5302,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z6494 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u76 76),(R Z7256 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u29 Z609 29),(R (R Z5750 u56 56) u120 120),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1644,(R Z6757 u68 68),Z1644,Z1644⟩,⟨Z2560,Z7515,Z2560,Z2560⟩,Z3570⟩,⟨⟨(R Z807 u76 76),(R Z5972 u68 68),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1828,(R Z6876 u68 68),Z1828,Z1828⟩,⟨(R (R Z2718 u84 84) u120 120),Z7732,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3862⟩,⟨⟨Z1077,Z6244,Z1077,Z1077⟩,⟨Z2030,Z7061,Z2030,Z2030⟩,(R u121 Z2959 121),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5644 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1385 91),(R Z6552 u28 28),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u62 Z2364 62),(R Z7322 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3353⟩,⟨⟨Z667,Z5777,Z667,Z667⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z6783 u28 28) u68 68),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2623,Z7551,Z2623,Z2623⟩,Z3644⟩,⟨⟨(R u65 Z856 65),(R Z6014 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z6899,Z1879,Z1879⟩,⟨(R u62 Z2777 62),Z7777,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩,⟨⟨Z1114,Z6324,Z1114,Z1114⟩,⟨(R Z2081 u120 120),Z7090,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z3046 121),Z4933⟩⟩⟩,⟨⟨⟨⟨Z35,Z5030,Z35,Z35⟩,⟨(R u7 Z1146 7),Z6384,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2164 98),Z7153,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3120⟩,⟨⟨(R u65 Z418 65),Z5692,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1556 29),Z6682,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2472,Z7440,Z2472,Z2472⟩,Z3430⟩,⟨⟨(R u7 Z716 7),Z5839,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1755 98),(R Z6816 u68 68),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2658,Z7613,Z2658,Z2658⟩,Z3732⟩,⟨⟨(R u91 Z958 91),Z6114,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1939,(R Z6961 u28 28),Z1939,Z1939⟩,(R Z2849 u56 56),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5265 u56 56) u120 120),Z267,Z267⟩,⟨(R u20 Z1199 20),Z6432,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,Z7189,Z2256,Z2256⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z488 u76 76),Z5726,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6735 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z7497,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3517⟩,⟨⟨(R Z780 u12 12),(R (R Z5861 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1797,(R (R Z6846 u28 28) u68 68),Z1797,Z1797⟩,⟨(R u20 Z2681 20),(R Z7690 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3818⟩,⟨⟨Z1023,Z6184,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z7017,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57),(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5311 u56 56) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u91 Z1369 91),Z6506,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2320 u61 61),Z7288,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 Z3303 126)⟩,⟨⟨Z629,Z5764,Z629,Z629⟩,⟨Z1651,(R Z6764 u68 68),Z1651,Z1651⟩,⟨(R (R Z2585 u34 34) u58 58),Z7520,(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,Z3595⟩,⟨⟨Z811,(R Z5980 u68 68),Z811,Z811⟩,⟨Z1838,Z6885,Z1838,Z1838⟩,⟨Z2735,(R Z7749 u28 28),Z2735,Z2735⟩,Z3868⟩,⟨⟨Z1088,Z6260,Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z7069,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2963 121),(R (R Z4893 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5653,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1390 91),(R Z6564 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2429 111),Z7349,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3373⟩,⟨⟨Z683,(R (R Z5783 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z6791 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z7560,Z2635,Z2635⟩,Z3661⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6028 u68 68),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1897 u5 5),(R Z6922 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u62 Z2790 62),Z7823,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z1119,Z6348,Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z7097 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4988 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5002,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,Z6358,Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z7118 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z5662,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6588,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2441 111),(R Z7358 u28 28),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3385⟩,⟨⟨Z692,Z5788,Z692,Z692⟩,⟨(R u98 Z1740 98),(R Z6797 u68 68),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2644,Z7581,Z2644,Z2644⟩,Z3690⟩,⟨⟨Z897,Z6048,Z897,Z897⟩,⟨Z1905,Z6932,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z7832,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),Z6404,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2198 43),Z7165,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5702 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1584 91),(R Z6715 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u111 Z2486 111),(R Z7451 u28 28),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3470⟩,⟨⟨(R u71 Z739 71),(R (R Z5844 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1760 98),(R (R Z6829 u28 28) u68 68),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2663,Z7625,Z2663,Z2663⟩,Z3741⟩,⟨⟨(R u20 Z974 20),(R Z6132 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u98 Z1957 98),Z6978,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2866,(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5287,Z287,Z287⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6456 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2282,Z7216,Z2282,Z2282⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z493,Z5738,Z493,Z493⟩,⟨Z1637,(R Z6743 u68 68),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z7503,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3547⟩,⟨⟨Z794,(R (R Z5869 u56 56) u120 120),Z794,Z794⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6854 u68 68),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2700,(R Z7696 u28 28),Z2700,Z2700⟩,Z3837⟩,⟨⟨Z1056,Z6200,Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z7048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2952 121),(R (R Z4867 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5614 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1375 91),Z6516,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2346 u110 110),Z7300,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3320⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5770,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1656,(R Z6770 u68 68),Z1656,Z1656⟩,⟨(R u98 Z2596 98),(R Z7529 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3614⟩,⟨⟨(R u65 Z843 65),(R (R Z5990 u28 28) u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1855 98),Z6890,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2764,(R Z7755 u28 28),Z2764,Z2764⟩,Z3878⟩,⟨⟨Z1104,Z6294,Z1104,Z1104⟩,⟨Z2069,Z7075,Z2069,Z2069⟩,(R u57 Z3019 57),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5009 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z6366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z7130 u28 28),Z2136,Z2136⟩,Z3106⟩,⟨⟨(R Z386 u68 68),Z5671,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6636,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z7379,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,Z3412⟩,⟨⟨(R Z702 u110 110),Z5821,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u98 Z1746 98),(R Z6804 u68 68),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2648,(R Z7588 u28 28),Z2648,Z2648⟩,Z3708⟩,⟨⟨(R Z913 u84 84),Z6060,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u69 69),Z6939,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2825,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5054 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u71 Z1171 71),(R Z6412 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2244 43),Z7175,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3197 126)⟩,⟨⟨Z440,Z5707,Z440,Z440⟩,⟨Z1589,(R Z6720 u68 68),Z1589,Z1589⟩,⟨(R u111 Z2490 111),Z7479,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3475⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5850 u56 56) u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u98 Z1764 98),(R Z6835 u68 68),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2668,Z7636,Z2668,Z2668⟩,Z3763⟩,⟨⟨(R u20 Z982 20),Z6154,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u98 Z1969 98),Z6987,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R Z2873 u120 120),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5295 u56 56) u120 120),Z292,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),Z6476,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7244,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R u111 Z3254 111)⟩,⟨⟨Z599,(R (R Z5744 u56 56) u120 120),Z599,Z599⟩,⟨Z1641,(R Z6750 u68 68),Z1641,Z1641⟩,⟨(R u121 Z2550 121),Z7510,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3566⟩,⟨⟨Z804,(R Z5960 u68 68),Z804,Z804⟩,⟨Z1825,(R Z6868 u68 68),Z1825,Z1825⟩,⟨(R (R Z2715 u84 84) u120 120),Z7723,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3859⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z6232,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7057,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u121 Z2956 121),(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5635 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1379 91),Z6532,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2358 62),Z7315,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3341⟩,⟨⟨Z654,Z5774,Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z6777 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7547,Z2613,Z2613⟩,Z3619⟩,⟨⟨(R u65 Z851 65),(R Z6008 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u68 68),Z6895,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2770,(R Z7761 u28 28),Z2770,Z2770⟩,Z3882⟩,⟨⟨Z1108,Z6308,Z1108,Z1108⟩,⟨Z2078,Z7082,Z2078,Z2078⟩,(R u57 (R u43 Z3030 43) 57),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5015,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z6378,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u34 34) u58 58),Z7140,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,Z3117⟩,⟨⟨(R u1 Z396 1),Z5687,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6656,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2454,Z7409,Z2454,Z2454⟩,Z3425⟩,⟨⟨(R u7 Z707 7),(R (R Z5832 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1752 98),(R Z6811 u68 68),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2655,(R Z7593 u28 28),Z2655,Z2655⟩,Z3722⟩,⟨⟨Z917,Z6076,Z917,Z917⟩,⟨Z1924,Z6952,Z1924,Z1924⟩,Z2842,(R (R Z4783 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5255 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1182,Z6426,Z1182,Z1182⟩,⟨(R u43 Z2250 43),Z7181,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 Z3203 126)⟩,⟨⟨Z473,(R (R Z5714 u56 56) u120 120),Z473,Z473⟩,⟨Z1606,(R Z6732 u68 68),Z1606,Z1606⟩,⟨(R Z2506 u110 110),(R Z7491 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3505⟩,⟨⟨Z758,(R (R Z5857 u56 56) u120 120),Z758,Z758⟩,⟨(R Z1788 u3 3),(R (R Z6842 u28 28) u68 68),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u20 Z2675 20),(R Z7648 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3783⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6172,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1984 7),(R Z6996 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2877,(R (R Z4858 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5304 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6496 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,Z7273,Z2295,Z2295⟩,(R u126 Z3293 126)⟩,⟨⟨(R u29 Z615 29),(R (R Z5751 u56 56) u120 120),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1646,(R Z6759 u68 68),Z1646,Z1646⟩,⟨(R (R Z2581 u34 34) u58 58),Z7516,(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,Z3589⟩,⟨⟨Z808,(R Z5974 u68 68),Z808,Z808⟩,⟨Z1835,(R Z6879 u68 68),Z1835,Z1835⟩,⟨Z2719,(R Z7734 u28 28),Z2719,Z2719⟩,Z3863⟩,⟨⟨Z1079,Z6248,Z1079,Z1079⟩,⟨Z2041,Z7063,Z2041,Z2041⟩,(R u121 Z2960 121),(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5647 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1386 91),(R Z6554 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u62 Z2365 62),Z7325,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3355⟩,⟨⟨Z679,Z5778,Z679,Z679⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6786 u68 68),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2625,Z7555,Z2625,Z2625⟩,Z3645⟩,⟨⟨Z859,(R Z6016 u68 68),Z859,Z859⟩,⟨(R Z1893 u5 5),Z6900,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u62 Z2780 62),Z7778,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1115,Z6328,Z1115,Z1115⟩,⟨(R Z2082 u120 120),Z7091,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4934 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5033 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),Z6386,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u98 Z2171 98),Z7154,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3121⟩,⟨⟨(R u65 Z421 65),Z5693,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1557 29),Z6688,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7446 u28 28),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3441⟩,⟨⟨(R u7 Z719 7),(R (R Z5840 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1756 98),(R Z6817 u68 68),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2659,Z7614,Z2659,Z2659⟩,Z3733⟩,⟨⟨(R u91 Z961 91),Z6118,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1940,Z6966,Z1940,Z1940⟩,Z2862,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5267,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1206 u56 56),Z6442,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,Z7202,Z2259,Z2259⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5729 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6737 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z7499,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3519⟩,⟨⟨(R Z783 u12 12),(R (R Z5863 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z6847 u28 28) u68 68),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u20 Z2682 20),(R Z7691 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3823⟩,⟨⟨(R u29 Z1032 29),Z6188,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1996 7),Z7018,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5595 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1370 91),Z6508,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2332 111),Z7293,(R u111 Z2332 111),(R u111 Z2332 111)⟩,(R u126 Z3306 126)⟩,⟨⟨Z632,(R (R Z5765 u56 56) u120 120),Z632,Z632⟩,⟨Z1652,(R Z6765 u68 68),Z1652,Z1652⟩,⟨(R (R Z2586 u34 34) u58 58),Z7521,(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z5982 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1845 98),Z6886,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2748,(R Z7750 u28 28),Z2748,Z2748⟩,Z3873⟩,⟨⟨Z1095,Z6268,Z1095,Z1095⟩,⟨Z2057,Z7070,Z2057,Z2057⟩,(R u121 Z2964 121),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5655,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1391 91),(R Z6568 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 Z2430 111),(R Z7353 u28 28),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3375⟩,⟨⟨Z684,Z5784,Z684,Z684⟩,⟨(R u65 Z1701 65),(R Z6793 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,Z7562,Z2637,Z2637⟩,Z3663⟩,⟨⟨(R u20 Z877 20),Z6030,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1898,Z6923,Z1898,Z1898⟩,⟨(R u62 Z2792 62),Z7825,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1121,Z6350,Z1121,Z1121⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7102,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3071,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5004,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,Z6360,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z7123,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3102⟩,⟨⟨(R u71 Z368 71),Z5665,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u29 Z1461 29),Z6596,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u111 Z2443 111),(R Z7360 u28 28),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3386⟩,⟨⟨Z695,Z5817,Z695,Z695⟩,⟨(R u98 Z1741 98),(R Z6799 u68 68),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2645,Z7583,Z2645,Z2645⟩,Z3691⟩,⟨⟨Z909,Z6052,Z909,Z909⟩,⟨Z1911,Z6933,Z1911,Z1911⟩,⟨(R u126 Z2816 126),Z7844,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5048 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),Z6406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u43 Z2212 43) u47 47),Z7166,(R (R u43 Z2212 43) u47 47),(R (R u43 Z2212 43) u47 47)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z430 65),Z5703,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1585 91),(R Z6716 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u111 Z2487 111),Z7469,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3471⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5847 u56 56) u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u98 Z1761 98),(R Z6830 u68 68),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2664,Z7628,Z2664,Z2664⟩,Z3756⟩,⟨⟨(R u20 Z976 20),Z6136,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u98 Z1962 98),Z6980,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2868,(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z5288,Z288,Z288⟩,⟨(R (R Z1231 u84 84) u120 120),Z6460,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2285,(R Z7217 u28 28),Z2285,Z2285⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5739,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1638,(R Z6744 u68 68),Z1638,Z1638⟩,⟨(R u121 Z2544 121),Z7505,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩,⟨⟨Z798,(R (R Z5870 u56 56) u120 120),Z798,Z798⟩,⟨Z1818,(R Z6864 u68 68),Z1818,Z1818⟩,⟨Z2706,Z7703,Z2706,Z2706⟩,Z3840⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6208,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u71 Z2016 71),Z7053,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2953 121),(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5629 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1376 91),Z6526,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2351 62),Z7302,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3322⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5771 u56 56) u120 120),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1657,(R Z6772 u68 68),Z1657,Z1657⟩,⟨(R u98 Z2598 98),(R Z7530 u28 28),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3615⟩,⟨⟨(R u65 Z845 65),(R (R Z5992 u28 28) u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1856 98),(R Z6891 u28 28),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2766,(R Z7757 u28 28),Z2766,Z2766⟩,Z3879⟩,⟨⟨Z1105,Z6296,Z1105,Z1105⟩,⟨Z2071,Z7077,Z2071,Z2071⟩,(R u57 Z3020 57),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z6368,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2143,(R Z7132 u28 28),Z2143,Z2143⟩,Z3114⟩,⟨⟨Z387,Z5683,Z387,Z387⟩,⟨(R u126 Z1541 126),Z6638,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2451 111),Z7388,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3413⟩,⟨⟨(R Z703 u110 110),(R (R Z5825 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u98 Z1749 98),(R Z6805 u68 68),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2649,(R Z7590 u28 28),Z2649,Z2649⟩,Z3710⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6062 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u69 69),Z6941,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2836,(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5055 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),Z6416,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2245 43),Z7177,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u26 Z446 26),Z5709,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u91 Z1597 91),(R (R Z6721 u28 28) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2497,Z7481,Z2497,Z2497⟩,Z3500⟩,⟨⟨(R u71 Z748 71),(R (R Z5851 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z6837 u68 68),Z1765,Z1765⟩,⟨Z2669,Z7639,Z2669,Z2669⟩,Z3776⟩,⟨⟨(R u20 Z983 20),Z6162,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1974 u110 110),Z6988,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2874 u120 120),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5300 u56 56) u120 120),Z293,Z293⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6488,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7252 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u29 Z605 29),Z5746,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1642,(R Z6751 u68 68),Z1642,Z1642⟩,⟨(R u121 Z2551 121),(R Z7512 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3568⟩,⟨⟨(R Z805 u76 76),(R Z5964 u68 68),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1826,(R Z6870 u68 68),Z1826,Z1826⟩,⟨(R Z2716 u84 84),Z7725,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3860⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z6236,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u71 Z2022 71),(R Z7058 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121),(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5638,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),(R Z6536 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2360 62),Z7316,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3351⟩,⟨⟨Z657,Z5775,Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z6779 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,Z7548,Z2619,Z2619⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R Z6010 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6896,Z1871,Z1871⟩,⟨Z2771,(R Z7764 u28 28),Z2771,Z2771⟩,Z3883⟩,⟨⟨Z1109,(R Z6312 u28 28),Z1109,Z1109⟩,⟨(R Z2079 u120 120),Z7084,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 (R u43 Z3032 43) 57),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5018 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),Z6380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u34 34) u58 58),Z7143,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,Z3118⟩,⟨⟨(R u1 Z398 1),(R (R Z5690 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6660,Z1553,Z1553⟩,⟨Z2467,(R Z7413 u28 28),Z2467,Z2467⟩,Z3427⟩,⟨⟨(R u7 Z710 7),(R (R Z5836 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1753 98),(R Z6813 u68 68),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2656,(R Z7595 u28 28),Z2656,Z2656⟩,Z3727⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6084,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1927,Z6955,Z1927,Z1927⟩,Z2843,(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5257,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u20 Z1187 20),Z6428,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2253,Z7184,Z2253,Z2253⟩,(R u126 Z3204 126)⟩,⟨⟨Z484,Z5716,Z484,Z484⟩,⟨Z1614,(R Z6733 u68 68),Z1614,Z1614⟩,⟨Z2507,Z7494,Z2507,Z2507⟩,Z3509⟩,⟨⟨Z774,Z5858,Z774,Z774⟩,⟨Z1792,(R (R Z6843 u28 28) u68 68),Z1792,Z1792⟩,⟨(R u20 Z2676 20),Z7678,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3786⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z6176,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1987 7),(R Z6997 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57),(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5307 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6498,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u47 47) u61 61),Z7274,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u29 Z618 29),Z5761,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1649,(R Z6760 u68 68),Z1649,Z1649⟩,⟨(R Z2582 u58 58),Z7517,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3591⟩,⟨⟨(R Z809 u76 76),(R Z5976 u68 68),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1836,(R Z6883 u68 68),Z1836,Z1836⟩,⟨Z2723,(R Z7736 u28 28),Z2723,Z2723⟩,Z3864⟩,⟨⟨Z1080,Z6252,Z1080,Z1080⟩,⟨Z2052,Z7064,Z2052,Z2052⟩,(R u121 Z2961 121),(R (R Z4890 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5650 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1388 91),(R Z6556 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u62 Z2367 62),Z7346,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3359⟩,⟨⟨Z680,Z5779,Z680,Z680⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6788 u68 68),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2632,Z7557,Z2632,Z2632⟩,Z3647⟩,⟨⟨Z864,(R Z6022 u68 68),Z864,Z864⟩,⟨(R Z1894 u5 5),Z6918,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u62 Z2781 62),Z7787,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1116,Z6332,Z1116,Z1116⟩,⟨Z2083,Z7093,Z2083,Z2083⟩,(R u121 Z3055 121),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5036,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),Z6394,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z2177 98),Z7156,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3123⟩,⟨⟨(R u65 Z422 65),(R (R Z5695 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1563,Z6694,Z1563,Z1563⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7447 u28 28),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3443⟩,⟨⟨(R u7 Z722 7),Z5841,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1757 98),(R Z6818 u68 68),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2660,Z7616,Z2660,Z2660⟩,Z3735⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6124,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u98 Z1951 98),Z6967,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2863,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5271,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1210,Z6448,Z1210,Z1210⟩,⟨(R Z2268 u12 12),Z7204,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3211⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5731,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1633,(R (R Z6738 u28 28) u68 68),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z7500,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3524⟩,⟨⟨(R Z784 u12 12),(R (R Z5866 u56 56) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1814 u67 67),(R Z6849 u68 68),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u20 Z2686 20),(R Z7692 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3830⟩,⟨⟨(R u29 Z1038 29),Z6190,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2007 71),Z7027,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2949 121),(R (R Z4864 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5609,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),Z6510,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2334 111),Z7294,(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5766,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1653,(R Z6767 u68 68),Z1653,Z1653⟩,⟨(R u98 Z2589 98),(R Z7524 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3610⟩,⟨⟨(R u1 Z817 1),(R Z5984 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1846 98),Z6887,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2757,(R Z7752 u28 28),Z2757,Z2757⟩,Z3874⟩,⟨⟨(R Z1098 u30 30),Z6272,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,Z7071,Z2058,Z2058⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4897 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5656,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1392 91),Z6576,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2431 111),(R Z7355 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3380⟩,⟨⟨Z686,Z5785,Z686,Z686⟩,⟨(R u65 Z1703 65),(R Z6794 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,Z7566,Z2640,Z2640⟩,Z3665⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z6032,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1899,Z6925,Z1899,Z1899⟩,⟨(R u126 Z2803 126),Z7826,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1123,Z6352,Z1123,Z1123⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7103,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R (R Z3092 u58 58) u64 64),Z4994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33047 ok33047)
