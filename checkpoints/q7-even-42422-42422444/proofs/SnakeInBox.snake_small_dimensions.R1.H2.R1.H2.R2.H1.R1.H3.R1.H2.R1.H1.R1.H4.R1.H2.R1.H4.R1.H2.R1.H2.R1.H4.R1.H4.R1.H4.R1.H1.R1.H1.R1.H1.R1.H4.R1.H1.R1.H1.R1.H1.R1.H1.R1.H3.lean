import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822257242551085383708) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1035945568885276758) (lf 1368103) (lf 1368103)) (lf 7449731147) (lf 3318163)) (node (node (lf 1433745) (lf 1035953265466703912) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 936849887495585812) (lf 11879702695) (lf 11879702695)) (lf 122609976631447) (lf 3293511)) (node (node (lf 84023517438318590189256710) (lf 1053958868151468084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 127554355527716) (lf 105015911211163) (lf 105015911211163)) (lf 1603338648727093284) (lf 3408255)) (node (node (lf 87971467575444) (lf 119860458373196) (lf 87971467575444) (lf 87971467575444)) (node (lf 1646665) (lf 14899675230) (lf 1646665) (lf 1646665)) (lf 7449960551) (lf 983051))) (node (node (node (lf 872488965) (lf 8412670146501176623132) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 828750301493461000) (lf 57727112241189) (lf 57727112241189)) (lf 53331750412361) (lf 3211535)) (node (node (lf 3288604689) (lf 116559775957036) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 855785094336987158) (lf 11879686289) (lf 11879686289)) (lf 1558297154224209946) (lf 3424597)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732412989545260630046) (lf 122056931524646) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 135805324288199) (lf 10469212167)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (node (lf 127557309112518) (lf 13959299140) (lf 127557309112518) (lf 127557309112518)) (lf 16040927441) (lf 9060679776))) (node (node (node (lf 1630343) (lf 128649974415400) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 891813890416492552) (lf 129204227498147) (lf 129204227498147)) (lf 5839151171) (lf 3277083)) (node (node (lf 1812127763) (lf 963870381587218484) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 999900282681540634) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6376087639) (lf 3514795)) (node (node (lf 828750302635278484) (lf 112162668904506) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235375299) (lf 855785096081817648) (lf 15235375299) (lf 15235375299)) (lf 66527500755045) (lf 1105972)) (node (node (lf 88521223381137) (lf 15704457322) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206375243971) (lf 130855440597066) (lf 129206375243971) (lf 129206375243971)) (lf 2023603) (lf 117657945423896))) (node (node (node (lf 614411) (lf 15704342568) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 101164465553420) (lf 95119232770189) (lf 95119232770189)) (lf 186922681647124) (lf 3326251)) (node (node (lf 46732801187861) (lf 15704342580) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 130852622024736) (lf 135802505322647) (lf 135802505322647)) (lf 7181492323) (lf 3359091)) (node (node (lf 837756402579759250) (lf 1026922976333529146) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 98531217785703672605851654) (lf 1071961177267748926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1925227) (lf 13422878792)) (node (node (lf 12013854883) (lf 112158239883340) (lf 12013854883) (lf 12013854883)) (lf 1495239061920104516) (lf 16577781975) (lf 85765396955164)))) (node (node (node (node (lf 548869) (lf 109961632350236) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1053959968602800214) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027448523) (lf 3383707)) (node (node (lf 1695879) (lf 954857684640104492) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 122055723565076) (lf 12819226795) (lf 12819226795)) (lf 1108007568553951430) (lf 3244363)) (node (node (lf 118207768879251) (lf 1026938369496236084) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155389082) (lf 96768163708966) (lf 104466155389082) (lf 104466155389082)) (lf 15369781412) (lf 1105931)) (node (node (lf 1302559) (lf 128656551526476) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 1071978769453793374) (lf 57729796874311) (lf 57729796874311)) (lf 7449927759) (lf 109960223260744))) (node (node (node (lf 1409392645) (lf 8043744272225569259548) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 90169080578056) (lf 26940786647049) (lf 26940786647049)) (lf 12396576851988690042896) (lf 3326223)) (node (node (lf 10805715085) (lf 125355869110316) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 999900282413105174) (lf 3959857203) (lf 3959857203)) (lf 120410684874907) (lf 3424599)) (node (node (lf 1261025489527668744) (lf 116560447045686) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015844192414) (lf 8781650069469870669862) (lf 105015844192414) (lf 105015844192414)) (lf 127008828350631) (lf 963856091224653852)) (node (node (lf 12819095707) (lf 125358956118106) (lf 12819095707) (lf 12819095707)) (node (lf 1044949476249747592) (lf 15972810820) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040730801) (lf 8043483061248158040088))) (node (node (node (lf 79790579942186610048679940) (lf 963872580610506792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 1044936277747367944) (lf 129205167022243) (lf 129205167022243)) (lf 14698586323) (lf 3211553)) (node (node (lf 12013707411) (lf 102261024309300) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 828759099197227040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610177982622) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 12483035194) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 11811717168) (lf 46734412161093) (lf 46734412161093)) (lf 66527500754985) (lf 116557292929076)) (node (node (lf 88521156264080) (lf 963880277863219272) (lf 88521156264080) (lf 88521156264080)) (node (lf 129207314800843) (lf 127557308317776) (lf 129207314800843) (lf 129207314800843)) (lf 135255098540210) (lf 128653061865496))) (node (node (node (lf 81000834017446539126980612) (lf 1035937872303685672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119165653132) (lf 999900281742016524) (lf 95119165653132) (lf 95119165653132)) (lf 14295908500) (lf 3309875)) (node (node (lf 117108525670547) (lf 963880277192015924) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 8560036937906308562980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369789635) (lf 3375481)) (node (node (lf 981886983952621714) (lf 1053944575440011322) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 127007083520195) (lf 1507396) (lf 127007083520195) (lf 127007083520195)) (lf 1630363545429098570) (lf 14227767307)) (node (node (lf 8338730055520019054755) (lf 8412679184486756958292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13960323274) (lf 206716307161192) (lf 7822194192156302082076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857237147676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 119854821277786) (lf 127005875364007) (lf 127005875364007)) (lf 13893198023) (lf 3293449)) (node (node (lf 927837191354318982) (lf 100067101294636) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 7010483406417541988374) (lf 16040583343) (lf 16040583343)) (lf 1108007568553853078) (lf 3457357)) (node (node (lf 118209782145171) (lf 1053962166686400564) (lf 118209782145171) (lf 118209782145171)) (node (lf 483357) (lf 12349390886) (lf 483357) (lf 483357)) (lf 61029942616103) (lf 837753102634795032)) (node (node (lf 6375612447) (lf 14227865684) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 108864402407486) (lf 44535120437257) (lf 44535120437257)) (lf 16040943823) (lf 116557293027412))) (node (node (node (lf 1105927) (lf 981879282806915112) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331929636) (lf 828753600028393480) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14027432137) (lf 3211543)) (node (node (lf 11879456905) (lf 8043681230626878980140) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 999881586957123606) (lf 12550856883) (lf 12550856883)) (lf 120410617757850) (lf 3440987)) (node (node (lf 101715631349911) (lf 125356540198966) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 999900283755282474) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 109960223064104)) (node (node (lf 14966841503) (lf 15301640288) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 122059079008326) (lf 58829979639883) (lf 58829979639883)) (lf 1712305) (lf 10200875032))) (node (node (node (lf 83572548509830) (lf 13422362664) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053944578930204834) (lf 8560181037701221892104) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430134467) (lf 3260711)) (node (node (lf 14161207443) (lf 13422362676) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 12349341728) (lf 105015777091751) (lf 105015777091751)) (lf 193520556818512) (lf 3391851)) (node (node (lf 120407194837147) (lf 12483231802) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 130853695766576) (lf 55531042086981) (lf 55531042086981)) (lf 57731139051561) (lf 126452897726516)) (node (node (lf 2886000675) (lf 1035937873511891016) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398221003) (lf 130857453863016) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8121147479) (lf 8043681219631762702360))) (node (node (node (lf 112711552868493) (lf 112158239719464) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 127552744914956) (lf 3288719399) (lf 3288719399)) (lf 1761367) (lf 3391803)) (node (node (lf 116558702747794) (lf 963882476215304244) (lf 116558702747794) (lf 116558702747794)) (node (lf 12416630936) (lf 8560081973902582349860) (lf 12416630936) (lf 12416630936)) (lf 15504007331) (lf 3473785)) (node (node (lf 18143888187405) (lf 119860189937736) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151171) (lf 999907981276201030) (lf 118211393151171) (lf 118211393151171)) (lf 131407411962027) (lf 1106016)) (node (node (lf 55528357437477) (lf 1026937269984690260) (lf 55528357437477) (lf 55528357437477)) (lf 13960323212) (lf 7449862207) (lf 954848888547082268)))) (node (node (node (node (lf 1335443) (lf 128653330300956) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1035953266674679908) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16040714439) (lf 3260685)) (node (node (lf 5435957261) (lf 8412553061706957799468) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 828753600967917590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 52232909840411) (lf 3244369)) (node (node (lf 7896026202252887867526) (lf 8053850164) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 11140628518) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798918) (lf 981868290710913048)) (node (node (lf 4228112407) (lf 14228062292) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035271) (lf 127556100358206) (lf 128107132035271) (lf 128107132035271)) (lf 131407411994831) (lf 117656804851798))) (node (node (node (lf 581639) (lf 116553870114856) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 828759097586614280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728595) (lf 3326231)) (node (node (lf 7674638256168252833928) (lf 8634058105779951190060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 130851950936086) (lf 12550824083) (lf 12550824083)) (lf 6510338139) (lf 3375457)) (node (node (lf 101715094446217) (lf 918834387595395126) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624729795) (lf 122057199960106) (lf 13624729795) (lf 13624729795)) (lf 9076843046387410583718) (lf 9060679720)) (node (node (lf 53328528777241) (lf 126459138850916) (lf 53328528777241) (lf 53328528777241)) (node (lf 113813212455107) (lf 8781650087062056714310) (lf 113813212455107) (lf 113813212455107)) (lf 811059) (lf 1035911484024455192))) (node (node (node (lf 900803498022609030) (lf 14630469672) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131661) (lf 130851011411976) (lf 26941055131661) (lf 26941055131661)) (lf 8043744303020015894674) (lf 3457321)) (node (node (lf 1220629) (lf 14630469684) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 10737975328) (lf 105015642841255) (lf 105015642841255)) (lf 6913040483) (lf 3285391)) (node (node (lf 102815008776339) (lf 8412679170193105797178) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 936853188446388286) (lf 1630279) (lf 1630279)) (lf 128108608659657) (lf 12483354682)) (node (node (lf 11476967587) (lf 963882476886474828) (lf 11476967587) (lf 11476967587)) (lf 44535388921925) (lf 974903) (lf 8043744270026546003992))) (node (node (node (lf 112161729937549) (lf 117654187327528) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228243495) (lf 828750302298767380) (lf 4228243495) (lf 4228243495)) (lf 12618104422856248672278) (lf 3162439)) (node (node (lf 47832447000599) (lf 963886874261880884) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 1044936279626416164) (lf 1531963) (lf 1531963)) (lf 57731139018789) (lf 3219847)) (node (node (lf 88521223397517) (lf 128656283091016) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486430125394151096454) (lf 13557497930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 130857656139946) (lf 15704342535)) (node (node (lf 11544076450) (lf 8412697199984778100822) (lf 11544076450) (lf 11544076450)) (lf 6376005711) (lf 3187075) (lf 1053928081825628188))))) (node (node (node (node (node (lf 90117) (lf 7896044218846057807900) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 117655798022230) (lf 56628540153895) (lf 56628540153895)) (lf 6375989319) (lf 3350935)) (node (node (lf 1695889) (lf 125352379449384) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 12349243412) (lf 12819243183) (lf 12819243183)) (lf 135804653068487) (lf 3342663)) (node (node (lf 84023517546408279848181766) (lf 116556286296116) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 130852890460196) (lf 102816351084699) (lf 102816351084699)) (lf 128108474425509) (lf 3441023)) (node (node (lf 87971467575436) (lf 13690994764) (lf 87971467575436) (lf 87971467575436)) (node (lf 44535120453701) (lf 15570763880) (lf 44535120453701) (lf 44535120453701)) (lf 61030076833871) (lf 918844284206678088))) (node (node (node (lf 1409359877) (lf 8486457122796149047324) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 6125057697579801018376) (lf 26940786663433) (lf 26940786663433)) (lf 53331750395977) (lf 3244303)) (node (node (lf 5436088337) (lf 117659287601196) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 101165136642070) (lf 97318457409680) (lf 97318457409680)) (lf 1558295504352788506) (lf 3473749)) (node (node (lf 13745439023113) (lf 837769594302578742) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911309487) (lf 127554489745446) (lf 105015911309487) (lf 105015911309487)) (lf 128108608413863) (lf 10470088732)) (node (node (lf 12819112095) (lf 128657222615126) (lf 12819112095) (lf 12819112095)) (node (lf 114362699792520) (lf 1071971067906097220) (lf 114362699792520) (lf 114362699792520)) (lf 16040927409) (lf 126452897874022))) (node (node (node (lf 40134925950981) (lf 8053489704) (lf 40134925950981) (lf 40134925950981)) (node (lf 129205167038635) (lf 936849886690279432) (lf 129205167038635) (lf 129205167038635)) (lf 5839151123) (lf 3293467)) (node (node (lf 3422773267) (lf 1026920777309929524) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 122056126218266) (lf 1499191) (lf 1499191)) (lf 122610245099727) (lf 3375461)) (node (node (lf 828750302635278472) (lf 116560715481146) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1017928978064261315) (lf 12349472816) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 57731273498697) (lf 425995)) (node (node (lf 88521290514584) (lf 7822338331533634011208) (lf 88521290514584) (lf 88521290514584)) (node (lf 129207314784459) (lf 8560289160376162697290) (lf 129207314784459) (lf 129207314784459)) (lf 1859795) (lf 119856968712216))) (node (node (node (lf 1155085) (lf 983080) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 909828289194442764) (lf 97318390243469) (lf 97318390243469)) (lf 1531270608053633044) (lf 3178801)) (node (node (lf 83417800140907063963435012) (lf 983092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 6494001601647080685604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7181459523) (lf 3391859)) (node (node (lf 981871590655615122) (lf 1035930175722487866) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 98531217821735768226848774) (lf 108863999754308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 61030076801099) (lf 13690830855)) (node (node (lf 15235080355) (lf 1026932873280389196) (lf 15235080355) (lf 15235080355)) (lf 1495237412451287052) (lf 16577781943) (lf 10469310492)))) (node (node (node (node (lf 286731) (lf 112160655638556) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1026940568519573594) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027448519) (lf 3178761)) (node (node (lf 1433759) (lf 94564442865708) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 127553281785876) (lf 16040452267) (lf 16040452267)) (lf 999917328870719638) (lf 3293515)) (node (node (lf 100615985504407) (lf 117655797940276) (lf 100615985504407) (lf 100615985504407)) (node (lf 102816283967642) (lf 8560081975002093977638) (lf 102816283967642) (lf 102816283967642)) (lf 15571132580) (lf 9060679691)) (node (node (lf 2214846491) (lf 13691191372) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 1071984267011932264) (lf 44535120453641) (lf 44535120453641)) (lf 7449927727) (lf 1035937874518523976))) (node (node (node (lf 4630618117) (lf 963856088607408156) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 8560027915313891016712) (lf 57727649128485) (lf 57727649128485)) (lf 12396644407632502259728) (lf 3178773)) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1044936278686892054) (lf 3959873587) (lf 3959873587)) (lf 122060489244874) (lf 3490135)) (node (node (lf 88520954929301) (lf 117659958689846) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015844126878) (lf 8781695105466144456742) (lf 105015844126878) (lf 105015844126878)) (lf 135805726941383) (lf 85770967646236)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (node (lf 127557309112456) (lf 1044957166320730180) (lf 127557309112456) (lf 127557309112456)) (lf 1908945) (lf 8412417942723020161048))) (node (node (node (lf 79791760533807327459983364) (lf 102261024309288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654370) (lf 104462731952136) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295916739) (lf 3244321)) (node (node (lf 14161191059) (lf 1026922976333217844) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 855785095008075808) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610177917086) (lf 3506533)) (node (node (lf 85232590831888008332066826) (lf 125356808634426) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 108863462883376) (lf 55530505183301) (lf 55530505183301)) (lf 57731273269289) (lf 117656804573236)) (node (node (lf 1335331) (lf 981894677983346760) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 130855843250256) (lf 129207314768067) (lf 129207314768067)) (lf 2023543) (lf 10201530392))) (node (node (node (lf 81000834017453136398098442) (lf 109959216431144) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634421388) (lf 104463000387596) (lf 96768634421388) (lf 96768634421388)) (lf 14295908500) (lf 3391797)) (node (node (lf 117108525703317) (lf 1035937872303685684) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 8781397866791225835556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369789603) (lf 3408249)) (node (node (lf 1286173) (lf 112163608428616) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 122058139484228) (lf 118211393167559) (lf 118211393167559)) (lf 1630363545429098538) (lf 14362402902)) (node (node (lf 1351717) (lf 963886876543598676) (lf 1351717) (lf 1351717)) (lf 114362968260748) (lf 206716307161192) (lf 8412490002516081475612)))) (node (node (node (node (lf 1204359) (lf 10469769244) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 1035947769116541018) (lf 819750800901554310) (lf 819750800901554310)) (lf 14966972619) (lf 3178765)) (node (node (lf 1140957193) (lf 819749696624312364) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 8191075027137100775446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798001593970114710) (lf 3490125)) (node (node (lf 118209782210711) (lf 119854821228596) (lf 118209782210711) (lf 118209782210711)) (node (lf 434221) (lf 1044936279760633894) (lf 434221) (lf 434221)) (lf 57731273252903) (lf 10201653272)) (node (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 111063425695806) (lf 57729259970569) (lf 57729259970569)) (lf 16040943791) (lf 116557293224020))) (node (node (node (lf 73735) (lf 94564442800168) (lf 73735) (lf 73735)) (node (lf 10920940892388331913224) (lf 91268592222216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14027432081) (lf 3227927)) (node (node (lf 14026940553) (lf 8043744281021662281772) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 108861718052886) (lf 12282388643) (lf 12282388643)) (lf 999919527894007962) (lf 3473755)) (node (node (lf 101715094462601) (lf 126456051843126) (lf 101715094462601) (lf 101715094462601)) (node (lf 4765294659) (lf 104465013653546) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394310) (lf 117656804573224)) (node (node (lf 8191210140627843104918) (lf 15435874400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99739700883462732043010058) (lf 127556637229126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857454665904) (lf 94568200896536))) (node (node (node (lf 900803498022609030) (lf 13690830888) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1053944579064422562) (lf 114358336749576) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14430134419) (lf 3309863)) (node (node (lf 12013756563) (lf 13690830900) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 999900283084193824) (lf 105015777091735) (lf 105015777091735)) (lf 193520556818464) (lf 3441003)) (node (node (lf 102814874558611) (lf 918836585008037946) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505150469) (lf 104465953226814) (lf 55530505150469) (lf 55530505150469)) (lf 66527500509225) (lf 128651921014836)) (node (node (lf 3422871587) (lf 1053952272021405768) (lf 3422871587) (lf 3422871587)) (node (lf 1053962173263995074) (lf 8781695136252470034526) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8121147447) (lf 900803494800850968))) (node (node (node (lf 112711552966797) (lf 981901273039798312) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 130851279847436) (lf 7449485359) (lf 7449485359)) (lf 47834326425623) (lf 3277119)) (node (node (lf 116558702772373) (lf 981896874993221684) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416630936) (lf 855785095276511268) (lf 12416630936) (lf 12416630936)) (lf 15772442819) (lf 3506553)) (node (node (lf 2214830101) (lf 13422559304) (lf 2214830101) (lf 2214830101)) (node (lf 127008023044291) (lf 1044943977549987910) (lf 127008023044291) (lf 127008023044291)) (lf 131407411765419) (lf 786443)) (node (node (lf 55528894308389) (lf 8634103163766457532500) (lf 55528894308389) (lf 55528894308389)) (lf 1695823) (lf 210014640652382) (lf 85768349843484)))) (node (node (node (node (lf 1597587) (lf 10469965852) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 828743704423596040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040845519) (lf 3293453)) (node (node (lf 2214731785) (lf 8486340038001930223660) (lf 2214731785) (lf 2214731785)) (node (lf 1369121227842879504) (lf 7010528442413815775254) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 50033349713947) (lf 3342673)) (node (node (lf 7896026205551489900678) (lf 125352379449396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341815) (lf 108862791794726) (lf 4228341815) (lf 4228341815)) (lf 108203214782563847118798886) (lf 83571944390680)) (node (node (lf 6375596055) (lf 119861129461846) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 130854635290686) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994799) (lf 119855828107354))) (node (node (node (lf 1122439) (lf 119852807651368) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 8560081958509419560968) (lf 102816082665643) (lf 102816082665643)) (lf 5839167571) (lf 3490073)) (node (node (lf 1204243) (lf 1026915279752134700) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 8560289131788860375062) (lf 837769598262853778) (lf 837769598262853778)) (lf 6510338135) (lf 3408225)) (node (node (lf 101715631349897) (lf 963870383869182006) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161600707) (lf 127554758180906) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266164902) (lf 11543085067)) (node (node (lf 53328528744465) (lf 128658162139236) (lf 53328528744465) (lf 53328528744465)) (node (lf 120410416455883) (lf 8781695123058330501190) (lf 120410416455883) (lf 120410416455883)) (lf 1666396739890462770) (lf 102264782405656))) (node (node (node (lf 106507) (lf 786472) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 8781695088973470040072) (lf 26941055082509) (lf 26941055082509)) (lf 1744981) (lf 3162411)) (node (node (lf 29139004497941) (lf 786484) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 108862389141536) (lf 105015642841239) (lf 105015642841239)) (lf 7181475939) (lf 3309935)) (node (node (lf 120407194820755) (lf 8634040099078023069754) (lf 120407194820755) (lf 120407194820755)) (node (lf 47833655337027) (lf 12752191550) (lf 47833655337027) (lf 47833655337027)) (lf 15638257865) (lf 12482723851)) (node (node (lf 12013838499) (lf 8412679180088710447180) (lf 12013838499) (lf 12013838499)) (lf 44535388921869) (lf 7986798679) (lf 963853889584152600))) (node (node (node (lf 81605370723245044590002182) (lf 119853210615848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 87970862596116) (lf 7449468967) (lf 7449468967)) (lf 12618104419007622332438) (lf 3211591)) (node (node (lf 47832446984211) (lf 116554675683380) (lf 47832446984211) (lf 47832446984211)) (node (lf 11584834533905444192282) (lf 1071957877390688292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1603338648727339076) (lf 3416479)) (node (node (lf 86322065875085) (lf 13422755912) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 999910180299456586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130857655943338) (lf 15704580202)) (node (node (lf 15302172834) (lf 8486484176279750525014) (lf 15302172834) (lf 15302172834)) (lf 7449747535) (lf 3195139) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 837755299040804892) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 8634103164865969160278) (lf 56628540203047) (lf 56628540203047)) (lf 7449731143) (lf 3514795)) (node (node (lf 1302663) (lf 126451891093544) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 999900282278887444) (lf 16040468655) (lf 16040468655)) (lf 122609976533143) (lf 3457353)) (node (node (lf 87421443301523) (lf 981902372551442484) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466155454634) (lf 8781695104366632828964) (lf 104466155454634) (lf 104466155454634)) (lf 15571132642) (lf 3473791)) (node (node (lf 86321998758028) (lf 125358016593996) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259987013) (lf 15973417070) (lf 57729259987013) (lf 57729259987013)) (lf 61030076833839) (lf 963880280480464968))) (node (node (node (lf 2483101701) (lf 8634031075386093895708) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 6493992579054663139336) (lf 57727649128487) (lf 57727649128487)) (lf 53331750395921) (lf 3260687)) (node (node (lf 5436219409) (lf 119858310889516) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 891813891356016662) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 3490133)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309471) (lf 130853024677926) (lf 105015911309471) (lf 105015911309471)) (lf 131407143526599) (lf 10469212171)) (node (node (lf 14966595743) (lf 14362280022) (lf 14966595743) (lf 14966595743)) (node (lf 1044949476249747592) (lf 14898937924) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1958097) (lf 85772107743256))) (node (node (node (lf 40134926016521) (lf 12214255656) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082649251) (lf 12349145096) (lf 102816082649251) (lf 102816082649251)) (lf 6107586579) (lf 3326235)) (node (node (lf 10134659219) (lf 100063611633716) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 130852219371546) (lf 34638307680279) (lf 34638307680279)) (lf 122610245099679) (lf 3391845)) (node (node (lf 828750302635262088) (lf 117660227125306) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 55530236715075) (lf 1044936280431722544) (lf 55530236715075) (lf 55530236715075)) (lf 57731273498665) (lf 109960223064116)) (node (node (lf 88521290514576) (lf 918844283200045128) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410416439491) (lf 8781650089261079969866) (lf 120410416439491) (lf 120410416439491)) (lf 1859763) (lf 10201333784))) (node (node (node (lf 80999653353768227677749252) (lf 109957605818408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470564) (lf 936849886958714892) (lf 96768634470564) (lf 96768634470564)) (lf 186922681532436) (lf 3244337)) (node (node (lf 86321931657363) (lf 918844280247222324) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 828753601907441700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504023779) (lf 3424627)) (node (node (lf 981886983952629915) (lf 1053944574500405306) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 98531217821735768159698950) (lf 111063023042628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076801067) (lf 13691314252)) (node (node (lf 12013887651) (lf 8043744303011894837332) (lf 12013887651) (lf 12013887651)) (lf 1495239061920055308) (lf 16577650871) (lf 954848888546983964)))) (node (node (node (node (lf 286739) (lf 116558702215196) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 1035947767908532314) (lf 127005338427555) (lf 127005338427555)) (lf 14966989007) (lf 3211529)) (node (node (lf 1695903) (lf 1026915279751774252) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 130851816718356) (lf 12819226791) (lf 12819226791)) (lf 1108007568553951382) (lf 3342667)) (node (node (lf 118208171548823) (lf 119853210615860) (lf 118208171548823) (lf 118208171548823)) (node (lf 483381) (lf 855785095410728998) (lf 483381) (lf 483381)) (lf 1892455) (lf 702645113813434392)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 909831583300091966) (lf 57729259986953) (lf 57729259986953)) (lf 13503516619794991923246) (lf 1053952273028038728))) (node (node (node (lf 4630683653) (lf 981870487116922908) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 8781388844198808289288) (lf 57727112224777) (lf 57727112224777)) (lf 14027448525) (lf 3227925)) (node (node (lf 14026940557) (lf 128654404042796) (lf 14026940557) (lf 14026940557)) (node (lf 3691405331) (lf 104463671476246) (lf 3691405331) (lf 3691405331)) (lf 122060489244826) (lf 3359067)) (node (node (lf 101715094462613) (lf 119858981978166) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015575691422) (lf 855785095679164458) (lf 105015575691422) (lf 105015575691422)) (lf 135805726941351) (lf 327687)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 8560199086184591867974) (lf 1663051) (lf 1663051)) (lf 1908913) (lf 8486204919017992585240))) (node (node (node (lf 79791760605864921497911300) (lf 1035930175722176552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981860438178) (lf 9127362568) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14295916691) (lf 3162407)) (node (node (lf 10403111059) (lf 1035930175722176564) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 101165807730720) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 122609909481630) (lf 3457383)) (node (node (lf 87421711769747) (lf 126456320278586) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 122057602613296) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 119855827861556)) (node (node (lf 2617548835) (lf 8486529204579442917448) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 127558247841886) (lf 981897982156300482) (lf 981897982156300482)) (lf 991351) (lf 7527172385566955733016))) (node (node (node (lf 95118293082253) (lf 954875276826345512) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 9395798028) (lf 1433647) (lf 1433647)) (lf 14295908500) (lf 3359031)) (node (node (lf 85772108734610) (lf 109959216431156) (lf 85772108734610) (lf 85772108734610)) (node (lf 9076653868811560468630) (lf 828759099465662500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772475619) (lf 3424633)) (node (node (lf 18143888236557) (lf 116561655005256) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486189767) (lf 936857586492899398) (lf 127007486189767) (lf 127007486189767)) (lf 1630361895557480490) (lf 14630838362)) (node (node (lf 55528894275619) (lf 981901273442500692) (lf 55528894275619) (lf 55528894275619)) (lf 114362968260748) (lf 25233924214) (lf 8486276978811053899804)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 125352379449440) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16040714443) (lf 3195149)) (node (node (lf 2214731789) (lf 102266124582956) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8781370837496880168982) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3178833)) (node (node (lf 6715326495144419672198) (lf 125351037239348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 434205) (lf 1071957877524906022) (lf 434205) (lf 434205)) (lf 61029808136231) (lf 900803497418096664)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 114361960628286) (lf 57729796874249) (lf 57729796874249)) (lf 16040911055) (lf 981902375571374166))) (node (node (node (lf 188423) (lf 426024) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 8560036922513145774088) (lf 1400875) (lf 1400875)) (lf 14027399313) (lf 3277079)) (node (node (lf 11879587985) (lf 963864884700430380) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 122055857782806) (lf 12282388627) (lf 12282388627)) (lf 1826911) (lf 3490139)) (node (node (lf 88520954912905) (lf 128655075131446) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 8560181056392919564330) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266394278) (lf 9060483112)) (node (node (lf 1318945) (lf 15704342624) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 130855172161606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974947) (lf 10200973336))) (node (node (node (lf 109960827576454) (lf 14227767336) (lf 109960827576454) (lf 109960827576454)) (node (lf 1417261) (lf 122054918258696) (lf 1417261) (lf 1417261)) (lf 14698569923) (lf 3326247)) (node (node (lf 14161240211) (lf 14227767348) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 1044936279357980704) (lf 135802505339063) (lf 135802505339063)) (lf 193520556703776) (lf 3457387)) (node (node (lf 120407060603027) (lf 8634031091878768312378) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 891817192172601406) (lf 55531042021381) (lf 55531042021381)) (lf 13282128667113555558440) (lf 12214919222)) (node (node (lf 6644097059) (lf 8412670172889455689804) (lf 6644097059) (lf 6644097059)) (lf 1053962173398212802) (lf 974951) (lf 8412670144302153367576))) (node (node (node (lf 94568470151309) (lf 1053958868151468072) (lf 94568470151309) (lf 94568470151309)) (node (lf 3154468903) (lf 8560289126291302236172) (lf 3154468903) (lf 3154468903)) (lf 52232641372183) (lf 3350935)) (node (node (lf 1237015) (lf 112156629106740) (lf 1237015) (lf 1237015)) (node (lf 12416630936) (lf 891813892295540772) (lf 12416630936) (lf 12416630936)) (lf 15772442787) (lf 3539321)) (node (node (lf 1946329101) (lf 125357748158536) (lf 1946329101) (lf 1946329101)) (node (lf 127008023109831) (lf 1071965575314260038) (lf 127008023109831) (lf 127008023109831)) (lf 129207851638955) (lf 15301640203)) (node (node (lf 55528894341157) (lf 1026937271326900308) (lf 55528894341157) (lf 55528894341157)) (lf 5436465227) (lf 210014640652350) (lf 1026906483658752028)))) (node (node (node (node (lf 1597603) (lf 7527172387765978988572) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 828744803935240200) (lf 26940786663461) (lf 26940786663461)) (lf 8781650092566125297862) (lf 3326221)) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842846736) (lf 8191120063133374562326) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1558297154224275530) (lf 3375445)) (node (node (lf 7896026205551422750854) (lf 126451891093556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 8191246172719034187814) (lf 4228309039) (lf 4228309039)) (lf 128108608643239) (lf 85770967089180)) (node (node (lf 6375858207) (lf 14362083414) (lf 6375858207) (lf 6375858207)) (node (lf 128106595147913) (lf 13288128580) (lf 128106595147913) (lf 128106595147913)) (lf 1076488969238724782) (lf 125353386082400))) (node (node (node (lf 1237127) (lf 6442876968) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 855785093397463048) (lf 129204361732267) (lf 129204361732267)) (lf 6107603027) (lf 3162395)) (node (node (lf 1543675923) (lf 1035922479141093420) (lf 1543675923) (lf 1543675923)) (node (lf 3557187621) (lf 101165405077530) (lf 3557187621) (lf 3557187621)) (lf 6510338127) (lf 3440993)) (node (node (lf 6789122479188201341064) (lf 1026920777310273590) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235342531) (lf 130853293113386) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 900814492534374444)) (node (node (lf 10625473221738958618640) (lf 15301804132) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129206509478091) (lf 8191291228506517274698) (lf 129206509478091) (lf 129206509478091)) (lf 2023651) (lf 109961363914776))) (node (node (node (lf 221195) (lf 15301640232) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 828750301761896460) (lf 97318390292645) (lf 97318390292645)) (lf 46734814781461) (lf 3244331)) (node (node (lf 46731190542357) (lf 15301640244) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 122056528871456) (lf 100617327796375) (lf 100617327796375)) (lf 6778806339) (lf 3342703)) (node (node (lf 120409073901723) (lf 981886979791339578) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630687899719) (lf 999903583229689918) (lf 56630687899719) (lf 56630687899719)) (lf 15638241481) (lf 900822189115768890)) (node (node (lf 15235063971) (lf 963882478497087564) (lf 15235063971) (lf 15235063971)) (lf 42336231399437) (lf 7986798647) (lf 981868288093667352))) (node (node (node (lf 1187975) (lf 125351037239336) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 828753600833699860) (lf 7449600047) (lf 7449600047)) (lf 12618104422856248573974) (lf 3227975)) (node (node (lf 47832447049751) (lf 1026937269984591924) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276715) (lf 114360215797796) (lf 105015911276715) (lf 105015911276715)) (lf 1603338648727339044) (lf 3359103)) (node (node (lf 88521223348365) (lf 116561923440716) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093574) (lf 13960151120) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 129207784521898) (lf 15704342539)) (node (node (lf 125355869642914) (lf 981902374564741206) (lf 125355869642914) (lf 125355869642914)) (lf 5302214727) (lf 3227907) (lf 8633895967397272535068))))) (node (node (node (node (node (lf 286725) (lf 8633913981795782049820) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 1035945570093285462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449862223) (lf 3547567)) (node (node (lf 1433735) (lf 11543150636) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 114359142055956) (lf 11745452199) (lf 11745452199)) (lf 135804653068439) (lf 3195211)) (node (node (lf 100615582834835) (lf 117654187327540) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454618) (lf 828759099599880230) (lf 104466155454618) (lf 104466155454618)) (lf 127558718603428) (lf 3506559)) (node (node (lf 87971467526284) (lf 126457528238156) (lf 87971467526284) (lf 87971467526284)) (node (lf 40136939708425) (lf 1044957171689521246) (lf 40136939708425) (lf 40136939708425)) (lf 7449960495) (lf 981894678989979720))) (node (node (node (lf 4630585349) (lf 954848890963263516) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 828752500516749320) (lf 57727112241161) (lf 57727112241161)) (lf 53331750363153) (lf 3293455)) (node (node (lf 9731940489) (lf 11543511084) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 12349259798) (lf 3691421747) (lf 3691421747)) (lf 122610245001371) (lf 3359063)) (node (node (lf 18143619751945) (lf 112162400469046) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015844192430) (lf 8560289140584953397286) (lf 105015844192430) (lf 105015844192430)) (lf 131407143526567) (lf 954848891969896476)) (node (node (lf 10671579287) (lf 14630518874) (lf 10671579287) (lf 10671579287)) (node (lf 127556839325832) (lf 15570108484) (lf 127556839325832) (lf 127556839325832)) (lf 1958065) (lf 7526974227183351070744))) (node (node (node (lf 40134926082057) (lf 12482723880) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 999900281473581064) (lf 129205167055019) (lf 129205167055019)) (lf 14430150867) (lf 3178785)) (node (node (lf 10403094675) (lf 12482723892) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 828753601639006240) (lf 34638307581975) (lf 34638307581975)) (lf 122610177982670) (lf 3424613)) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 104465416306736) (lf 55530505150531) (lf 55530505150531)) (lf 66527500755017) (lf 112159246352436)) (node (node (lf 88521290481808) (lf 954873080219074632) (lf 88521290481808) (lf 88521290481808)) (node (lf 129206509461699) (lf 122059750096976) (lf 129206509461699) (lf 129206509461699)) (lf 1728691) (lf 125354526933016))) (node (node (node (lf 81000833945388945089052676) (lf 1026930672914726952) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634470540) (lf 12349177868) (lf 96768634470540) (lf 96768634470540)) (lf 1745106) (lf 3309873)) (node (node (lf 117108257235091) (lf 954873077803057204) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 91270471270436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772459235) (lf 3252619)) (node (node (lf 981886983818403986) (lf 1035930176930496570) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 118210990497987) (lf 114361557975108) (lf 118210990497987) (lf 118210990497987)) (lf 61030076604459) (lf 14228185172)) (node (node (lf 15235113123) (lf 963886874932985940) (lf 15235113123) (lf 15235113123)) (lf 114912724082829) (lf 135805122822326) (lf 94568469331996)))) (node (node (node (node (lf 548899) (lf 117658213859356) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1053962166686449754) (lf 127005875298467) (lf 127005875298467)) (lf 16040730831) (lf 3227913)) (node (node (lf 1695919) (lf 1035922479140732972) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 828750302432985110) (lf 16040452263) (lf 16040452263)) (lf 1108003719927611542) (lf 3391821)) (node (node (lf 118209782161559) (lf 1026940568519524404) (lf 118209782161559) (lf 118209782161559)) (node (lf 483373) (lf 891813892429758502) (lf 483373) (lf 483373)) (lf 61029942616135) (lf 83571943833624)) (node (node (lf 4228128799) (lf 119860995244116) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874309) (lf 12751241278) (lf 57729796874309) (lf 57729796874309)) (lf 16040943847) (lf 109960223457352))) (node (node (node (lf 4630814725) (lf 11543085096) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (lf 14027448521) (lf 3162391)) (node (node (lf 10805715081) (lf 11543707692) (lf 10805715081) (lf 10805715081)) (node (lf 92484965266054652776169490) (lf 8191210135125922136086) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 122060489179290) (lf 3391835)) (node (node (lf 88520954929289) (lf 12214599734) (lf 88520954929289) (lf 88520954929289)) (node (lf 860289795624386718) (lf 12349423658) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407143297191) (lf 327691)) (node (node (lf 14966579351) (lf 14630715482) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 114362497499206) (lf 58829979623499) (lf 58829979623499)) (lf 15638077617) (lf 8633778871607937433624))) (node (node (node (lf 110511187435657) (lf 1053944574500093992) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944579064430763) (lf 108860778528776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14698602707) (lf 3211559)) (node (node (lf 12013723795) (lf 1053944574500094004) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 891813892027105312) (lf 101717107957927) (lf 101717107957927)) (lf 53332689952801) (lf 3342697)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530236715013) (lf 127555160834096) (lf 55530236715013) (lf 55530236715013)) (lf 66527500738601) (lf 9060483124)) (node (node (lf 2885984291) (lf 1026930674257133640) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576194228418) (lf 130856782774366) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 8121147495) (lf 7822320290746845429784))) (node (node (node (lf 112710479126669) (lf 981896874993221672) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 122055186694156) (lf 3288719403) (lf 3288719403)) (lf 1745044) (lf 3522871)) (node (node (lf 116558434312338) (lf 954875276826345524) (lf 116558434312338) (lf 116558434312338)) (node (lf 1515702) (lf 96768029491236) (lf 1515702) (lf 1515702)) (lf 15504007363) (lf 3449251)) (node (node (lf 2214830107) (lf 117661166649416) (lf 2214830107) (lf 2214830107)) (node (lf 127008023060679) (lf 13289062470) (lf 127008023060679) (lf 127008023060679)) (lf 13355938164155175485482) (lf 14630469643)) (node (node (lf 29140078370853) (lf 981901275053113428) (lf 29140078370853) (lf 29140078370853)) (lf 13758972044) (lf 25233924200) (lf 10469408796)))) (node (node (node (node (lf 1597575) (lf 126454307012636) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 128650914381920) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14966972615) (lf 3244301)) (node (node (lf 3288473613) (lf 837764095133827116) (lf 3288473613) (lf 3288473613)) (node (lf 26941055115281) (lf 828752501456273430) (lf 26941055115281) (lf 26941055115281)) (lf 52232909905995) (lf 3211601)) (node (node (lf 7895918115861830975622) (lf 128649974775860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 368669) (lf 104464745218086) (lf 368669) (lf 368669)) (lf 65427854647335) (lf 954846692946640920)) (node (node (lf 6375596059) (lf 128657088397396) (lf 6375596059) (lf 6375596059)) (node (lf 12101532530700077023300) (lf 122058542137406) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16040911023) (lf 1035945571099918422))) (node (node (node (lf 319495) (lf 112155286732840) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8781397851398063046664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 941365585509941392) (lf 3293463)) (node (node (lf 14027071633) (lf 981879283209945132) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 127553416003606) (lf 12550824099) (lf 12550824099)) (lf 53332690034775) (lf 3318163)) (node (node (lf 101715631349909) (lf 12214796342) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033746499) (lf 111062083518506) (lf 5033746499) (lf 5033746499)) (lf 8781695141208057757862) (lf 126452897726504)) (node (node (lf 53328528793625) (lf 983136) (lf 53328528793625) (lf 53328528793625)) (node (lf 99740291233317385788735498) (lf 8560289158177139441734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811091) (lf 1026904284635496472))) (node (node (node (lf 109961364447366) (lf 14362001448) (lf 109961364447366) (lf 109961364447366)) (node (lf 26941055131685) (lf 127552476479496) (lf 26941055131685) (lf 26941055131685)) (lf 14698569875) (lf 3408169)) (node (node (lf 7748434236364146507923) (lf 14362001460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 104464342564896) (lf 135802102669479) (lf 135802102669479)) (lf 1859683) (lf 3506539)) (node (node (lf 120409073885339) (lf 963872581281824826) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926090784102505085681668) (lf 909831590682116158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257893) (lf 963870384875814966)) (node (node (lf 11208532131) (lf 954875279242330188) (lf 11208532131) (lf 11208532131)) (lf 1679437) (lf 974935) (lf 8486457120597125791768))) (node (node (node (lf 112160656195725) (lf 981902372551442472) (lf 112160656195725) (lf 112160656195725)) (node (lf 7449468971) (lf 828744804740546580) (lf 7449468971) (lf 7449468971)) (lf 12618104422856248672326) (lf 3227973)) (node (node (lf 30238650343447) (lf 112158239719476) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515672) (lf 12349374500) (lf 1515672) (lf 1515672)) (lf 1876069) (lf 3187075)) (node (node (lf 88521223397525) (lf 126457259802696) (lf 88521223397525) (lf 88521223397525)) (node (lf 7896134315035445444742) (lf 936859785516154954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130857656139978) (lf 15436144742)) (node (node (lf 125905692565667) (lf 981902372954128470) (lf 125905692565667) (lf 125905692565667)) (lf 5436465223) (lf 210014640521278) (lf 1035913683047710748)))) (node (node (node (node (lf 106663500726406) (lf 918820092333621276) (lf 106663500726406) (lf 106663500726406)) (node (lf 22542605918217) (lf 82472499068936) (lf 22542605918217) (lf 22542605918217)) (lf 1712209) (lf 3162383)) (node (node (lf 5435957257) (lf 112161729380396) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 8191147084731138834454) (lf 11879702701) (lf 11879702701)) (lf 1558297154224275482) (lf 3391829)) (node (node (lf 1253401) (lf 128650914381876) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 114360350015526) (lf 4228309023) (lf 4228309023)) (lf 131407277777063) (lf 819740903148535836)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (node (lf 128107132035209) (lf 13556596804) (lf 128107132035209) (lf 128107132035209)) (lf 1958121) (lf 126452897726560))) (node (node (node (lf 1368199) (lf 126450682724392) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 101164197117960) (lf 102815948431523) (lf 102815948431523)) (lf 6107619411) (lf 3195163)) (node (node (lf 1812111379) (lf 12214255668) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 12349292570) (lf 3557072917) (lf 3557072917)) (lf 6510338079) (lf 3490145)) (node (node (lf 720660063086346376) (lf 109963645616186) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 8560289142783976652842) (lf 14161633475) (lf 14161633475)) (lf 1908841) (lf 425991)) (node (node (lf 88521357631641) (lf 15436021862) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410282221763) (lf 122059347443786) (lf 120410282221763) (lf 120410282221763)) (lf 2023635) (lf 116558433779736))) (node (node (node (lf 352267) (lf 15435874344) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 855785093665898508) (lf 97318390292621) (lf 97318390292621)) (lf 186922681647172) (lf 3309867)) (node (node (lf 46732801155093) (lf 15435874356) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 127554087092256) (lf 105015642742935) (lf 105015642742935)) (lf 6778806307) (lf 3482023)) (node (node (lf 120409073868947) (lf 8634058113476532584506) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687948871) (lf 1044939579503476798) (lf 56630687948871) (lf 56630687948871)) (lf 128108541542600) (lf 963872583899070522)) (node (node (lf 11476983971) (lf 981896877006602316) (lf 11476983971) (lf 11476983971)) (lf 44535388872717) (lf 7986667575) (lf 774704900767809564))) (node (node (node (lf 1302673) (lf 8053850152) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 855785094202769428) (lf 11879702699) (lf 11879702699)) (lf 122609976631495) (lf 3260743)) (node (node (lf 84022336846697872777953286) (lf 1035944469373550644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 122056797306916) (lf 105015911276699) (lf 105015911276699)) (lf 1603336999258325028) (lf 3383707)) (node (node (lf 720662262378037388) (lf 117661435084876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 1044949475108126800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999) (lf 1106040)) (node (node (lf 15302230181) (lf 1026938369496318038) (lf 15302230181) (lf 15302230181)) (lf 6375989323) (lf 3260675) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p24304 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc025414980ba0522103c037040d08e602f8238829701740a5436180720d82032c05b00c90ed603083b486cb00e41b2436380720d8a105c0370415082601b8208820700d408140ff806a03fa1d9c0610765019e02d806680d7016c03543b780c20eda363c6ef0dc91aa637786a88d831bbc363468f8df61a3a2fec6e70bf918b6373862c8ccb1bdc33246bf8d821afa35ac6c10d691a9636086a48d271b0434946cd8dbe1b52364c6df0d991a4636f86908d0b1b7c34246b78dbe1b222ddc6ff0b7519d633a86dc8d3719d436746698cea1a6a157c6b7055d17fe35b86da8bf71be42fd45bb8dc216ea157c669055d00462ff80108bfb17f400845fb8bf60042326c09b0066193263bc0c1006a31da655c0a718c9322e01f8c8a97f701045fd4213807e084a10dc03f0435085e01f8216842b00fc10a4219807e08621bcc04106f1045601e8114823700f408d411d807a047202cc03b00b1046601e8118822f00f408b437b80820dea1bec04106f90dde0208376981b0ce46064c038166300a5ecc03f17b119f6148867c8c97192c0de4ca989d20d0a326c64d009119460d0803d0256194264bc4f3003d06560ca8037058e325a1bfc04106fd329e26584cd18f7113c25848b3897622ca346c6750d1931c621883e88c7b1bdc31e4c69817a048407f4c6783e62fd2343c10701ad19ee086848e8cf30dbc24746258516167202ac03b00a901ee312807a8c07103404840698c0601a2305c6790c150a76019829c8ca719ec37c86868c3f00cc03d861f0dee182c02680070ca530561508090820301ec63d81008dc702ac01f828101211b660108068853b088c14e8c1518cd1a5634a84288993133c26446658c3e01ea329cc69041118de37d86e30b751846019821f004a0122307c60f0cc90016092809b044609c4002442b8066009c1c9804a801b133c21540058066001435b8653040e00340038c70800b00cc3088637000919ce36c86728c43004403d86210bf519de3738676994b07ec651c1d904cd1a0e33a86828c07180c03d4ca184c2327e0ec81f8899301ec21584c90c3d327605582a28c9b19340de4c9b826e0bda64cc0330126019402586178c1e185a64bc0c101fd325621f84b7093d318601f8c6099270a0c1954c91887a117a11bc05f046d323e186894e8ce31bec338461d8d3619d430e465f8cbe1adc30d4c8d8156098c1514807861a201a03ac0ab04c601d2645c2810425196636f865880a301fc04280508c0b18143524c6185023182644c5cd0bd5321e38086af8df61aba642c4d3185617b2376c6ef0dd9189e313807a8d571aac36087068d3f1bec34f4c838bae12ec2fb432f83520cba63cc54117e91bf637f86fd18a919f620780908cc7106c265465b8dee196a326c64b0c1f1b9c30746158df21852314c6630531180e30f86f70c251806341807b0c0618a22fcc64d0ca617e4300860b0d0231e4026462380f60d8431186e70cf932060608666800b012400280fe98ff10240484c7d98f601ea333c66700f518ce373863298f718cc37386228ccf189460880fe85370a6c300866698f300241b0462f8dee18ba320c6d90c8131b6636864c98ef064c07f4c758ab207ea632c03b00a118fe37c863e8cf31bdc33c46218df21882323c1bd00f631943234c7380fe0a8a328c0c5022918d631a86d90ca131c607f804918df18bc636c6f70c1531ae38086d18df61b42634c65300f618043134c6783a2081a331c07b0cc6319637b861e98c700fc1468c6183ae084a02bc03b00ad2fae20f83e8865317345f543278652022c193466f811a0caa303c6070cdd317e0f081e30b91317635285ed0c0b181437946098c121bf262dc10f05d1316603783f098af173c2a385e898ab17342fb466b8df619aa304c6090dd217b22edc5db06ba11da629c1b10656023c2664c518b9a17b2627c6a108c131362ec85f68cdb1bfc3364c4b89a21a7c37d86ba98930704623c0eb030131162238c4381d611a2620c43d08c130fe07c82ca8dcb1b942dd46a18dde1a8231dc6050c751a7634e86ad8dfe1ab261ec6ad0dfe1ba261dc0b5054530e62dd86b10dde1b92353c6ff0d4d30de1838309056e093261ac1e705160932619c5df01f211e2618c289049530be143824c985b1344615c6ed0dde1af2614c43b08bd309e0ed81d906153096183830b03b2308e144824c984300ec058805089230ce42484c1f88220ce41ea4c1d818a03b260dc86d13ae153c4ea438994a60e245274c19803207ea000c007000209c41048c178532305632686f70cc5304e03f80830995014e01d80af026a014a33fc67f18231b6431a4c0f8112007a0eec1db03ba1722606c04108220dda605c41307a9302620d8090980f16f42e1848c980b02bc01d813b00a1072603e80850389070e0e4807f0385300e01d839f00a9300604581c497ff00ec058805489931bdc34a449188220f32245c4910b7e122a263c4c9011a131a5fec1a5081a132a5fdc40b07360dda5fcc48102812fde0ef824a97eb17ac27e8bf38dd61b1637d86c497e3171c2df81a703520b9a5f7c3af09452fb606580d503012fae2f58be98bea1ba45f3c6ff0df92f962e885ec97c703540b14be18b8616fc29c8533051e084a5efc5530bdd2f762e985ec97b7112c226801e97b3077c143821a97af12dc5eac43f0939) (q (ReplayFast.packedGroup 6 0x17342f94dbb878615da50dcdbb0722286c6dec041173936ee50d8db9807601045274a4180e60fc250dc383071600ec5264613810a01f408f81c71435003e5b18a40800f003c00386129b6f06d409e4a1b807a00ec50d475d8e8a0c343ae4b6387160e445b1460f808200ec52c8515149d0a663078298943b02240428041007a133450e84ca9b6b010401e8447091d2ede01d8a54965300f40208a8f89161daa50ec44f091d286e53b8a8f143600f401d812114392a3e01e8a770076288253bca8f024a049c53b4a8f94f2048c5474b27824a2b4a58ecbb7164e2c742878b28976f36d45db8511177136d6289851517a528ee10e8a3a959f055c0c0471d84ba0a8a388c30d0e211c3638e870c808f011c5104aa5808200f401d8aa5148204945674db38446087c5764db189ca14e22bac5730aea14ca2fcc5f9041136be06980c9030136b61298d2b85620c1a669c1cd04f60822344c017003a19de5ed846a86af0fd41ec83b306ae19dc34447d588320de23dbc59909da14ca345cc5f04250ed61da858d0bfe1a2a3d5c3410b9104ae0958116841709d4105474982f634aa393c3bb19a519d605380548c4f00e428a829780c2159c0e882970412189c32a4297852e198611c86610c4f19d42c64297852e189c2c647178d9a1aca387c70f0e2e1eac06f88208e2f036c07087d48e1f1edc3fa80dd11f91c36386871701c21c3a38ec7490e3a037c393474981ba036c3a44dab8dd61b1427d4da98b9e17a26d3c4471b4b17942e446f7874e1bdc1d54da38b720b026d0c34d1b3f136c27d4d9d8bca12326cdc34b0a9a13ea6ccc1a31aa1365e1a68d1e88bb16dc22e84fe9b0b13946c24d9589ce08f42bc4d938bca12226c8c3bd07d9363e25c849c9b1b01cc1334d8b83d613f26c4c203162531b6636804c9b0f1a9c23c4d858ab214126c1c3db16cd36060f885008d4b1a9422f4d7f875e2f5a6bec57f0be935ee2a78bf48cf3178433c46278bfe189a6bcc4db09f930fe1d7849c8bbf177c61f46f5875e15b2367c5d3059617b4303c6070de9185e010804b0c2e1b3a6bbc6c70e0531be14381df042910ae2158c6f01fd35d614083b683cb07940f385c89ae70adc6b8c5c903ce0c2a329cbd7096e1abc35d84d2876f075c10a436587fa0cdc1b28653076d35be2ea85f49adb02d46b5c1a3012135a60d280909acf2da41c88b7c9acb09fc12e81d904951bf637e86e89ac7151c5e88b230a2a2eca6b0c4db17e9357e5f985ea9abb0d9c00f460b807a182a6adc44f19fd356626d84fe9aaf321c24f460b8082122a1b1c3f70716182c1b14149832603040a44d5585060cb2032c61700c9354e09b81849aa30a240484d4f81a605a2306c5fb0c19040601a81009a9b13bc2f185c89a9701c41334d49880a143c1b04d4781060152692c41706f931f62088d248207063463e810298630c046184d458ad6350e18c8d41846a0c1269fc32b05fe32da69ec073030d34ee03b82669a732f9c2f94d3789b213f269ac43b08c134be21d8d2e9a6712ec6418d3189a61afc3834d2f99061184696c6a10e0534ae06381609a530a241964d278892119a692c33906f1348e36086d29a431a441f14d1f8d3e1b1427d85b708bd3476224846c9a3715742824cf180e633c268cc07302ae061268bc57f0be534562f284929a2712ec2694d118d42117a687c6cd0ad934362e185049a17111c2344d09896a3152683c2430615341627385769a070f0c2554d018bca043c2464cff82ae12b267ec4b90941313e21e8c4f0d6133ee144832a99f31bac2f64cf782aa007a67ac4eb09d2007a679c46101b233c60c383f1036a107c26a4cef889212aa60ac29f182933b63768bdc99d7090c2bc4ce989ce141a673c24306093396030805f19b9338e37686d299c3325466fc6b10dda17b266ec4db0ad9336e21e84a2865f0a24180832e8c9302a404841bd837a1924032462f816e0712309c3610c17182c0264603834a02dc3014171805200d404a81710daa18bc309417182e2019266cc027013a08bc1c9804c99af13b42bb4069812e0f74015806899ab0e1c5a44cd38986334622784aa894b12945f141fd8b92077400f84e903f919360c7864c999f066416380fe8cbf09d40e8865e999b05840b280d50955332e0d081c6992f13d464b452b8a4a14ac2e4433d867a0cec2e44c6d98da0822664c40b06f1331e36386b10939331661381fa98e70c340a44611811631ca103c1cd0c2231b41034cc3807a06b40484cc185060a8a65fc02107220f7c025861700cd32f60d78114997716442bd4cb989ce1412142c285054532de1958cb5865a0ac41854c0983623022659c44708cd32c62c880908cfb06b401e867c8c93185432442db85c20b6c2e44c0985223022657c417090a0df2656c4e70af9326601080930cbd31a61ef8066982f1ab435c84d0982300740fd46ff83ba07ea31ac6350415004660880108df7102c21b46f985860bba34acc170411199633286948def102c1bf46ef89b22fd2373c2910655197e032865f04711b960248c6f18ed1b86148832c8dbf02bc09a8c648dbb0e7402a46db816e10da175c43d0692117a171c2e30b820baa034c05b00d10a76138829c8bf300e42fc400d87f2003236cc05b19311b560c68c68800b063400246cf80b61b62026c0330099012601980488097) (ReplayFast.packedGroup 6 0x16bc6fd8bab14f5319e2a78c669bd70eb46f588e09c2f04ac1ea8341047e385c13581fb1c3714146f7c5ab07e1359e6b38a448f7f04f43df4bab862a204440d8809102a12e42a6834d17551efe53b87bf0f4a37bc3e24deb9bd6235270bc12b07aa051c1a08235075a09842848e171a1f206418a8dfb102220546878cfc9c3330f42f54e17846a238453d8deb91b2237466d8d0f89b6343c359412b825637aa62ecc5d08c9385600a808704a504ae1dd83bf1c2a04aa6ffc8d5061a250a095c12b00e606140c184ad019637fa707c08b038d37fe70780ef037e37fa70ac3bf077604ac700c07302aa05447078dff802a076460a826a825701cc11d8157047e34646ad8183095a032c09585bf0b8e38041838d990346071c01f832d026e0ba26f6cdff0add1bf637e85ec9bd737b46f5456f89c216042b74e138bae15fc312859f0be614e438183590d5211da708c1d90a1137ae6f587ff1bd628ca403c34d18511fe640387f89c1f094c043801e9bd712b422b823f1bd538362e68e0b8c12320a704c7051905381e46d87ef11ae34bc0b98d329c0b10c42ae83a49c071bb46444e0180fa007a6ffc6c70da537f646d8dfb862a204a081c035020537e628987909bef17342c084e11b8e15ba6fac6eb19111d160ea87449be708fc0af801e9b53338c6d44bdf99c62f7a6f8c5cd17e937b66f68a80950b1bac2f44a818ffe28ca53cca8114f2133c5424a7b91aa203618a880c8e1b00f401d813f0e1a29ea6f7c0e114f537b611f815f1bd70efc00f87238e461d026f4c1df050e094a688c0c701e1201668886d28fe71fcc18a830d10091fce46483110fe52a1e1868315100129ee53d8a87099e2a22403c315100d1c8e18a87228fff0c5418687fe90330c5440c4de791c63734467c54f10691fe646783110ff1373647188e111ba322426d8ce30ad928ce3f78311118d189e0cf81c4876b10041da426f84de189a1abc54114650cd619a83569adb113c68047a38a9236221b1c09f06c50a7604e829c8f431e843d14c69813231a265fc2831ad91b6604c8cbe801b028c006402180421b6261ac1e11b992ca60d58b28825706840954a5183621b82317c1a50c5d1b5601a86d48a3b147452844a5835612922b8c57118692fde1438bf69bb7376c03c4de587a20f3c00e833f19fe09426f1c24d011e0f3a6f0c157095d377e0ab8ddd895a171c1854ddb8102020c126801d079d3766189873a8c0b18145f24dd782ae30ba6eac1d70425374e15882e49ba31b0427e4dcf99be2f5a32bc6c50cad373616782169b93075c10b4dc799c617b26dec5e305d219362e28538800f027400345f9824e008c3264007800e17e26dcc41b1b6b06c4265420b83a2082a6d5c30d0f69358e1a88d5894ef29dc52247358bc6139429943898e6a0e2269cc30b04ba30923ceca570e6b1e7439a4cd58bca1214174404980420122053c0a700ed30be22484ac971313c400f47918b9a1e42032c1df185d0126049806500912ca620984a709952c6e27983c10aed2c6605a81c6961306b41964ae784860992528c5bd0b86317c51dc281042928ce2e784d91b5617aa514c6090be504060c680a1020106f60fc8508812b02540de4a1f97122dec2b38b3094371794176479f858e0012399c041007a170c2de84928c1f170424941d580760754399860f1b711cce3998041175e0e445ce4733870e0e361c58ba083ab07543cf8a1b0b5612d4305803f007a36f41c68b4f16462adc23a82230e65286e0ea84b5008200f401d8a4f143e11d4594479f808200ec2d885ad0f3e1cd41c48a508f3f1e743cf4729862a1ca23d1cb9d07262eca3d0c387071a2e9a3cfc04100760e2452b479d87160e345e44207843e081a307ca530706293229dc6fd1911145e0ab8d2a83ab1e8c29d81d50c1e14ec3d0803b0a2e1e743cf854714ad1e7604480851b6a13345db45178c1e1e8c29d8089010a00fc01d853f14aa28cc28b879f1b6a133228bc7a10a2e14543c8c5e91a721ba2307c7a30a7600fc01d8791143628cc5268383070a0d345298a570f3a16842ab860f0f3d286e29d87a303ab0e341c3838b007e2e9c5d08b190b5e075466a47a38a76010401f803b149e2c6c5ce839107262ebc5d985af03aa2d2a39acbaf072a2eca0eac2230e69074e0ea81d30b751cde2f485bb0dd114ee57380410076293c573803b0a760e14526453b8e6e2b9c01d8a291436294c01f8a33002a295c2d081fb0c1e155c29d473795ce2c246e385a5161216c439b47398b8616f42474737807e010429b803b0e6e1ce43d1854b146b28ec51a4737807e010429b803b1ac6295c51982210e6d371e57385ab1613286c01d8a5295fb13942844ae79b9214fc50d8dc51b8e0e1c6e48a1b15ce1e8c6e68ba10b422ea2573c03f002a155c0fd873915ce2bbe10f8229163e16bc5844ae795ce2bf411185af15dd373601f85150b562c7a6e5c3150e55371e6e48a1b008200fc5d78b1b0b5e371c5a54dc9943637246e58dcf1b9936d62f08db49b9f0e1c5d34dcb807e010429b838d1b953736044808500822ec426685e11439372e02085a5175d37266e48dbd9b960e4c6de4dcb80822eca6e4c38d14362f2401f8b230a7614542d28bd08a7737143d145378a7616f429b4dc7844614fc39c8dc5985a17ba6e1c38716cd37063028c289b7f))) (q (ReplayFast.packedGroup 6 0xcb41f8807504ca16cc2ae85030cea172416a87be987b0eb461e4e79983e006c68a83d5011e0cb2643ca7b1cee04ac1f381c9075a321c18582b10dc20cb414f85b30a7e38aa643ce770632072460f83ad028e058c00d83d5011e0cb468a8c8680eb16b403a850a990f236446b88db19b6321c6414e77918604ac1f381c9075a0c1418485c505620ae40b18df31a22069c1f885050a7e157417786751ceb1efc7154cb582c632d2461c8c314f5183e73a81a9035a183c1854e75860a0c242e081a7092539c60a384a0918707241d68c3d118538160cf81a3061130f67028dfa98730ac4192830491870724738808d07aa0cfc0958c1f11860c640d481ad061617042498e0691870eb418282a50562238446d88c309b6238c46c85cd087a30e471648c3921e246c61e88c29ce304ac738830906160adc158832d053e39ce0fd82649ce304ac0e48c1f02c6006c15c83d5060a023c18c832d1a2a29ec7038dfb075a381c702c315103639044084a79860a06a40b141c982560efc1dd8ddd02be057453c8e710076010470281c90e1b07543c441c987ce0efc1dd8ddd02be05747388d1103921c32738cc15003e07dc1324a7994f61c8c53c43e787ce16c41334d4b85de04f253cc12b077637740ae8e7102be12a41df8c151a96007c13282670102076c0f580f107ce189c182832305220bbc2d981dd0a7e172c40c8dfb062a29e46b0881a9ce304ac1df83bb1bba20640ae815f09521c8c60a8d4b003e099413381db07ce0c1418c82910b66077446d853f11c6322419486e90b022f9c46f8c830bc2235a6a5cc151a960242737c40908ce112c22483d49cdb1bac3578bd69103154c2a388809cd703a400f4e6989821272733c3d508120fc2732c08d065930ae2698c2b0bd128ce11f8a331c972854700cbdb08cd37ce0cf81c502c6020c00d83d49b8f12ec4fc4a3388920efc1dd84ad1b8e38045194ded9bda2342519ca33089212b46e387fe946711242568dc7146537b6186893e9b8f0efc0ab87231be51e3e0ea878e8ec307543b0478d83aa1e325efc1a90655257e0598054922f006c0774653887a194603982a999e617ba095c6511bfe04ac32980730ca208d41d6891712be37b46e38e4b0aae15745ef843d1c9e252415489b297bf21644d5897117be15ba6e3c073075a17346e38e4f1cc70c344a44ded9cbe257a154c2a91bd9397e18689509b5b0c344a3495f80e60eb44718dad11b1245e48b8073075a257c72789b492bf0c344af4917875a245a72cc01902d1394e15382c09b5b173472b4a15802e394a328c12b0ca608fc11d8c1f046a0eb47248e591cc6285472f899300e608d426d856d0dae1b3435a8705132212e46c78cfd17ae36fc62a8439028e26342c08319030a060c4ca8dad0bc219442494e5f8b9a01cc1d68e57887a395a50ac999075a397c66e83ad189e2852731ce49135e17346e3c235075a26a426d8dc70ad939660958653135a265c21e8073075a396421e83ad142e12e46c786b10d5e1a8435d84d308c206d406c8d3c9cbf01cc1d686d70d6a336c0a38a4108120f5400b801b1cbd398606c84609cbf06140c180ef016e39760df80909cb707040774e598b9a395e2f686eb0d3e1abc2308cdb01b2051c0c24e558b6a17a2729c08907a939260398a411bde10247244e5186820f5248bc911122e2402679c6eb0de61a7c35f8cf29c9f10f471686b10d5e1a8435d8cf29c9b1ad438385f2922f245c627ce2d189e1abc06c86bb19e1194e3298a808e6f13842e787369bdb13842ea8dec9c973914129808f1c930f54723c3410a0939160f381d90a0d390e2e68dc69c83173466fccdf1c5938fe71a88e29c7b114c00f4e3b821e122a71cc5c30b7a122271bc1a7019a058a71ac315103538ce18c8147060d313e6278e2c977313045dc4e31864a0b9a40cc81911c138be18a881097730d745dc4d0f84060b324f2c4b909762792329c12b1a1e194a716c43d1b1d38ae46c88d511b6238c70cc43d1b1e173470c4e29803e0ae4713c4530b91343e20a83b9085a023404180891a1e389612f83f08d3b10f434e8cda9c472054710c54f0fc51e763f184db0b9a319a34ec69d08bd0e261c4879c9a1f08fc11d8c1f075a16cc29f81c507e2098400f8d0f0a12155c2ae85bd18de19d47128e21103128062608a009c43389c18c832d1c4638ac71489991c422652714c0e11c5138ae4db8e21136538a668a8d2f134a385c4cd4e2785720c1c68880cd05da0bbc3df4e2591c2236446d88e311be12e42c087909c47206c71088169a2b114c0888d149c4316041944de7869a347c3754d0f857208d468783071bce0c6429f8dfb062a204470b881a9c3f038406f87a49c2f12e429d4d0f846a051c6878de68ca7385c3294e1d862a205270bc25f1bd716c41f8465382560f541a086530a0a14245d5c2611bdd194e11f81fb075a04ac60f83d5002e0cfc00d80f1175609ac1f3823b00e2194c0484ced862a1fea61ec43d17ba30f46c7465384d601c411a8ced036a36640d083070b82124c6f38dfb062a2044329880e99db08d46f581b3064a0bbc67682351bcd37ae11f823b046a06b46d682ef1bce33b653d88191bf629e426d856d062a1b4c40d8ced0ff529e640a80e114f1379e6f388dc975704ac1ea8341046a051c70b825f04ba14246f583f10862) (q (ReplayFast.packedGroup 6 0x15bc3758c890a9220ca2b7c4e1087a1abc368863719b620842b7490f9c821592480c8d911b638b425c8e410d6a2474383891880eb04ac48089b702ea285460f83ad00ea0f441e98409082a007400d89031cf6243c48dce2d09721ad438389bf123316042ea85f2921f284c4ef89cb0b020d242118ba2920324040ba8c1f075a01d41e883d3081210541a089030a0a14fc64486eb1c4226ca480c175183e0eb4720807507a20f4c20484150682240c282853f19121bac3688805135523f64028ce318ad01d603a81751c9123de153863719f123ce1a88d1e87c710f426d85cd1c5a12e435886b30d6a1b1c3668707054a33746a18c54825704ac0ba83e2915f0c4c45746b78626229a1f1c3ad07c6159418988a71c8222ba2b2c31311490f8e46e8e2b119e238a095c1750d6e0f8c2b289b702ea0eb403a812b00e609a40f589bd135e38b435886c11ab20d34520843112f521ee2a7887a8acb15942e68175075a01d4095807304d207ac47984db1af6216a479c5cd1cae282a2b2c5cd02ea0eb403a812b00e609a472781eb1352209c42c43e3875a0f8c4db89bd135e38b435886c1131615946b143e391e6269c21e89b107c6260a479c5cd19be26a426d898106a22fcc2a788588d6f05d41d686b700ea23cc4898c4f123123ce2e68175075a01d4095807304d207ac4798e4f122a209c41e48f3921e20ec413c4db1af51ade1d68827123623dc35b8912904f209c48a88f50d6e2432413c5cd104e136c66f88f306a22fcc2a7883a904f173466f890e8d6f10f41f1c35108be1a8c35b86910d9a358c1f18cdd03d6018c11a8268904308d40a382a50615206e0b18cb506111fd611a8cdc8fe312ec2f947e9862e1fd2307c4d90b9e31e20e4c2a70bba16ea0bac1750c1e07247098a7a83930eb4307881b0fe205d44cb81c91bbe08d44c989991c8633720e4c7e91042209c0fa84db0b9a07223f8c9010fe223f447d81571ab6377c25688f9046a171c66e83070d9a0c647044e218da22012307ce2102ea183c709881b0fcd38860ba860f1c26206c3f74e1382ae12b4708c5c30b8e30942844e078b8a30926f2c2b10bc60ba26e6c8d10aa620d26ccc4a90b91183e30781750d4322bc18988e2820302f4080460f82ea37346878dcd1036183c73b83bb02ea0eb445487e702ae377c25682350872171c66e83070da60a24350824d002a37946cc8e61030122a618988a89b9b206c307817511ba0eec1d687ef11b6055c6ad8ddf095a235c11a80651b9a10e42df85c3097614fc2a08e130a6a237a6fbc0911bcb01bc0c18e5b0309378e2c0891c9bb717841b78488966315346d041c983922fd2307c1750c1e377c40d87ef0fcf0c4c3f347ab867e1eaa481c55715fa14dc2d9873518c1201627085810ad1183e0ba88051662183c3d1c3131141183e0ba87a30c1e376c11a8c3d075a23bc48087f111fa37940ab818309b6337420481850da6240c07781350d82366c1d188e696630c540ba8805062e22223f5c3130fd5201640d81750f46183c6ed8235075a20145988d0f862622b2598c313113e22a459887e6900b1fbc6ad880496630d4466e8157030a1b4c25680d90d4210e4231481b82ea1f9618a87bf862e221a3d1c0190036378a307c60f0d2700741a081bc8c1f0f3c60781e783ce38420e4c54f0fc905d60ba81c91bed15960f9886282eb05d40e487bf10263a0c0bac1c90f7e206434981c90f7e38845988e07187a05d440d87ef0fc617342f686e917ce19b43d187fb05de0a9c2b2880f0c1e0cb418285c1092639e407a8d0f102d2cc6040829f1a7515965f385cd087612ec2dd8dbf0aca2cc2703c5c709520c2a3d1c81b0b9a0ac4185830509520c6464185f5101e160473f881682eb1a4c71081c9187a1efc7408315075a234c41a8e07117e0bbc5ee86eb02ea0d24468855d1b0a142c46f8dc90f45381e1588e8706161c0c25486ed1c0e32242a488de9d0f1734158830b060a12a418c8e070bea3a162c088de9d070c5446d4e2183921efc40c81c90f7e388471f4e81862a238a710c1c90f7e388418a88dd11a6136c1a888cf17e5388640a880b09b60d447108bf389f62fcc6444e0785620c1418c8e071cff178c2444e7d9a3e37d26fbc7bf14f51a4e0e486931bed39ee2ae85050682007a6fbc7bf10311a4e34981c91cf608d43df83ad1cf20c5440d8df7102d39ee3498235075a238c6fb88df1cf313942ab85049cef115c0af84ac88bb117422f4e7588120f3a0bac68f0d3e05d2349c1c90f7e29ec349823503921efc1d68819062a20544058cdd0da61b046b18df383e61f8a36bc35118511a4e1d681c90f7e08d453d88d311ba1fbc470835119ba1b4c36b86a10d2605d6232817507c537762f085329a9b0ac46a6480591a6237446b88e106a2337421d8804990f153c3f04c3d867210441e748c38b8e0c1a420c83f108216046b747bf82ae12b46ee8457067e08fc60783ce839304ac6ef8075918604ac0e483ad07ce39dc03a807f011a30e470281ad07aa006c1a080f10a0a14fc2ae82ef00aa39d203acc871cee0c64461812b07ce072403a8e79187a32d44c8898f13320a7c14884b90b6614fc29d407587ce01d415882b90dc20cb408e80f101020a7c0e282670b66157417786750f7d01d61f3830b17c6058c6f98d11003603341ea808f082a) (ReplayFast.packedGroup 6 0x10fc2608d570bed353600c8e488d6f1adc46d483183e620c2360c6c10d7934c669885f69a6734cc6a68d2e9d170c4c46c48b3897222ca3ecc4b909761f62708c4b91c2122ae2c088aa8ad7136c2b54d719ae2277a744c15719fe12c461b8c249d0f0efc7214e83869a3242740c2030a3539fe09681310301350e20a87ab07a91c5e38b856883cf079c454c8a911b91a8e6a188d08d3b0ebc1a88c910d3a1a8c0a386cd0fea0c2a73dc56511b139b668788e09cd7227c18988d28d5b1ab43614e69867a0dfa5cfc48d091e105c2654a6d86922e845cf83db14d9348669086b29ccf0a3c345436388ea0d8a730c08309992fa65f485ec99c317446704e5b811a10da709c3690a650d9e2288367068534a620983d0989711442e44c3388120f42480c3490846312c648474f887e12dc61945fd897624620fec30b1a520c1a0f3c5fd03fa055c70981e70b8e12c4349874788260f3a0f3c30b060e0a240f3465d869230a22fec74f11b21d3c470874703fa1d3c46a88d3075e39e4480423781be31020e7c1cf0bfa197411b4c2d86de3772165c2a705951a4621e834908460ebc22f83e10d221a8a457cc2d0bd91d3e3a788ae9caf06040c280a900f1286e0878a1a9c9710f45f74e0392e20d244c0474f83fa1d3c18986b71a1e227c452891d875e390238ac4b91149184e01e861303aa04f438a474f8e8e1e8a399c7a311a9091615b830483fb24740fe8e030b560fa434982450e9e0c2a0fec74702ae053c0fe84cb165210341f441fd82a601d41f485ab0a0a142c2e185c50b7a1ccc0fe491d923a384c0ab8c37099a312620683bb07d1309620984cc98472f2456f84cf1799305e7218304978b0ddc29b4bbd954e2c445228b4315a21e7c5ad491d8e8e131c48e8bb980ea31c248ec4c71239285608b82e2848b079c04382451c9506f600e84e9037924763a3807507d216ac28284eb09d21d847254913875e2362485c0eb189201e40c24905992a12dc60b48c18ba6174446047479a4e1d1a476c3af17791d4e25d84b912091d1e65987468ea3021426587328e9f171415b81bc8e9b068c0c04747898e285473c8c2311da157428285c309d613a423683d301d2007c60780870e9a1d1c3a9874f0ea2167425c8581075e2f12476c4c7184639e450a84670872170c2e3844b0a0a1424612837b0a7e167c0a38e57123e244c4858de311da2ee448e4e5799121bac35788e111a62fbc46c4c239026308a727ce43060d392e721801f1c93054c4ef4e43856e0ae400f4e358bda38ce2e985d1125538b60c081850152071a710ce6707dd382620483d4849b09fc1264571860a15c42e44a159a4e2852640c0351901351627085811a8a35ba50aca151c121ada5dec423177938266118e791a1e38242b24e118976266a704c4b90626227c45583af0d95308e1f483ef0b56141428585c30b8a308c6124e079cd611b2701c5051c0e142a6e7c43908cd371e2608dbe986f022c0d88c36942b28546e383d3003a38026e3ce6f08ce11bc1f8817b1c2136a625d87909b4307740fc44a3828e128a6b9c43f1cd1353606c81b5030129f623b86a90d61204e6a68a7d102535361f388e11a9a35cc1f38d0e9af703ac2374d4d87ce2062419c1f7003d201625c8dc683eb07d40f9883287cf29f440983e711c620146a68d73948239bc03a4d4d87ce22ba509c5e309e21722402c3e71c691efe26084b914050f9e03a8a7d07ce0f4c19fc33f08cd0f9e53e8d4d003200741ea808f011a10b41f3823f1482206a1f3ca7d1a9a00741ea842d00ea0f9c3df82b7003a0f5420a808d011e307c1f888051ae616fc2e18a1311bd35ce236817b186e35cc19685e311bd284e29e8cdf00ca284a402c3ad100a0c64237817b186d337e2e185bf19bd358e0bd846e9a9b01d453e8e4a984705ec23649df8616308c18347bf8f7e0f9e53e83e710270f4c00e8a151c0201d23cec42309a10f9e409807514fa0c543ce83e713bd28ce2a6885093bf173460f83ad13be28cc2188cf90ab60e82519c4db1466350e189889c946722e45194cf9862622aa519c54d17e920c60fa8830902701d418a8a7d102633e41f3ca3307ce290267cc8a9075a39e42b286b709720c4c36588aa9027204440a8813097239e440b89190fc61c0c2a48e0299c70ac46d34cdf841e14f265ac4c113fd31e660c881a98d717141824c578bc2172243ec1ef10f9313e158832306092fce20a85b294fb349c03a491b89721ac43818cfd02eb38cc62a407580ea05d44cb48058b0220146358d6e83cf079c126417580ea05d41d6891b131e264425c8e790d962652509c32d0609246e03a891b02ea284c53e898f1332264425c8bf3083e10c44b6854d1b892fce03a8a7b062629044504ba39abe367a53ec0751325284e60f83ad07a20f4c0478415003a0cfc1a0898f133226442e684b90d9626546a688210bc2373c4c649df900a15046d4491b80ea2352365c80518d62462352c34d1b421a943654911887627f2487c20314f91f9e3f387be917307d40f9882e8f7f1efc3f747e7862a1f9a3f5c3150fd51a0673685e88bff17fc3404821842614f22b7c0df08c104ae45c8313122101d60ba8075075a26b44da8e41138101d60ba812b00ea307c34983d5082a0f4c2168903075a15bc4d7891b136d15be1d68901121e269c18985cd117a)))) (q (q (ReplayFast.packedGroup 6 0xfa200bc2bb09ce13ac00b80730ea23bb64f78e9a9dd70bbc6f14ec7981e007c21b80871da53ade1c28a4e8ea301cc15d84e7129d0f166078751003d0aee28482611a9a14140fb801700e639e41e282ba9bc72d6c5c085f117090f1629f83c50f1e2dc600f89ef88ae0554488874709610f1675c84b51222115c1e24911895612b41e78155181d0f163ae801e8203079c48889ee802f0404274850904c235340398e79002e0ce419d85c9129e12ac2418d24802f39e4274850904c2098c2828d4d0202005c03682bb08aa16ac2e483430b3e0f145b885e7864e37242f382930122343e2628caf82a212b215dc073129d0406274850904c2353428282630036007473c85c7057604042d58b7198fa0eb40398b7112cf23c425a8d931d8e12ec76248f19d6e28a2474c4bb11f223c468788e88203171c00b806d00e619d41a1859f129e12c4255817902f605446578d25082e04fc048847105ee09b45c28a8316f22d0c5688aa714ee01842008100923f259c1868de3123d253e749830d128624fc4a48947129e1a444a04ee98f0a33843c3473183aa28e43984005954e29145a18b11000a2b42773c14f064a06fc08581b290ff21ac43f842310e13b962f188ad0b9137361868dcc9b673b3c4224a399472289c6d98ae49dc70ba4770c0d10b913b7e040807f06553af62f28a1b05ee3af212bcb4315ee095c5974e9f9d3e0bb417b80cd1cfd3b762f28e269daf12ec5144b03861a221a562c8ab145122b61598ed68dcb22ac5c2402596062d4452c8ac51572009404e82290dc922ae45588ac9db70bbc76cc107027d3ad604080830b3928e675a8a3897332f445cc85f117993b5e15a801e9dab103421b4ed38b3a16ca137c19104dd3b46186895c9d9f0c6c4234ecd83aa1cc2147c28f04292fa62e68be89d9738444b9429784f60a5a764c17902f604fc0a2810f05dd28a62e68a289d8f26844b789a311fa2692762ce6311b525464a8831b126d3af61748ebd05c93b0e21184d49d830bdc5de49e5897627f23edc9e50fb53afe2a4878a9d4f3a9c7054ebd851206b41954e858f2214ec75e831b1d093af649a858112653aee72f8eb98f223ade4b4830d1d0b253c2c0894c92d33a14470496792d216044b349718dd61bcc35786bf19fa13444b8842313013ad6114821d14611d760ea875c9d670bbc5c14eb194922d141118b1282ff053407281bf02fd3abe21f84c10bb53ab63b08e0797b6381a6fbcdf710691f763ee89b696e32dc44db4eab821604fa754c1bf0365316e2f28c5a9b0729846c18b649d2b01cc1f649e7948a012453347dd9d463a523edc9e7098227b23ecc7d90fba13043ed4ea79c22398a51ccb071b6628e21aece1106b9243e17789bf126e238c43189990f96037c4874ea581d211a272fce5f11c53a8e4d784b9136d032e06480cb0b9118562e686149d43020c04681c69d3f0ad41724e5d8382397274ec1a3065535c66b88b07044e28e274dc761003d3a661c48a57004229c2480c925124e24a4480892c9d2f24fc4a389411202250a74ac98b135e2664480897a96e325ec4c58d0f13310d764b989a713662674260835d16e1343e2118d0e9d27236c46888d911a6235425c89009d130c344a489471c32250a73dc4570959382e46c84c111ad285617b8a149bef0c344234d71844a08bc5184d5789ce090c6a6c5791a67167c2824d0f86922e823a2c3130e8930de2f085348913123c65e848897df31941d44bb99a520f9a5c4c4db1b351cf60ea873c93bb08d44ee4a0782ae12c24f5c5bf08cd1ab63568bee93bf175450349dd875a15b249dc2f705c52306040807f0659209e17b82e88ad3136c2b44753875e2772381c0f9154d1bf62f185348d5710f421d899a87630d441d846158bae176449d406b8c2a01aa1d8c34d1389079e21e843f13d5030e0f380c31a1e2384061c6a101860ac41d883131122136c2e98c67105d0ec644385cd076220d2354c5e10b921a762778b888c87055c1834609887a17ce26081748187030c35b45878d5611e2061c5871a1e030a2c3c0c30d42136c2e68c670acb0c4c41743e3887a05d637586e90d5e2f9c0ba849e876307c4413414981461992061c8e1018632cc2b281490d410abe2e686fc829312e42e688d50e7e1d0c1f1869d0762234c0a486bb0dd61c0426884d3191231542f9818f014615342c386648293235421e86c50d5e2cc45dc88d08187159435086090586136c24a87530b9a235c61b843f02d60be46ab8c83028e1c0438189df0c6e1aa40e580c308f20abc32181488c13159435088c111ae18246418c3786320c1c0a38ce08acb30dc69985e51a9a111c6b881570aca111c2f28d7102ae23626a6cd33186e39ec6a68157089e356c18389df096213142618323002a00746fb83ce9a6734cc2b286a102ae0c1c18c83130b9a382c4514d339d2634ca6c3cd870dd134ce46c8157060e0c6446b8d3311a930de74a8c371d22159261bce951d123a5461b85649d2b3a5446c8e9182ae3a446ad4e959d26236461bc15703fa30dc03a84ae9d133a242b24e939d122362748c4c503f93a262248e889c930ebc48d4beb8ab639225dcc43117720fa425a83ad09391b1e15385d90d8d23de2e988f6920b2fac4824e8f857e35826acc4350b651ab63568d589d1b22ec18989149c930dbc29b4d578bae) (q (ReplayFast.packedGroup 6 0x291457b89e7043e2c42423ce93061a25244a384b91d2d2106134826b0a120a7c27584e704a520ce2f28c4a8fa720cc15882690a1208fc2e1801f02a61a1e07286868fa32c0452b821f16451f3e134826b053e094a22fc6eb0d3e117c4c8898f0f9b12e40ba478b89d2386a3a8c0eb1a391d164cc897b0692262a128ce7904a116862c7857884a3094400287450b4218a61f78e6f07e1168635082510e8a030c69385a11bda39b418988df0c5223f22d0c5a1158918a67368e6b0626244a1aec5e11c4d094612886a086630cc45c7426f9cb2092a12dc4cb165209660d8830684a339e43a28251018618a2128c74501860d74137800504a21d14061875084a32d3c538825b04b22c041288b3a8ebb10b45f9435d800a37bc1ae473d861e231a349c40d09990d762ab835d0e8a030c4a785ab0a7e030c75d84b519a21cf225fcbc10be22e4a1aec7450186253c29f8557000a1a4c25f80c30e8e1054047808d0656378c1ae87538306326c0c2435d875a30f4254835c804b00944c1435d8186259c1ae474589ce1d142824751960622523a2c4e70b3e15e464f85088e7b23a473184bb11d21cc618689448e1b211c187882e8df30f3c372c4e90a090cc65d285f1175109be73c826e850b14dc61b8c0c84df0cc413780c3050a18a42d68b99096a23c2314cdcd1c55184e2d883ec8c1b055473d460b889e36922fccc37178912fe34983ce86bb030c74284b51dd5095e04782568663139c2d685a70a0e327c2bc42e180fe396a0d3c1a7022d0a76701898e850b3b7c660426f9d6a0a1212bc083054509460ec82508317299c5be8b691ace0f7c4e24115834e033408a417b803207e20a2ca6f14aa2e9436c8bc6809727f43a98a08804f0a241294005804e001412b804b194207dc23385c7088e11245ed830b03aa1e3c0a38ee90e1902fe17482e5035a045a013c0050096009c043c5c708cd012e33a85090a16170c27484eb08da03ac07485ad05ee007c01f87308067139c6a64027800a009c0fb84670eba2f6a013c00503f2349c73c801d09d6141401383271b4e1a8477c837b063214fc29d846f01d60bdc1ae40279a4e167c65984c708de03ac170402592e60d244c84005800a095c0bd814504ae05ec2cf85ad0b5605e40be853f04aa39e433a802516d229145be8d6716862e1455f8033004e027c1fd827300ba012c2848af70b8a08a4183862910d6219418c84bf0a75012e0be8a8302f22afc05f805d006607dc130830b0612381459782b9056234fc7168c63010e047c588801f00960744198860c804b355c33a82f705de39fc08f82c305620c2c130823f0a1200942e184e901ae007c3c681d5053905ee6ab806d00e639e4282850b0b8a13a4275826104c60c2c0a98ec6828b16ac00282571aae39e413785090b8a13a42758675028a1e3c00f81530616097c637817b1ace28e4435417b85ee0394372414580e6095433a85f916d229145688b7d1ace00cc04d814502f60c2c55f85ad0b3e31bc02e818b16862e1451c827307f618a20a2cad1148a05143098a83003e049c4f787cd0fa61f3c3e883d91c8117e633a82f705de17e40728e9a8bf33b6409f85e7807a007a137c53f000a095c6ab8e7904dd0a762c0878a84df098433a829d04de29145688d67028a2a0c09387bc853b098c130867502f60a7418585ef05620bbc6e48a451ace2d0c588822310d50a763748be70dd619ac131826103d603640bd830b06120a94158831905820bbc6e48841052729145a18223162109be17b82ef027e0ac4169830484af3bdc06141bd8bae277a03cca1d0c1501be1468214802f309425840059dee095c0de80171cf21d140fc84eb0a0a14fc03c806f05760eec2d6853f03f2075c650873d0cea09bc00284a905260c64243829d12d20c4c455429d86522d445928a590446218a149c67505262d6c5a38a4b16662c5c17782c305390a4e33a85f90bce17c42cf8293170a02440df82f68bf32e0437c8b388bcf17c42cf8293170a024417b8e7f0365121e148859c85c30bdc6f1400583ae19d40ee84ad02f20544048859f0526179c16a82e105860012137c3ad096a23c43a8407983f2075c650867502d601e403f8083015202ac76f8eb5079e0de4243844f099a12bc0bd8ebb04de2e6c5a88b2515c22a3452c82230bf109be2f8840715ae2d1c5c88b33162e09bc5c9448783ae077425584b1099a3b242438ec08e8b39e400b8ef70e7a095c0de86750a12142c275853f12220aec63e83bb003e16b42e18155095a17143a28c53099a022c0d281af042a035c5de80e505ed1d1625a8739018a044408482171d0a243a39ec7450e7924462e18911096a14fc75d4e89882e0de2474c8e911b538ae4a68547127d16be0a681810342035a12bc5af04ae3bdc00b8e7903f213ac282853f1c560eb415d4e2b9dde1c567448e2a8b5f3bdc4a742579dee005c284850b04ae253a2d0c715114d095e03785af1dee142c28485c50b7a168400b84eb037a39e42d582568dcb3b6c17b425784a216f42e283e91ca2023c0468c0f042a0cac74f82ef04ae1b9277cc1b10996023c19545af8b5e0a8c1f4808f1ca116862d08d439a860fa277bc4e70a1214146508ef58b3e15e20dec01703793bce1df83e89de30f2c6824b3994aa2ce45a6829d16413bbe751875193821b2c4df42bb8b56) (ReplayFast.packedGroup 6 0x169c13543ef8a5e0a3a1e2c07307dd0dd601a866686631b1428043038972313214dc57917ee14f2149c7a1149a3adc52b42758222123c744848c84a304441744237915a3b720e8c2d50b9106f65cf814d01ad062e1ba81698b2a37720aace43003e03940a9845311d105162e285bd05cd04b62e681bc819314b42e4405383620caa012c5e30a7100163b08251000a014c42081f71c020092029c02504a2014c03a850509d23ab203ac4eb03ee141a029c761000a094401285ad04ce08fc70040339c8a094a012ce7904a20014012803300ea21040e881f7012e099c0298144812f16c4520407584a2001404b890f03a201d413384370866071c0a781a3030a0c1c06480ee80eb09747028b188067009417b8251000a01d442081f703a23a840198267025a051612980811c1d04b61288005004a0bdc03a884103a23a84019826718de139c282800504a2210417b82670ec2015c0e88ea10db607dc29f859f1a0a04b4778801f0c1a055425a81a5030a33ec26680c91d7a062c17b853b0526359c7678924825b07441e6801b01de0614024c19f02d100ce128805704aa00140b5825d1aea16b42d380330df2012203ac02505ee094412a800502d6355c48781f700ae01d41338c6f047607440a2812d02ae0614077801b13dd04b622f812c83a3061c0c180c701dd051675086db1da504b617b853f0b5604b40c5407580ae095412e8d750b5a169c024807508261be2096c2f719121bac34f8b7914ce0a4c5b483dd13ce20dc437823710d901265978b791622299c5228b8504ea07442b38c98804b001412880250f1e0124096884100a607dc0a2826704a6023c1f783f10b5614142748e51003e05540728184828b00146f5804880a7139c70d4049804a047c1288255000a05ac1e2826704d631bc0ec84bf0092014c181814505350c0e00282510f1e08f465c8bdf0b3e341424d8745066101260028251097e0f14135826703b231bc01282550606094c040828b00aa047c0b5891f00910c0e0028251078a09ac13381d9004a1e3c273823d0ae634cc1814573804a1f7224dc4131652126a25fc251000a0f141338c6f004a047c12a805302ae1f7224dce5d030510263df89e514210f160128251120207dc12e80330b5a1414274878f16e21f72012c11f04a209540028025025a21040fb83c504ce31bc1f783f10812014c70d84e909ce394470a8cf6886f3a542d9875d0ae618921e2c025000a37aa197c42d1b2104b608f825104aa00146ab832f086e07dc096826718de014c3c583c480a705ac0c281830ea6014c14989e6878b051c0ab8153098e007c40981d50f0a1e244828786825b09540b585b1025a0f1474a4437800a09446ab825502d609a41358c6f054216c402a8e9510ca0f1603a8b290ea50cbe0028251012e355c1f783f10a0a01d42d885c509d2302c59482671d221d4c6378c5a812f16ac5204025823e094412a800502d6009442081f7012e32e414d8267053e35d409682ef0ea62f7c28285c50b7a13a474f85e705d90a6e6b282530102023c145832e812f0014128802510820a6c0fb811f02d6025c0a285ad04cd051612a8c6f1aca094c040808b011e0a2414585ab00aa13340a24097800a094401288410a0614fc0fb82551a9a31bc6b2859f078a299c5888b4304e2025a1e2cd05075a1d4c38a8ef102aa3a6a14dc00504a2009414d8cb9108207dc28284e91dda211a1b8c5e5021e123a197c4370b650a6e1288005004a21040fb853f0b5a0a6c133825305160a240458c6f06e20cbc6f1437185de1d4c50d82b502d235b4197c4b51d710a6e1288005004a21042d682670a7e07dc11e859f1a0a1d8414d83039a0a3bc41e4844f003e39740aa80e5021236bc06b429b875a1c52012c11f04a20954002816b1aae243c0128a67025a099c5a18c6f162209c404b8b83044a279c02a8eb5016616ca04bc09702d616ac5be8b69005631a414d861a825b16b45ff8d75170629144f38227162100961288005004a243c0fb8d57023e095417787530562054c181826718de0c0409685050b7a13a4176803d0fa504b600282510ea6095408f8d57004a243c0fb815708be131c1818267060231bc11d82ef056205ac28185ab0b3e0cbc14e812d06fa020c02a81458092051419885f114d62e5436c8a4a80932d4452c8b2514e6088c024412d868610742df8e5d05da04b40c3432f807607543c68145097e1e1c1d78782860705ac2d685b117fe1414274849b06f607547668ebf1d3100961288d57000a24440fb894f1226099c11d8c6f115600940ab8d5b1d22060c26185c1143a3972012c251122207dc012850509d223c41e2402584a2355c22f8911129e00140fb891304ce08ec0f5853f0a0616ac63788ab0b9a17ac012832f065a068c0c140258dd619ac3b08e93053a11441a183711cba061c0c180d906060b042dc8024922716b46ba8505115617147488912929f09440fb8d57000a0bbc158875302ae244c1338c6f0602286a489c5ad1a7214140a984e9078924461288005121f09ac480c5ad0a1523f627585088937390c00f81531a71117e6948074853b007c0a98e4e804b1bb4749845f004a0a7448d84b902ea126c37986bf09a224044b883d911fa23da22fcd8308be23f64be843d130123c62e285c302a60394474c10901ad22ae1588c5a90cb))) (q (q (ReplayFast.packedGroup 6 0x1cf63d6873c8f7724c418d894a8e2f10fc38b47ad86260c3444a47a1931e25f4385898c8f3f36ac3dd4333866635220b4c36d02d1185e20c83ef0a5e00741bf40938126185a3cdc83f061a213230ec61d08511e6612c88128327163c0c947978f2e2be4589821f14911e5e3cb82270442289a3cbcae5045a28c23cac30b03520c123c9c7ad1046037c3fb478d9ae23ac23c5c221044e28b23c2c7b110b606e43f147158e2a1e343c2878b0e2a1e343c28a248f1f20d445c885c8f1b1c54115822d044228ba3c5c22514451e2617b82e68e2f0ebc38b849c8f0f17042e285328f0b089c117822d15c519362e0864c8f07113c259477f8a9a17445d147118a9a1c423bdc25f05060c2c0d480908eef1dc411f8c168ee3007c0af8e4e8edb139c00d8243057233ac656830b082a057c1e6476784862b9c13480ab00ed1d9627581f70a111d861a88d9e8eb30a442bc475786d6123a3aac83d122a07c444541f583ea21f445d42c7857e0b1a3a9c07104d51d2e26c81c88e8b178c17645dd8bba3a023a0c06d04d51cae17282e9035a3b8c6d381168e53347c5424723847e0c2a11bc237003d1b661e18de08c0f0c6c2e985490db2181c644471f86921c6e2a68e7c8e33106c2098cd684b306ac12c46d984061b6238ac715146a28aa38ac7150446087c578471595d208a45854015802a305a1b8c44706e11c4e25c8dbe8b0f175c2c385f68e23357c598470b887e30fa384cd990615168627685a08ddf163c66b46b996aa144c586469b929a0c6c499428b8516094a339c40b06f9087631f8af9168a0874589463f8c7e08ac1108b068c7f2bb41128ae48c6b0d2c27d4631948a049455342d78432085416b8c5e86c306a41808ccc866f0cdc1fe836081a3034408e461b8a0a07ea143c0af1995077e0ef8287042517fe6ea808118c9069e71681a10301033606681a68bcf02bc0e345cf823601fc02c45b988220ce41bf45558a22334c32a869b0aa916363e081b9101d147628e8d750a1111ce2ff858c88c7101c1fd84d0864300d401b82cc85e30f0c2584119818a0462163c5cf0ddd013604e82990099081e25b84d283ab170c25684b106821d1a0e9cd770bed06564b0831b1279064e276853482c30f2c255412388a6123a01ec03d1c9e033400f40bd8a2a14445b9400784e2001a044c6c50d3e140415f8462810b091c11d80c280fb067c05b8c7e808330d41bf8e69003a0b5c10b4031850e0242010c4e70af1004e2768cea8023004c0448085099a1dc4020803f007a00442e68c510dd22f9c3b584bb19062edc5d88b21156a2a24163827908e6199c05e8199024603fc0e986348023004c0448085099a1dac3b88041007e00f401d80310976175c5db8bb116422ad4544870b004611cc09180bd0e3604fc0da80210f2634743cd84d30d761ae43578be703a62f5c64a8c83066e00440ca402188e6175c25d84d30d761ae434f8be703a630a464183330022333a009c0d9011202142668771007e00f4009801500fa03c4077816b023e1dac25d8bb716422ad45c0813703aa2b7404d8161058e09e43cf8207169a2bfc0fc825504c60084537416189760abc697879280fb022404284cd00f605842f3807d0e961e641578193058e1d5a0c9c03f007a0abc18c82ed05621ca203ec1610bce022404284cd0e82064c0448085099a2edc03e803d0b721c6c55a8125038e2b720c9c741062a175c01f8b21007a2ad40208bb108e6186c3a0808500260bc40768163023e2b0c0c980c118ee18c431f8c7285e3175c3b8803f164200f455a8041176211cc30d8bb701d60bc4092809b031a1c642eb82af04f21d4a178c77102ef175c642416181120214266832105e21d045db8449095a01ec01e8161062a1cac6218177156a1c6c0928adc82c32edc2eb8041007e00f45d88b21156a11cc30d8315007e11242568085007a004c3398c4302c21c7c158874505d919ce01e8ab5002603b467f817715ba049438842f188920bc2190c44901120214266877109760bc63a5830d0e2901ee3bf807b096a16fc17887410e460c3467f875885e312d43b88041007a1db425b8a8e80f71dc42e585bd006217b437586e90de61abc5f386bf0e260bc416185e30e821c243bb8919055e28a43bd857f04fa16242bb83ad17ae1db41e1876509a2134c212818f00f619cc19047538bda1bcc35f86e90d4e1bac357843f19c22f5c268847900ba0fd4640451b817a110c23c4205840a146a178c71305e21dc42e585bf0ea61d9c62187228ea717b4375869f007a00ec69a8c8501b21d4a389c5c101120214020803d0e261dac3aa848b055e132c18d87591d221c8a3a9c1b51a951c4e04480850bca13343a942f1810a00fc00982af06320bc42f28a1485e31d84389807d010a071c01f82f1154a1dac2f087770cce2c423b0c71300fa02140e38089007a00ec23884cd0ec20bc45548b27148d1d862388085007e004c157831914290c8618683208ebf0eb42bb4753808200fc5908bb10cce1e5c2f18757055e0b1e01f803d16420b1c55a474586320aba38ac7150ebd1ca6186875e8e2b33fc39446d985560b22333c5151bf1186e15782c71b0e2f922f3c771097612e43ca45b981d6372a2b9c4b907c514b61588ce6897f1b143688d370ad607ac24dc23504c912366e08c5088bf33ac1218c6a886f) (ReplayFast.packedGroup 6 0x2a6c2f88a9c831f063c0c88aae945b2acc02f8039145a2aec54f8ab10c0302843004a2d8be22ab21f7ca2703ae0e841f785b30a4635d2515c91508d5289e0eb855d03f528962e88d60944737a413349678b921a5e22b86968cf319e42288e3c8d2f115400f45ff83ae148e0fd84e50c35034e1b480d3003d147e2e189668533319404083b703ae0a6428f85270c350a6629182990d2d148e2ff8c6501020edc0eb852303f51a5e6328081076e075c294861a80d701ac34b4a1d80be018459b4a138ffe1fba20ac641082a33aa3dfc4f5048215e239ac24304cd148e2ac873487eb057c22b80d685330e743df8523003a01540408214800309c404e8001009908be04e822f05323362113c227072a0fd2508c81319dd25c64b88c06941f0c9c72181fc83a322b40e849e58aba2792506c243004127f62e085c50a6927ee2a184d90c6927de2ea84b90bed02be057805493e322b400f84f51b4d27be177814093cf10541e649e599ea14124efc23d0af5276608880d6939327242a7855312e92726519885c92e33a2439c4399873214124b3c0d70d3925965558a9709f22a8a4b0cbe71add25764ca8581132d202e4698315101525662c08a2892af0bdc44b41e58b8a17042e381e51bd20a2c29a4953977e2f1c5378a5507b6024a4a7c43f098211da49ec31b190524ce18d8c4c921324241868958923f10fc53e870a922b039c00f48fb816e23ea0b4c55b02d11fc62eb87f08e7b06940e3442b803227ba143c5e1085504be12a873c807f04bc1434031807e00c20bec17d0c79096e209825a92270ad47714297806e0a5a488c2b314250f9e2b083e6910315344404375842e0854161826d06e9243e0d48d50870b129c6054333870a0cca1c6c42f0b2a0db448142c5871a0b145ce400f801e2db2486c5bd0b8a18c2483c0e90d391ca614682188d7b0d4439446bb8f3a1aec35e86c50dda39546cd487590ea153c4f9464b8f2609aa316c43b19e5048610a8d7509d6141a071cc9502de081a016c43b0ba217b464286eb0dd21bcc34f86a70d7e34d461484790a361344016818d0242038c051862d0c9502e6027806d0171241606c8d1883d3083c0f44901854a18da47fce37060d23ee20783b2858b0b145d7421b84362f6418248f58bc2123a478c191031e14ea129c4ed09e2094a474c4e711cf346c002417b82f603c2464c4e518ad122624780c5091122ee12481e8912f0b9c174828d108d22561938b5a824b2b1c54c81251461086e146821a90df0aac31b45b589ae16d46be85788faf01ec29a47b9835e13323c9cca503fd1e2e64b857c897b17142824421884212f46e243779b3a364c0888d5c867b0cf41bb40dd91ca0d4447340db8f26036c06e80e10f71036e3eb80db11fd1c662ae8ce88ce31574283465b8c4a121c1824657818e058a31ec0a900ed18c619e837a8c5713d41fc4601866610143004609848609a21a0c34107a517ce362866b1b4613f210fc5f316562c1410f8a5a8be71e2c51b822d15d515d637785a1092215d22e5c10b056238c22c9c58f002514862c98cb089bf0d4427d448d8cae35e2215c4ef06e614ca1aac36f1b610bee2098d68859327ec25d8a0c8137026c21542c5871a0e4452742398c622b420cac46b0b86346a0a5c43f0be503f638c895681f727ac07e85bf0b82178407d868d029608e44b040fd81fa03ec2f185c10296282c2608c51055e0b140ca414b829616f4282414b8a7e32242e085bf01fa03ec2f0814b0d1a155c162c9f10c12282a0a5c53f01fa21bc4a482ab06361b3c29d8475029508e61868914829714842f18327172103f62f0899c81f703ec37585cb0bd903ee437816b0b9619c434f889513220b14155831b112e10ec45d8c510d9e0abc5f486370dd203f407d84c109b6137c33682c904f60c3469a848d06aa038c315865b0c7a08e40a582fa912f0b142f08719861a241a162c5e1112a264434f8719058a22d44fb8c91069a0d444e489d9111710c452042c58d3e1c642e0843b18a20b1445b85f3112d0b1621d869f0dae1abc43785c11192222c16284c1141e136c47b890c858b314437486a70876172c2e082af08f20b1431b84db02ea283a464c43b12ba254c260849d075a0f1238cc86f0bc217042df88e90dae10ec34689530e32259426d88f7119123a6346895691770c6c15580f90d9d225618988fb112a0c4c2f085c1120e23d421d8c5111762434260830f02ea232245dc2550e320c3c06188c8912b1a7c2f08313120e1b5c47d488b8026090c2bf830510fb0c645f4486f8bc624ba38cc5e10b7e0bc468181510e311a3667f868d140d1c6638c84cc8d1b0964612464583621332320c2430af9186616a832c87f30f0c2be407b8b8a16f4172407980f601e21d9c2911ad500261fc809907b612640a586450c821a3430c83b30012019a436c3bd19ad21962b386608e3b09fc38e484d83be3184134484798be085230fc4e70a11034e06980d50a61000e001861e908312b41ea483f860e094a298c5290a621722064c527019113260c884c8907b0acc66f8a129047079412947d388320dfa14bc401052d033e0678ee089930fe426447bf873a148c6a38378816300ec058809086730ce45fd466184ee1982005c4a7183d000e001800b18d90fd603083f50c3d0e363df838d14991efe1c1838714a5)) (q (ReplayFast.packedGroup 6 0x178c0c48211058617245f88abf1bc60b7c74e8aa715a208e419bc0c101350a5e158815d064a0c1a001c287155a17b4375869f05ee2e044e4843508620e042f18a97052e000c1088de901222cbc19b861716de0ffc16e8aa708ea247a1ffc2f71702172421c8bf10fd6382c3ec856f0fb50cde29f8b850a6630f45bc8567013b323c4704003886a10c41c085e30a1a14fc29a80251622165c2d4839b187a02445a18a450f1a2de40c4809d04e20ffc00142978a1a17142778e7516f20ffc14b8de90a52149c5978b6f170a09dc2b38473066d0a5e2f1850d05ca0ba458880cd035a19f455f8c9319f62e140cb8b43052e2cba54bc5e3152e08444358aaf864a024254bc2b105ca0ba41918cc2850f27241b785e3155e2a5c1434ab193621c4c4d44a978b8e0b742494287955e083c54b8aaf041e27241b78d150a7e0a1c00f4aaf93920dbc29f8e3900491ffe3ff8aaa90b32164556c5d1123f215c2a7899e90b321642a7899f1376261448f89a890b3215c4298859123e2182555c8350a9e237254ec4f115392a9626384cd035612c2551c5c31543241c2344a9f910a172254ec5c309de28aa067c2f705ce06bc0674a9b8896119a435c2b110d52a662f1853f13fa14d417681070d392a5e293823695230c9447980c28a3f06a428f466391e61f9a297c4470a5e0bdc548452f8a5e149c47a811305ba182c3314a918a7e2a440d88db9065634746f28ce3120e04440764a95841e14fc1438111003d2a4e29b89fd19a92a462f182e505c612143264a8f8b9a12e44574a8d895612b44098bde950b16541b68536867b102c19e4a7d83620242539c4bb005929c6088803491ff23fc1764a6b97be0cac0d88a698d2e12b223dc5e30872170c2e3802505da0d6407a847a90d721ac1834a6585620c1c06682ec94c70c647064a618afe2fa252dce0d133d296618a88dc817f244c05f4a4f821602421b8c36f06e11aa622886a8916312e46eb88b0949701cc0c1428583be0a123aac0d90ea91ede2cc859b012110462cc87b70822335a3f4c7e919ad273615881ab060d1d2e2a489cc86c710fc3a54023954228f45ae8b5914fe2d54011836287bb020460043d987ba292c1ed83d914c1292e5b283df14c50f765328b7707ba2d9a024c049030928ee0d684928e9b04540d343ef83521d32008c01107dd19de0088676806b004401a49678022259a069c01101a51a5e00886968a3f004428f4237802208da515c011145519e6008867893e300444f84915802224524f2c01113c9074600881d0941f004450749078022241a47dc01111f5243e008890e8f1700443c542fb80220bea34ec0110d391aa600886a886ef00441bb45218022148251bc01118fd0ece00883b28ef700443bd477780221dda51ac0111dc91dc600887709467004467a4a31802238a2517c0111c0128b60088c16944f00445b8429d80220a720aac01102a9288e0088e5c943b004470348ad802222b250cc0111d0d273e0088e42938f004472749c38022354249fc011197d23ce0088c148c93004432446038022180a472c011181102460088090803f004400f488580222f6a441c01117c121ae06682e690d3152c675482d896e05da404c809062e227240ec809062a2342302c6050dad1fae25784551ce91fa6606853c80fb00440398d3d14820f1403e818489bf16dc26f476b875a1bba3aac073078a06141d684a2853713b414d46fd80e609a236ec54f0a8221a2367c8f31be91a0e49f830f11390bc600882f102be0f0c180878a8c73090c63586408c4711240088157140e0f2c727461b8b8e281a300c41b194d0ec64e383b1139d0586008869702c2007a2ffc5c90a97004464b454386a225b229cc8e51386038440e45238022377c67f823f0d2d01260248186833b083c37e40cf819e045a04acb6f162214545c240298052025207bc0f7033a1b3a203c07304d5100e57a851515f501e66dd85c31a05004600880790ed50046238801087df171c34b837584920c2a14cc2431a0e0c242e282b103621b8467541f58fd61fa4446419b88922f8a0c7c18f033628642a889d08337152c2a289ce831f21ac4418543110906362e285c10b8e14e47338786820713ac0eb8506814307d43aa4069905a130441540218042015404083b703ae39e40fd405f8aee288a020cad314d205b4560403b831a01a201ac5e5008100860eb82991b92063c07a803b0042179401a8041891e1ce42e38236806b0a640eb821501021b741cd83ee8043075c14c828f18de372410a808118ca07ec010811f011e022c161806f1476063c07a803b144e188c602861b09d233d402080bb006a2d445cd8b3d176a2b840cc805f01420dd420184cd179d00d61d0821504da023c045806f18de00d41c084311cea133450e810303362ec45a68b97174a2b740cc86008337066c203837501fe18e4341852301422d2c1998b488a472b6c1998ad882072d3c5e68adf176611d420380a1020508de41982368533075c63a85fe831f075c14c8a27031e148c0eb803b1b92041c0fd8cf50c35188e0a2861a880b00e4202862287df075c51d828f0b65063e51381d707de0e6c0c785f18e72186a0c7ca2703ae148c51383ef073610bc0eb8a3b1b9231bc10a806f051e022c266826d0702186c0a28c05031e2a4454a85f11525063e55c818f145a) (ReplayFast.packedGroup 6 0x82c29f85b30dc602e2067c10b08e502e629f81830d3a034c29940ab80ca03fc089820f0422178c29f80ab0b42163c2ba824b1c4a16ca055c06501fe044c10780031392178c29f80b9019e02ac046859506da0b740b287870a660ee42e18c0f020e035c1738139074d02ae4e4800300ca044c06083330afe02ac1678de28157272400180c101fe01940678113042202e405580910216178c173853f0c66059c00d83d507d102ae29f804f041616cc05583f0819f02e403281131bd203fc4e485e30a7e033c2ca836d0b66095c37e8c1901a9033e05c80650226272400180c101fe083c1088a2318b2024408581b3019e14ac2bf8332819f084462c8091029a083c06085e31a8614fc2d9851b054502e603281131bd2272400180ff041e03042f1853f019e39cc12688f301720d04199857f08b20d643c34459923e116442c43418216178c10782e7068218ce0d9813b07550d066f48e730542059c60c80770f9d09362ca836d05ba0d0429940b99392000c06080ff00ca033c089820f0422178c51180b9021606cc0a6851b049a14ae29f80d30f0d146e6f48e7303ca169c06ac53f0a4d019607f81130422272400180c10bc60ac406a80650a7e13b42c786ef0a6614c4254830680cb14fc409830705ba0574048804f00ca082e30b83a480cb14fc03285b281ab0ac407f81131392000c06085e30a7e082c28d84ed0b1e14cc0f2853101aa0c1a28dc81307d10fbe1f789f8841703fc1588307139214fc2f185750562000c0608113041e084428d8ee702b2082c2bf81e50a4f1a74299451b90260b7429f8091009e034c1d244778172030a16ec59506da107205cca23012223cc05c40ff9392000c0608431085e044c10884350122042c16185e3023e107c16e80ff08e60624129caad123e11dc129848189761fca23bced70fe511ce0a88ea881ff14fc2ba818901fb2ab42f686e90d4e1bac357869f066603f422c88af01fe21d460d870b13d9116670584c109763b4207ec0fd151e22bc40283ef8a9e21da199caad0bda1ba45f3891f1452371c76b8ed11c150b764e4842f0226084421a8091031210c400180c1023e0b0c1588ee705ba057418342dd955a082c48f8253098212ec4d342538bda1ba435386eb0d3e29ec07fcd35087630a428d847708f203fc33f833284172ab42f686e917ce1bac34f820b123e202c36b8ab083cb0da422c85308227178c29f811303ca0b7418c847304a60fba239c3191392000c060853f01c20fbe53085b284a70c6429f828308e5038618c8c93055e382c3ed825301b203841f78e1100d10b7600189c90bc614fc16e83ff08f70b9409982ec85bb044c4e4853f075214fc16e847b0b4e27f223dc9c900060304556853f0bda1ba435385e305da041c2408525123e11ec2e444818a7e03ba16ec9c900060304556853f0bda1ba435385e30326079408985b30b2e247c23d891110460b721ffc3ff0c9909362bf8ea714510796089824d03c911ce53081930a6a170c546424d849a0c64530424d8a7e178c0c989c9150a0c942d988f315221f9a0f2c53f0bc60ac44e4800301822a140898aad1ba60bb4099810b0bda0ea40f286e90d4e14ac23d891e844f09e411341e58a7e064c29a85b309e20c14479824c8227044c18c8a610a7e178c0c989c9150a10d40898031063210c400180c10a6a14dc2e184f1073630f425581e505ba24fc14182a311e63aac06c8253955a17b4375869f055e1f6c69a891e83cb0a241294113939210d429f8a850006178c08985370c9a165c52782ec8227272429f85e303260e6c08982b1056627f40f285a90a7e0b7673981ff0e2a1c32105c7db1b7d044e4e4853f0bc610d40018a8505da041c08580910b2e03be34e8534819f1eb40978e6d11a61adc46c891d1111030629f809b86de043c39c8025041e19e2001c9c90bc614fc0778003096a27242f182c30a7e082c08980cf0b8a0b7416782d9154e133403f81a503562afc060809b17de0ffe1b488ac81372d6c55381990a7e026c29982978afe28a204dcad1154e0e6c522823901362da2067c1130416000c4e483ff0a7e0a5c32285e3019d0ffe089820b0422000c4e485e3086a191404881af0f11044e10589c906de044c2e382dd11e9044e4e4836f0416000c2f1853f022614cc1ff85e305ee0b9c6dc844f01910ffe24080c880cb0c1447980648227082c089853f052e2722089c9c90416084400185e3086a024408981b10f11082e001820b0c8a0ce626681af12750a1e2f187b905d9082e29f85e313920dbc012864d104e044434e40039392178c29f800301df10bc2ca836d150a003614b85328007000c14389c90bc614fc17b80ef001a064a077c28705ee000c4e4820b001b14fc00680cb8c2e0e82006c5e30a7e0a5c5be8b8107020b0c2d98de305be24fc5538ad1001a1a6431986d51506032c07742978a52149c1d48c210b65082e14382f700062df45c089c90702178c28682c30a7e2c4414b85351226165c05f82b103ca2cbc10586550cd200345688e9d05c6068450a429796222e042f185c30b8a13bc03d82e9019a06b455f8841022e2de42598c19018a126470587d915ee2a0c06f822110e500c61918aae8007272421a8431050e178c29f82f7000613b42d0858f0dde064c2ba80310a660ce45b4829707fe0b646f143ff948a))))) (q (q (q (ReplayFast.packedGroup 6 0x31429f84bd0bca043c029813f8a7e32e2029c9e5003610ac22980e5037900d608b8199000600d40298d1b0b8616f409f8c1d08d904fe29f84bd12ad014e01a8117036500d6001820b022e000c0cc813f04a600d4029808f076e0314046853f097a141465c85c30b7a13a409c89e5020e035c176814706320cac1fa85cd0bda1ba45f386eb0da21abc40c880b1a8a0abc1648e4b14f509363e983a480a7045c001853f049a141201ac08d011e14fc25e85e5021e0dac3ab83b71c7600d4229844f1436014c722881a84a7000c0f2c53f0a1505961408264827f066400187e713ca041c00d853f022e031425e85051972142c2e185bd03ca0f3c2e6813f0272035c12982ed090e06a40b288f31ab200c2129c2d704a6020403b41658352059462984aa84a731bc6ba8266827304e437b413f8a7e000c4f281070a0a079428585bd0b8612f468084b5027e04e406383ab086a094c018830684a704e41d5841f115e1fca09fcd01020e14fc06b813f0356013c053802108f623cc4878266827f043c68083ab0c5e04fa126c53f03ca041c519424b8e62235a062c24b0a7e10c406283aa8497346c2de85c30a7e32e4218850b1b0a12f41d583a1004211ec6d083f104c616cc20c84868473179413a422d8e8e204a0ccc1170332000a108c0811a75082e29f86e50a0a170c2758a2a83cb17140f24127948a2a0c0938ad083cb16f40b041b385ee06be0e180f315062b4406d85490f090586174816105cd069e27489708333001440e85530a8e217a0b3c433085a02420b0c10300dd0516041808d0389045e73c8002822726e44ac89ba81eb10ec25d85871a5e34c406c80f51b6d000e00180fd0006042e2a0854f10bd03fe2a0854f0f3503f64dc854910b9039e65a8a0a81ab113c68740d391021b74440874b10cd03364af8142819720c441d40c980fe3982060ca3d045a2bca032c71307dd009622485c8801b21e42a789fe8007000c4e48065001a032401281b101aa06c406080d2804b2724001800d00ca14fc066810b0196042c4e48003001a032406685970b2a14fc07e83a9004a193434e804f020e039c28f809081fb2724001800d0192033429280fd064a03fa07ec10b1392003400180c9019a16542c785970bc60cac1588477142217245f1888501fa0c2a085c9c90006003406480cd0b2a10d401880ff9af61ffa066c5e30a7e2a740ce80cc81a714fc06980ab0b662a1405883aa81a7178c29f8211153a14d2064c9c900060034032853f0192169407f810b01a60e8207fc9c9001a03242d285950b2e14fc048804f075503f611f87e681c321ec50540d386d2185c4568744819b14cc1b480ce819327240068003153203062f1853f01a62a74299405180a20e92006c003001a0304066820f05b2221406440cd81c22724001806501820bdc29f80251b7a170c06640e18bc627240018065001a16542cb80c105ee0da430b852501c23b7c66188ad05d10386158872a818b32ac1f840c19392000c032800d018a030430b853f074103162d2800c8183272417b85e30a7e0ffc172400d85ee272400180650bc614fc06280e1018206c407e800d0a6d03f61b684cc81c3178c29f842f0c8a0ce4266820f035e05141738533056a0da400f40c593920bdc00180650bc614fc070808f011a10bc1b6841105ba1e1c41e881306560b9c08b80c50ced03864e4800300ca0bdc2f1853f0182038407e800d1392000c03282f701a6038207ec0c11392000c03282f701c20b7c10885e3058614fc21a80ab006206240d181a9185e03f42998aa30ffd03f61cd82390fb22aa45238b6b15820cdc56940e18bc614fc29a89fd0b860ba4066c1ad022e031423540c19392000c03282f70bc614fc06087870a660b9c066886b0ffe241c0d340c18a7e0bdc06089c90006034e10783690a52033e4428a348183178c3eb406586e2111c17b8ddb00ca165c2974065888e376c1b788f50a7e2a54549400380ca272400180c101a606c406780d58b2a1332067c9c9019e084403280d3000606c429f80c10bc6014c266836d082614cc26385c30962057c34e40d380ca12d414b89c900060304067820f00ca178c29f80d5085e0db420984110b6614cc263825709de034c3b887fe81a73a5406940d58bc6272400180cf041e019406084cd034a06ac06a8065139a1ffa06ac53f0302039434e8e13003d033e03280cf036214fc4e48a850006030426640d389de10ac34e40cf8a7e272403284b50006030414b8a8513fa0a1a055c42f086a0242032c0ab00ca1ffc05cc58f09da33ac3f34065939202e405587ff10260b7400180b90156044c03282d10bc6172c18c853f17d215fc33185b28157044c03282d9041e08444e480030182178c29f80ab09da10442c78533144614c45f6816103c902ae05c8065022608444e480ab011a0b74409832a815702e44e480030182044c03282d10632083c10885e301562f7c530853f0b6629a407040b9800627240898065041e084406085e3058614fc218842f086a00c40488189017229ac2ba40b9883e047c53580fc8157172c23b406580ca272400180c1155a17b437486a7023e0b0c0558a7b123e094c21d8481055e066423c40ab815627242f1853f0c1a02e42ca836d0a4d02e600180ab019e183408989c901fe083c10880c10bc614fc5118091009e) (q (ReplayFast.packedGroup 6 0x63417481df04260c1427882d902d214cc5798b5301f613e452d410d8a7e03142d98275000623cc11789fd0a6e0da408680158f2a053c12f8015127e060a117c53f0b660314479829f0a1a095400181df0426078400e81cb0f2a0f3c16c832716b22d5c5b08b2d07f62192063c5a5018d05462f686e917ce08e20a2c2b900c9031e29f80c5018e01d40018275001a27942178e79042e10d40f2811500060bbc16f41158036056c0a982b9141e0c2c0d182610305031e07e85b1018a09d400680c70afe165c08a8151096a28a208ac275086a10bc062800d018e165c048857f022a051401941af851639ca0a2c14f1989045600182ef018a09940ef863f04ea031c08a810c8003000451e411584ea10d42178597012215fc06280030a7e045471985ed0dd22f9c167411586de0d0408a40c780060bbc063810d0a7e028c217843504aa1e4c0fd8261056e1e540488b43148a2da4136822e818f0954001853f04ca077c139853681470e6c0108536801b031429f8275001a10d41508083010216cc2ce8e79018d00ce16c8be8801b000c006808f035e0864062853f04ea00cc046842f065a0e0413d850b1a3617140a282af060a0b7464680a285bb10bc3ae83e8855f1c74130875d07d509ee07e81af80060034046808f0a7e09d41968d850b2a0db4542878703be0c143ff40338006031429f8275001a0bbc01982dd00ee06b40d78003018a09d4217814505de279400d808f0432023419683810672097451680a380060bbc1aa8be9055e2b2c52f8b0d16b2028c02d803704f6132219cc9e5003614fc03a87cf0eee271c01e8657028100ce13a80c505ba279403b801b0a7e01d4001800d011e06b4046842f065a16cc133857f083610640198e77007a122c2e685ed0dd22f9c51482cf0a92094a16ec0c50a7e09d4006800301fa06b62178595150a16cc03b884c82bb057407084af0b8e0962070c15d0961031e711831515550196479825d0f29003600180c71c66031413a800d13ca0194070815b063219140018275018a17b43748be705de279400d837f0a7e01d410b8be90bee39dc12985110a1e2c3a0adc01b145a271c11d8159012103860018e330a7e09d406285ed0dd22f9c177832713ca006c1bf8075042e0d545f485f70d7215fc25a82530d2e03842d984311cea12aa070c9e50a7e01d434b801b053e23cc070815b079e12ca070c431035a142a032ce790019017e27280650b2e017c16e40658066099a006c0fd04ea031429f87ff001a23cc0488597047616cc133843100ed00360638275018a1ffc0018e330bda1ba45f382ef06b20dc42bf85f51b7e0c6425a8065102600346e3833901c10dc612a853f06e216cc139c39b170a2d0c5b48a4504e608ba032cdbf096a0e640324359818e09d43ff80031c6617b437486a705de14fc2d3837106b20da41d3800d074a253c32281a905e603821d3c00305de0e9418c8e0d123d0e9600a81ab1bc50e66409833982ba230c25942f3902612ba00ac53f002a27f4183401583be005464540f184b207f2063c27501e2031c00182f31b0a06ba063c27501e22794084800307320ae419c81c503fa031c4f743398572042412c83388733000c13a80f11b0a0bbc1938b5b06ab000c34d85491b650b7e1938b1116b62e14288869a835b32341f840f1818a09d407880fd000614fc1b7835505be04560c685e104b21e5411f8883092606b408a830686e31e1c29b81df0f290b7e0e1800305e603cc16c8327159629fc3c2854f0e1d03c6062827500060bbc07880fc821b000c16c889481e30dbc1aa82df021a114c24581a501e22fe21aac53f11e602442cb835486830dbc16f85c706810d566ee853709e2077c7394341821a096424540b18c2202c219bcd1b0b863a9451942c98d360abc129c2c909722802062c0c501860cda07ec10b01f903160628549022f094c3ef83130fc1031608b80c48673301c68d4337822e1c342a480c4866731142f0836f088e12246854151815605443f58cae822f045c187c0c305cd019625d806485d316cc6308536836706cc465830f11190b9e3d6812f110d0b7e2f0836f0cf50b762728537073216ca16cc0031b66153c3dd41179cf2045a0fac5e106a9045e08b81f50a9e20ba05dc43118e2349c05d4117862607d418b8c86818b031408b42d781862022167cdbf1c22216a151c3e91de6131c4094287922a342a13ac9c9000a095c2a9881c84af20d418a87e284a70c5c41742399b6617d20dec0050fcd06ce18683131131014e63780528333288c0c34197803e28cc419416d88a608e20b2c60b09d6289a0b0c4d70a0904fe1588d44822f223c1878317119a030c3fb40c586260c3418a889b01861fb205dcc1f0741014e0b28214806b29bc561816d15b9002651985048007000c09f811700a6094c01a816b00060664062853f097a058417b81b30186279403a801b017610ac0a9829d045a131c1858abf05120c945bc8b811942065c0558a6700122df20d9c9e5003610ac0d941618006066408b80530a7e12f42f282f702c204444f24053800614fc65c805304a600d408b80030332031429f84bd13ca006c21580e50366054c1858ca1030906ce0de830d0366212c2a48962836706f42e681b2837b382c4b48a2883670c342f686e917ce323c70889191299014e01a80030332) (ReplayFast.packedGroup 6 0x35e46cf81a1005e00cc46b88d301f212ec3f88c8317120d1c23e827d02ee06ec0db84048067136c33685d3054e23dc63383210066215a04fc001013e217c4d089b911be03de0f98a24813f00042e985e90de61afc37886c909c2067415381c9022630ac26a80f7013e12ec4cf409f8ba617a4379863b031e0b1c04f81288393216c63389b08227174c00081bb036e063c4cf84bb0225067641a89690bb9063e37586c51af2367c01786d119ca1bc4364818f09c21ba40f981c903da1cb442b84430882067431041cd8556231a0e5c0010ba617a437586d10d3e19ac3e3845b11ba005415380df0582310402d81eb135215bc6ad844f01aa055c50385b7018e1d1c48b8e2c835f2e2440541a19ac2136c08dc1eb018d046608c85cf0e050466381811b0232068409341ad91ae069e18a880e833b13842c1835f0a31063e2708585040906262c6882a82ff0c3c3f340a3873e028a0b4c4e5034d056619289cc81a7034c0c741518bae253a0a6c54d0d7504962ae850a824315640fa411d89e2067208ac0b70e79043600d842a820b0a0409040078446001a07dc1190e9903c61898890818f1bf44ee83c4818b0d1426e84fa8067110c01940c18aca20d2052ccf911bd01ae56781b509a612d4291405b92960c3446e404d933e34d44c94037818606ca019c66d01f2177c16681cd04f2082432785fb09c611042dd402391be0c5440b401594b22052006c8af1bf9000613a800d002a000419b80fc802b000429f8015001a09d4011820b006630841d540338dca16cc75a8cb318ca0932011c00101f900562d8803304ea10c421a800305de008c03b80011b9200340628255070204143ff820b03861e146328ac914ba28845638acd00560052019c5b1018a09d4218843500060bbc011807700023724217800d0a7e34ec11f823b015600dc4f28d1b041632cc063815903aa39440e18c650cee131c08c80330f1a0494288885e806f07ec011c5b104ea10d421880f101890056138804c8003031400082751b0a143400182ef002a165c01182d9064e016a011c015018a09d46c280230006169c0fd8037184e01460d486e0806f1e4c0fd826104890056011806b018a000400182ef04ea361400a82d9064e00da011c00d00d60314000800305de09d46c2850d00a20b6419380230b2e016e2d3805a8047000c062800104ea00340358051064e0bbc6c282d915e60e045b08023161a08842aa84f916a5008e00180c50a7e000413a800d00d6014419382ef1b0a0b645ac8b6107f616cc150829f0666143412a81df0426213437e8b2d003200740e584f1045e1984046836d0ace04742998b570b7e0f4c3a38c43095a31943a480c10045014629f80150b2a165c2d3843704ca01b411f8091143a22141b48c4300a1005629f85b3053e01040528a850a6e23cc1b48014814b05a40ef8213065a091202dcb5904aa2d0408681af014a2c340e5827101f500de5ac853f070216cc1748b61053e0a84646825d18c20db41fd809114be2cb4586818900b6026413b80370cca0f5c1ef83db187a2e32035c06b04ea36143ff406b829a169c062814d053e003429f800104ea000c0208115196631c4151806a822b14fc0628003001a053414f8041054209d40d688f3022a1e520a6c0c5001a09d46c2853f029a02ec0018a2f0f26007411f8077118228b20a6c0c5001a05161328115847e28ba020c5c70b821a2c4fe400184ea031400680030a7e00045518d850b621694020810d03be0834739404193d614d2000c5b104ea361421884350082000207dc2250d29010603b87928003000c02080c5064e09d46c282d905de2d0421884350a1a0e04579822b1682095469d826b03be029c0008b0c808309d400680c51b0a03ec2d8804103f61e4c6b18c26808316942d88aa304ca08ec11f8041015503ee06282750b6210d42188d851a7608fc0fd8435086203c603b826a81cf204c15189cf04b1031e43e815a808314fc50e888506d20d0c3c3879880671f640208b7b0f4e1ea41d787ae801b00cc13a800d11160312035c813070a03c202fc80501cd00ce006816b018a095413a8381000614fc06382ef0066017c4f28075003610ac1e980fb011e02341f9832d053a04540f28c8d06aa2d645ab8a5f07b602640358428822b031429f80c70066017c006827513ca006c00180fb011e02341968075053a173408a40fb8006031400680c70066017c13a89e501f614fc03a821705de05142d382de828b031429f82750006173400689e501f601d408ac21705de16cc2bf8151020b000c19385490d362c341128b4081f7006c0a982b9138e0c2c042853f0b3a07f446085b303461dec0c1405f81fa00ce00180c50a7e031c177800d04ea143401989e5071a01d457e801b08560f3c02f829f054223cc6458c8d028a06240bf832718ca29145bc8b1116fa2d6c04f822680bf2bf413a80c513ca14fc03a838d00060bbc00685b30afe165c10981f51c66131c07d832700be01b4048810518ca1e340a84105829a041475440fb80360a744608114806700cc2d380fa82d3077c10981e10f2900ce07d85970b2a15fc062800d04ea08e40b4803284730244036864a82d3000c29f814f10fa0c1c0c68369139d04360ef821303ae099207dc0c5000614fc06382ef001a09d42d9829f021a02341b68a85065a))) (q (ReplayFast.packedGroup 6 0x8a017c02f000200cc00680290126174c000801514f6136c38885e91ac2207437886c905de044c0c780ba8127174c62280930bd61bac09489b11352194c4c941298da20682049c0d50e4e23cc20381eb0ba617ac37586c50cd61a7c3688d7911ba264c02d89050125039e1a58542805f32cc006402982fe174c00085e90de61afc375869f0d1e039c12a8033023e202c017881d1bfa3b0c0948a7b069200a42324129901620746fe84231a4e06d4405803305de2df40668c331c6e2de455f83af02de2042014c79d08463b0c1f28173005100be000804d005d0496469830d128103de6d688d881cf00bc00080e3809a0012070c8f30e820242014c1910051037e086809e818b039404f40bb833a237a04fc9e5000900be0bf800d0ba60004017809f002a29ec35e880a813f04a44d88993130a237402d85d30bd21bcc35f86eb0da21a7c335809301b201ac48e89a88127394c2308c4103d610e42db89a901aa356c50384c3075a23cc24d856c805f0954019800d188a000440580151a4e174c5d183471ac200bc2f486eb0da2136c374809f062a0c4439f88d9075e024c22282ad0b75027e2e98ba3068e358401785e90dd61b4426d87210fde204418688f7075e1114049cce50ad2337413b81ce809b0bbc0db402d800a346c218812509d629040fc400d809a00b400680010ba617a404988db11ae1ba45f387f11cf225a2049c0010ba617a43748be7062a37ec4078e790bfa008a006c0010ba617a4375800d017603dc46888dd0e222352006c0010ba6024c2f486f30d7e1bac357809f0fde236c46b831101c6231c46c8a11089212d4624800d099a107c07380e0813f00042e985e90dd219b4153832117ce1bac362881d062a37ec00a880f0e4a136c0628d9f1af207b447b834f190612ec2108443063e0c7400684270c41024e2f486eb0d8a20740d78014809b00b401980010126157404f85d30bd21bac09c88d711aa01343f382a501be39e403a821b00460bbc6c488348273174c153880d009a069a04fc55d032a361437281391705024e01685d30002024c218809f0bd21bac05d80f70fde236c46b831102e6231c0bb84b507ce0fa207bc1e11c3902ee34f801509b6073415383150c6e29ec21d880e813f0004693846718e202ec21c844b1816156c1f380df0e6e0b22049c02d0ba6000404980f70bd21bac34f809f03ea058400a41f58ba63a3c70e41e18d8a05f615f8d7881ef0bbc68e85d30bd22a0c37586f30d5e1afc0f080f7054e1fbc46d88d711b205cc10340f789b618dc21c846a812700b42e9800101b2024c2f486eb0d3e005407b816183ea2032049c02d02fe09541c085d30066047c00085e902c21bac09b813507ba05f43628b83148a299c00a855b012608246cf8d79043220d41ef8aee8413174c26d811317e9081618587950cad058601685d3000217a437586c5002a35e469382ef02262b443f788db11ae23640b78ce0809b10ec0b08636805b00b4002804c805b01340f2802d1322267421d800111b60a9c39b8d85136500b6026802d0002174c2f486f30d7e00cc1028cf102fd00b602681e50066081400085d30bd21bcc35f817f041200b446b82a7061a251403586ab0e6e36144d0402d88763614105843b0ba617a437986bf02d600b446f84b70e6e236403580de841723dc26b8d1a84131bcc35f86eb0d5e263446a830d128601ac4c784b70f41081607289e4809b079402680010ba617a437586d10d8a26444ce89b10d7a10ec26d8d79130621bc0f5894903fb031c061404d8ba60794026800102fe17a437586d1034201cc4c9899f08760aa20e6c8d51a6a235a026c04d03ca00042e985e90de61afc37586af061e07f44cf898500b601ac0e641fd8ba617a437986bf0dd61a7c36284db1af203dc15f830d11ee07d44c68943087e01ac4c7409f81ee2372026c0d90002174c0f285e90dd61a7c362804d013e35e20fac5e90dd61a7c35e8d3512fd07966bd803283c326144d8899f039b35fc4d441cb8626235a0ddc8d701e30c4c45140df854e0732019c033126a00cc3e480df0066206206fc03300020bd406f81bb1375037e01980010ba617a447088610dd619ac2e982a718ce07cc64782c10b6e036406f899708da34744da85c70f9a26b2023c0f1117d00ce0238033039333b445f41b991160012023c03305ea000402381bb1261011e42288bf09b607cc6f84033839200cc00081cb008d06266058812808f1f9c0f0805703d6174c2f486eb0cd60bd412b80471ca6062470f8a7a808f070c3f788db0f6a23440dc80468313174c2f486eb0cd6394c18a80d90f4a342c0e1811903122b420f0c2f517060bd412b8afd0eca015c2d682171471072e00080330aba0bd45c141c98066000417a81bb800a06de2ae8b82831f156c5c1403385ea00cc00085d30bd21bac36280151af2070c08987ef0f6a236c0dc8ad082270c546f940338002174c2f486eb0d8a044c019818f039632cc4c9418f8ba617a437586c502261b4426d8d7903d6031c094c4db0ba632cc0948c6711a61af446a412990aa1af44294113915235e445c878f03e2221a04fc09f01ef235c46986d711a9027e0f982bf10aa34d442b4033800200cc3e087b50f8e03dc3d8403385ea000407d809f0a1a1c0c4cf899d0ba617a437486a717ce1bac36886c519ca) (q (ReplayFast.packedGroup 6 0x3acc2af858f1636168412482f1053a168412486ef11820bf402c8173050103060aa8013001a0b9c19081e311823304060858f04490306009800d03c613dc0ff82ef11821ca46328cc10181055627b81ff05de004c00682e705e20acc0aa855f15f2028416c81e303fe2be400e8b1b042e169c10e878e85b32dfc0e488c11b6a33045c385b3099e0ecc56a4155802600341738155056713b42d0858f0dde0c6c04283bd1445055600984f703fe003416c831d02aa078c4e7872905650b66009800d05e20bbc2f786e9098e0b645c04281981a0a02190c3c107d10b66705831305b1030651c80c0847b08f46c6430f82a60c2a178c30f0b860bc218dc18106350c7e1a8845d08c90c761e084f306cd06060a980e503010c6e58d85790492007a187c3c3140d0b6645982d8845715e42bb808504550bc61e18dbb0db2055c0ae860085bf07ac18c85b509f900460ab801119fd078e16f829c8173085c63781e280272a0400680b90026150401140138fce0bc4009830f150237ec0068311063214ec25c8e2e8623090c0c889cf19cd0c3e2e685eb0dd22f9c54088db001a236414588be85e3003400987e7059a2a020d5c3c3089e1c9c63d8d0303560bc41f68071012214844ef42f18b4a277c0b342e98486075216fc249145901e625a807885bb0eb43fa42d9917a224c45a8363116d0a8e38982a31b1d0b361e186410c72170c17842c9897620a2163c01b02c5021e69b89610d85004e40582c7062a233c163827503d6003418a8c890c1e237c37587e515021b1400982430a02166c1a881d5010e29ea163c5cd04ea07ac163800119122fd437584db0cd623843fe8e53011203642378824858f09d40f5860f102e1f9c2c98a8084eb041c00a880b04ea2a0415887e700060b1c0d685d105920b343b388191bfa2e8c2f483530dd22f9c37586d10976052c6418dc5066a0c646a08cdc859f130438b42cd8ba21af2164ca810fce0d2c3bf876710310b1e54087e704ea000c3b388190b9a2e8c1a88cb314f50b062768a34856713d445d416d803605b20f4c4f103d107e62ad81f8832313cc0c840f58bae03d2157c4b518450ab6320841507990226362808885570964266428b86061c4c18c857f08bd09de4fd879d08460d2c5c484b909760f841b2839681130d44044427386a214020f1c1e30af109761e48812820f2bf4139828b0e320aac4f288fd0aba19c413b825d055a16f42e285c300a6041c14d42ad84ba19c42e285c313ca15740a9868705350aae145871902fd0aa6088889685170014139410781ca041c2d7828a854715fc3af429b85ee2e0a145c2ed004e324c132427384ee09cc12e85ef0dd61ba43688be710322a0409f8022850b023c33741e9856607a2140c4c717022dbc5be8a4507163b2a13dc249143909e6409878284ef187c0064275801a09ce3f38767150109c62f08a3084db196c47985b282cb182c274816484bb14fc674800084af163c2d086ef03be124429b424d9466259a11ccc7d0faa15ea117c4ed0fd108ae1de8090844f16e43e9857a8077262c4e083af135d00e65a18b6f15a22da45bc8b1114ce2a9c138803907fa00ea112c55b0b65088e42e88530d9e2152110c1670b6508661be81b6835f06bc1d8420d86a21ab2105c5210af1082600f83cb0f15081e24e8bd5087a27a20fcc58f09da30b20fac9190b0212fc38041ed8a9600920f2c43107e107864e989c5075e272a0eac3050f2a0cb20e7c927063625020e6c15708aa0f2c25841c9811e39920dbc5bf0b7a0d0a0d7c1af13ea0d241a689e2835f0d2c1a689d6834325445ad419d942e12ec50441958b82171c0d88a3a831b131c0c64191878215f20c7c4130af5005e00b84ac831b10245c0417786e606320b9c4ed02df0d74354801e81c7038c0b7838f0722295a0b7ca5307262f220b0c58f0dde0a142d041398b1e0a6a094cecb12a5046e2a5857881c72e9c5d08395149903160008b8281272f4c59f8567178501ae5dd8bad0ace2cd2007c00f00d6370c521403380662da2035cb63070628fa026cb75162a144c5c54033948a0e1c5b7402993060d444c8400d801a24d4019804d001a00040bf892f00d622fc494830d062a24843fd80290ca624b2035c92f125622fc4948315087619443fd40338066003402681c902fe03ac1e28a410d123474704404d801a24bc0e48001001a05fc0718093006603142f786f30d7e249c45f8929061a2484035892d0d22013449240e3801a07940e44093801a00cc0008927126222fc67686cf1af624a2006c093001a39b2049c093001a206206ac15703a9022626f8088812700340198093188a265c2e98001136a17a437586c501c6262403981b919e626ec2db843d135a035439388f31b16101a071c5d3001a00040198093188a265c35e80e31375024e00689a3001a174c0198001136a17a4049898900e6046c31689968237174c00085e90de61afc0758d3d036a344a049c00d000226d43be877902d600cc08f85d30bd21bcc35f86e917ce12ec64187f11b8a134c18f831d08c61094323402f887a1d54620402d89b6046c6bc4029889e281c50c8e90801b05fc017800d0052174c0008cb3005a37f453d85e90dd61ba45f38a81012602ec70c843d0e2615cc2b18900817738bc46c4093889e024c3c884b507ce12aa049c5811cf2) (ReplayFast.packedGroup 6 0x3f4367435984aa1f9a1aac28703f50d0e0068e5e858f28b41638308867b328c13543379c7e0c6e009801485cb0bbc1aa4287803a13d412082868597007c4e7872283b3076400f40ed800a03b215dc34715010ad64e0803b0d950a1e2bc89e70af9076e0078a770f79048e0dc8a808183030406140cb86d6048c065848e83b3076c0ec8a79184d01a623884bb00d10a0e14985ab058909c63398d6684bb2ebc5e58515163d05060ab814084a723840008d78845b0f0c5528d02829317442f486f30d7e344c6d484bb11e2162c2c4814909a108ae2e982ca82bb057411642258ba21a020eec2b50d0d06a6209825c833f06a40cf40678b3221b2015c02b00cd05de272807504e205bc1588176834300c4296402f8d3e1abc017419d82a617fa0c4c0030bdd061e14f83368213042430f417b815608920aec0410311056e0ff827481cb077c631826481a700c400640d1856223fa035c5e500d5010602083430fcd01ae1728a1b05ed01360068e3e808301040ae80d102be034c07288f304ca013416086e50b563bca026c0d30082056c0ae806b01ca23cc132807301a21294552804d0bc21bfa026c2cd01a601040ad807102ba01ac0728091189e00344df88f304ca01cc06884a5154a0bbc0fd8dc91622076c0ee865b05760132072cc4900d5034e02080d102be057411f823b003e059c77940d18962171c391869680830eec03584a7078603442d3829f11e616b40d88259098a34ac184804105de077c00685b901ca2c42068c0d1077e01ac25380d3184e007a069c265047e007a068c06b077e0eec253801905721dc412c830b138608ec038825280d70b34409806b0b620fa2035c3e90956115473b815b003e3784257877706c209940eb81f700e2113c2e385c30b7e057416684310b5610b42d2833d0cea17e40c38031000e034c4b7800d01a2067418d806a82b705741f68613066e059a0a0c61b061504862618d5a8213139c32081f70eda0f2c00f4103887a0a8a079c2031621039602689be80130394079800881cb361428281030456085a005c00b0a15008600682ef137e254401040d78832103c1d0400b8016002205ec01914e1013e588804d817a0132010c6b916bd002e229801b003200840908cb9050603cc1ac82870212013c00689bf1a3617142de8739180e1d5c005814101ca05ec01080f316222e0c2888b8514a2056c0d0400b8736114c00d80190dbe069406b800b0c4e0fa451384ca86b3008414180f31972006c0908cab18ca020c05983f1079e32ac0068355937e2c441ec8871040624e2141ccb908a6006c00c802102420d541b5839b05de179408888ad06ee0bb40d8835305ee013c04882830b650d5600c83a10166319408485f086a7106c243434f939e0c2a033c3f707be0e0c0334099883216ca033c0990c3a019a1a4c44f1bb50d1e2ae80048533055c1218298868b000c29d434385e2030a126c1f704990a6614c8dde868336e412d857a867730642d38868867310f435243378476099a104c15f04110cd619b80048667103453e432d8b86171406b417782ee05ba194c43f0982331a190cc110799021e2c08086863b00046f8431b88ea2ada174c24310350b060fb801e849f391c73a420f93a216044e940bf817e11ba067c8e103e6218205fc0cf001a119c225844701d60bdc05f820f143908be061824e819f13b42d082e90bc6033c12482b1153d033e17486ef067e08bc2f184ed019e22b40128256819f0b042f1858f088e033c09c422f8b1e1bbc2d083c10636033c5fb82c10ab608ba067c4ed0f7e033a18dc6ef078213b42c7811d019d0ba6276858f0dde0ba42d0422f8b7e111c11742e983be0164693849113d614f212bc55b0aea178c12b4007979e2efc5908bb1169a29542008515000d0b7668385c50c810a465068243032228b44e7829105d10b66186892283bb120c23f81dc85471bac37486af17ce0a8a0cfc2ff1a9d061e071833d052506160c3819f03090b2669c8c92817f16fc05f42b380060ca2154ccfb1926099a108cc6f042a1474108406f98de01bc182422b8b8613a4115429d89720b22115c5e5115a0aa400f419f833e2c62079c5e50455036e0798a8b17662c8c33380da81ff0ad407f42819a4a16e41bd833b095509fe0b383ec84df2434282425382ce0fc2128c15706160b7463d42458bc616845fb819284570ad412842298f560f4a096c12d0bed02fe2e185c7017d06fe1a688ee83032a6c50e41738062056a0b0c449002d05562b988d882731bbc606813882171edc2bc40ff88a62762065c451003d030611f824481730d341a5897c8143022c046859c810b039472b40598026016427b80a10b620212050c0591482004a042c0730f26101a02cc00d09ee030421880590a7e0554069405980260034060843108660b9c178841f02c216c42d2808505ea01645248b4505ea13dc0ff8af9014208a454780ca810b2c6c1788433085a10c415980ff010a02e41bc85c50216096c5e88bb3179a2c8c28a825282c316ac060415589da0582085c2f10b8a096c71c40858aee15ec0428a230302152a07fc31b037e08aa060c00d018214fc00980ff021616842c78085163616cc308832d03c503fe006853f002603fc27685a10b1e16cc6dd861104fe327461d826f030503061738013001a13dc17781550182)))) (q (q (ReplayFast.packedGroup 6 0x140c0fb855d0aae0ac411b837d0252001c130863d0cea02b4102830b103638dc5f1801b03a204f2003c12902c6020c2ab855d00a6140c0fb82b1046e0df4026820307a2304c150859f068e084413383010072073c2d58007015e05cc5e3803514de2e940158bb0800f0a0c76580068073014c28181f70aae01341088255110a056c51582db03a2070c01c41298b56014c2ab804d03ee0d1c1088d2b1c6e0b8c17b811f02c601fc32b82c704c2020c2ae8503056208dc1be82c304060f4460982550cee073c09480af02e205ce7658e0b14da0c5414e881e82e32a2456e8a6f02e22ad2094c2c50251058e2ab804d00a607dc1a382110406140c2ae807702c6023417083d1037e0c94158817301a208dc10c82c082c7013402983470aae07dc108820302c60576177800d02b9058e2d580530406140c0fb82b1046e131c409804d068e01dc0c380910aba167c2ab841d0c620dec00d81631a5618641ec880a8407355c15d404d80a62eac02680530a063bd2026c1b91502013410181890372155c1588022840706e471f404d8372013454041f18406218a026c291037201320f7c8c50406210a091c04104b6204a029c5570246187c006876500a60786177815d962207bc43140238dd22f9c37586d10046351440c41238a12048c0f0861f09d205740f880410b7a155c3b2805303720344018842d07d107c615087528247048c0f041ef937e080c49b41e1820e0d1c71f40df8372037a04fc153013d073e3998991039e12d425c898f11aa0c344a185231019073e4cc81cf132a21542a487910a7615fc4ae831908be37fa0edc1db1332073c307899483b707cc46a41cf91aa073c4cb8dff0b261e8a0e7c56111aa39e44c984db039e0c744cc41cf83e621520dfc00d05c9056e2258ca8827b04f40ed40119cf20044321815a802339e40df815b0dde06a4322801082b701040ad41bf808239e40ad8323064a055c1178cb6836b010473c81890dd61a7c0da81890dd6000c45486c5062603746c0885110721c7c41b41b5913e2284451865d1139052618a882a80d30c54034405d80ba05220b2c44f119105860e4864481bb03741a581be82ab17846d8415184860824683414d86a23484725412f8372363419d86fc81cf102458e89be80c33b2c2638bcd177e00040f0405d80ba01843ba814d0e8501860f5812f0e4a1e04083874303721cbc0f7873a80bb1e040a8877d000205543ba81610dd61abc0738781001a04bc392805d00c2030c158833503721da40838cdb03ee1dbc0b286970d1905863c080010bdd05566bc8d2319c905463b9812f0e4a1e040a887750052029439d8743061a1d6c158829919ce1dbc18c84b9068905463a1830d0eb6355c6ec414d83e61cba097c3150e8503ee0c18c2f034a0582073c75b061a1d0a023ccb3132100a600680590052039c05288a701f6029401480e9008e174c097814d113904be25a8013025e22c46f6412f8a9a17ac37586f10de61b1434786850d7e09da07dc0a500b2227c0148059001a039e05c846680a3090c31c82dd00a215ea05cc44d0892112c143801e805303a402c800d014a00a405c897d125225b407385d308460d5c2f689950dd61a3c3b583e08173016407d896b0a9a02e473e40fb801a039c36783570a9a37b444e859312ed00a607480590052264438d897281d304bc07481cf00b2029471a86eb01f6054444f8605114105463578059001a004c0aa8125053205444c041558d5e0034009860502aa250c14c8151131d055618688d481f703a40e78059130618144c840e9825e38d4374866d0dd61abc0e7800d0026029407488a7125e35ec3e280f911b608ac1868319129218e43118243075a269c0aa843f094503a637486a70026073c00680a501f603a40f88891114a3384416874f028e06d462387b283e3004c00680e90dd61abc37481cf1af6054449681f10f850546670815117ad07c6009800d01d21a9c33681cf01f21d3c46c822b0632117c2bf8ed681f7073c07d88c70dd22f9c49e88be81f7004c0e7812f061a03ec49041cf825e003400980a51146073c4cd82990495073e097899d12560294451800d17ba235c374830d17ce0a2c4a2415586160adc51740fb9af60bd43cf80fb0e0505460a383ad05b904be659812f0b9a00340fc899509b2150402c84f711aa319c111412f8b9a04bc006835106ae31443758c5d0d8a1a7c18f82bf03f2237a097c059001a004c05284f71306227c4938cb312fa31443748be7020625040e78933060612d44c08349130e1504303822282070a644c084b9020617141f140fd99121bcc35f84bb0f3a1ba43538da90a7609f40a882251d5e0d6c1da40e9839a055c13d834e814b04bc1ac80fd1536029412a80c301fa055407489cf04f6078c2a589f10eb207520aac0fd1a1602960aa854101fa095405f80a482ab03f412a80c302aa0c4c705853b063207c418b83070562016448582f4862f095407e831311b6030c0aa814711ae338446c41f184aa03f418980c302aa382c2638b8082ab11240e689cf0d1903f607e83170626236c12a88d714e61cca07ec0fd00060c4c46d831704aa1fbc46a818902fe07c417382f10562055207ec0fd04aa1ccc35185cd0a9a379c2f441f18e661b3c46940fd801a07e402c84f701fa150430781f1044503f627b8995130e) (q (ReplayFast.packedGroup 6 0x215a05ec52d04860684472818e8177372407940b5801a02cc65c8007037902ce014807e815f02e4234407f815e01fc659899e80ff24c42e98001136217b437486a70dd61abc03f80af001a02cc3e380eb016a347402440b5896e10fc5eb85db075a1bbc4dc40b388e2047c17a8118815f00040068993066e22a402d829918a20124375802f0d3e0bac4c240ad859a042204fc0550e69023e121852d00aa0b7c134408d990634b436b405780aa1822024c057017626bc024800d11d226a202bc9af0052012674580f7114a01242b0800900ad020e03981870562184c13f8d8d067a053c192883e80af0ac44d781890dd22f9c37586d1009235144d589a9009226bc0c486eb0da21b1400180bb017e00b44c7876113010126041812b0176020c4d788e9114a02944d4403d80e60124197803d03ca00040c087bf067a157c02b85a901c5020e04189af196626b44cd89a71c1a0c6446c852d1b59020e04189af0006062405d808d135226b44a381cf134e01343678102811b0c3446c408381ee00d66ab8008803313d400c8249056e00d41fc8a7880ff0b0c18d400f801e000203ac48d046101a605a81c480cb036403e40618da600e621e86c6800325ec01c81890dd22f9c37586c50d462074000897b1bda090c6ab8975007214b402a83190c1216d40f5800309f900e600086a31bda355c01c897a80ab01b429682b10062014e683841502a6152a000c81d12f6014c00681890dd61b44362800112f2136c6bc81eb1bda07f402a897b1bda014c00681890dd22f9c37586d112f20ac46a288eb0d8a00046cf80bf01b90156029897b12f2136c2e68c6710a1014e6f68053001225d2029c2d70d050136121812e80930a7c11e403d81d6066200bc0071972005a01cc02912e900d615b83748057000c328402780b6000c6ff86cf0249008e0398048802f00241a1400b8012001c03a8035002e022c0d8800b004600344a882ef04262c445af802709ca05ba013c0a1137e14445b04023846e01ac2728214804300245404017801600d4003801709ca062c0b284ca802f001c2858007001200d403a80210996037c01180171bd2009c0354021811e0a1420b83b700d60082011c035000e01d400b8023042a041414780810b66065c69d843102d9008e00b85e5006a0024003806b050a3b7c64983531b6a34ec2d9824d0dca10c466480bc802f0024015400b898e002406f8a808013001c25e802304b2005c005800700ea05dc0378009081a045426588f30082113c12784b102be0bdc4f280ed00ae1e3409387b08013001c03a8023002e05dc0378259001609b420b841b05ee00e40278005137e002400640398046106c20b800700ea005c0bb806f001612d417b804f137e000465980da802f002c0038023002e00f402980350556106c17b804f018a26fa00bc04d0045002e011800b002e00e4026c04d006b171401a404d800e01d412c82ab0d26105c20d890300dd00e6003807500721714272806e807301d4283817718de08546278dc88017002c5fe80df0c5d002e0038039034a013460984cb038a105c002800b0751013601c81a5000e130c06f88f3038a16cc0bb8eb48073069406484c701be071200bc0230072131c02689e50572115c0af8259002d01360038023007200f402680538c9a14dc20d82aa809b008c01c84c70082032476a80071a1a00f402681a9083616cc2588bff02be014c2e285bd049a041c4df825d071221fc107821e80a7057c00385070dca0b02026cd0d0df22a9201ec007082e12f415540398046001c01c800b0cea2ffc026803d04ce0bbc20b848502ee189406685b2807b001c0aa80230016013400682ef00aa26fc75a804e807300e4003802300ea0134177878d02860a7c372803c809b001c03a804c8073001c011807500720bbc026c2b10bca056450d823702ee0d4c191810f0b86001c0b487570a1602ac03285b2807322ac00688628047001c03a802300720ac411b85c309d2013416081111b390136003850a8073008c0038075007205dc10b403d961200f201cc007004605dc0ae4023800e008c2824035800e1412011c5bd09d2008c01a84e50b861714182823b108e38fc006877701a100d62e28023013e0c1a011c0350392023404185c3102612ac011840f007200140e28e3f0006001c5e682af1c1601a40a44039800e035a011c5c3102612ac01a81c9011a17142728007007209bc20583e913ca16cc02682c902a638fc0118188809b139408389bf08120ad201cc5c30956020c20e842f085a001c02a804c806b171427285bd0b86204c00380750cb639a4255803911e616cc01a83230062088405580b3009b0a4c0304035801a00d201cc65b00fe0c9406980358436039a015cdc905de003458889bf03de07c416c40078576080c029850303ee15742ab800700560ac411b8967015a00d416a8777050206da01ac0530406001c01582b10a0607dc11b80ad0aae157434b803512ce0d1c0268039015e3494155840d001e25aa057c05303ee1a5c101804d0aba155c50884b31a22057c54182c10a7209c40db40398b5600e2056c1a90556204a01cc03900ee0f6201cc0c9095500d602a80c9102612aa015c0530406155c02681f7068e0844006855703c1001e2ab804d00a607dc1a38211040605740b1808300fe02041a3804d00a6) (ReplayFast.packedGroup 6 0x62427685e30b9210e400e8003005a00a42548d0700b500a63748be7005100b63748be70dd61abc001804900be12741d6802999ae15fc6df402780be127200ec00d003a13b40138241046d009e2d0800c803b00342768e790c16178c2e48439003a000c746401d801a13b402482a303110036006801d02fe00240dc81251d8a027419a8dff123a037c024401d801a00840bf400d801a005200cc00311510036006802700320074014818905621ba45f3802d0092145c0ab83191a120bca016c6ed000612e40a5891b07c600b465989db075e2812016c9f3075e2752014c00d05620312013c003006d007600189b0802b000c00a40198006016a009c0131bee006400e80ad0011007600980191bee216c004804909720a5c5064019802637dc08b88e90185004e42e8003805a07ac01380a5003a004c2df80190892171c05c82290052000c2238265005a22140f485ad0b4e131c01788e11c16024a017c029004e000c21c81f3057a217c39b8860802708d401680130052062400e802708920124052801901721bac36886e9088e10e401784db019d00be37a88e1057a02242e885ba805b009c00e80a5003202e401481890dd61b1400182530be60364237402788ce0072011caa10b91004e00e8019014a008c013801304ea000c0c48cb303d61bac3628d7912fe26244c18a630a59009e00e8cb30046006405f802913060224013898705623b5c015858113061d8c02480fd00b900ae224868c804f000c014401d803a00a2011c0190249007600181890dd61b1400e81eb0032073c139800303121bac3628d790dd22f9c05284f7004e202c0478988803b029400c827503121bb400184f7004e0be41588057003a236c47088d30d9e008c724804880470ac40c486eb0da2145c12883191c1a23e200ec5cd0312000c27b81cf0446007463384db014a076c4c189890206250200ec0030d9d006600e8059003200040c486eb0006365c0e7401d814a00740118059005618a4039802c80570074015805903121bac00180a5005e101c6c681eb047601942f9402f803a016401581890dd6000c01781eb0be603643448d1d08da11340ec402f814a051400e402d856218a4038825f06161e54016819b07d211b403c8204805b0ac4627879502cd00760118019000200ac02c81890dd6000c00e802d061a256c659803d12aa0d34198402d80560c5402c81890dd61b4426d80a500061b146bc81eb018e00640008b31003a00b44008cb3100500b6186802a803b01640c486eb0d3e00640008807003a008c01586c5000600b406c817d061a34744aa402d805e01640c486eb004600ac36886c5000602942f9830d007a00b4509402f862a00aa00ec02b061a00ac02c81890dd6000c00e80d90be607cc0178cb31092025c00e80d900b200ac00181890dd6136c2f980490dd2174421f807c812f00ac02c81890dd6000c00e80d90be607cc011884e803b00ac00e81f3005e008c236884f09b600ac0f98cb3109210e4015805903121ba42e8807d857a16ea00ec0a500b2000c0c486eb0056008c017801d0d8a034a00ec073003a1a24710401d80e603642f981eb0f9e0074710402f80b20624375869f003200040248e83004600ac36886c5000602944aa802d150d008e015805903121bac00180a509ee025c0f585f301b230640178023014a0ac41218c4f0f2a01f4174402389ee0294015809700b2000c0c486eb03d600bc60c85f301b2008c540402f805e07ea04bc01900b2029406682a1012e2a042c98243034202f40c88239077a1644216841c819b02942038ae71501006606880a503ca033402c84f701ae2a0412180191ce5035e038825f150206841de8cba81a30344066805903121bac36280031af22062069cd790ff1034606681130055033644580a480f33bcc3bb83bb01a500f60f9884e8057016401580a5019a236c03c83190a5a2a02017c2410c5500ae05280cd00e601640c486eb11b601e418c832f0a5a00f46ff802b005e10e402481ab045900f605284f7017e00f2066c05903121bac362825303d61b4447080a509b6031c06680411501033646d818900922a041588573097229ec6e7817480f306243748be700060acc62a8e170afe01e2052c0cd0fce1ccc1738029014a1adc0bf800303120ac4367857300920bc444f40cd9a4e01243f382e700521adc061800303120ac470b84b902960c640ba81bb060e10e42f2819c80f301e402440c58246020a05dcb6b16ca126455e40b5858a0e8c000408991ae069c46b80b50112267c0dc80f08113269405a80c50dd61b4436280890002235c2a6831311460c340168945009a268a05ac97f134a02ec05a8d7b0f8102ee044800111ae26940e7871f062602ec4cf40c598a22692044c9a5016a1f040d68d7b035a2694062899f01a2235c0e783131912228c37586e90d8a1b440448be712fe016401680d7134503160e580bb9146235c1868035128902d605a80c5133d02d605a88d7061a251473c89a111ae06243748be70dd61b4418988a31aae04fc4d140b5818a267c05a800d0c3e215c08f82f51256361405d89a0818b235c4d281ad023e029401488a30312000c37580cd134603142f9830d01b225141218055030a099a066c9a50052062437586c5000603346bc40d7811e1cc2068c00301d1033646b80c583e6))) (q (q (ReplayFast.packedGroup 6 0x90c17e823f06020a2406a810d00da0bcc1658967036202442098417036d002e0c1802e800f292c0174005805e001412180150012000c11f8301051208d418c81fb04d601b40038325006202ac2d9857f11ca16542b58a6900ce1b3401480490e0a27da003c0e505de087400840058486002411f81fb005e156c637806704860024001823f06020a24002832501420bbc5888071002207cc51c839d0805001629f80090006005405580e10b3e017c25a8a69102610741b580588003068c0028d550032068c002829f054201940488b19052a0c6403480350006002c00a800d000e013c29f8083005200440e78025011a15442a280890002026c033400b8562014a003c03500060054006804f010600a400881cf004a02340f980750112021c100812100ce00f42ca8bea800b019400782f7001e001413383011aa600ba002c0070646003c16982d5005e001400181a300da192402a8179038e00540068cb7027608fc005801b01960eac29f859f00be12d453480588037000c00080e3016a14fc20b8a69039e0ce4024400b8156102c1418000800f0bbc0074005806a001c00781a3003e02dc0e381c5026e04c40dc88fb000a0cac1938285055227941468d9505aa05e400d810d01fe0cb4005853506fe016458e8066801f003c032401f8dce16ca007c02f0076008c0d1800f038e02a439a826705fa230401f8025003e304c06480d50c15007e40983d8801f288c0e4809f0046068c0e0803514460724158803f00660c6400a800d009e003c6f0804900d601bc02c8b7b075e012c01380f5003d01be1b58e3a80d7000c000805d16ce2d9451f8b6b072a125c1d786a5004d003e00184b511ca105c2d9853f001e017e0bd81f500cd013e17d83e68067008c0d185e7144607241588033007f01340918e948067068c2f38a23006a04d40118033007e013c02f855b00ce167c3258179196e31bc04a405f8742013e1ce8098807f01745b44033815e0032011c1a3016e07140118033007e00ec0558167066628dc37d8de10916017a01dc035007500ce0d180b7038a008c01a803300770a240c3826502f23312019c1a30156059c05b86fb00660002011c02303460cac14685ab00571e340084023834602dc0e288fb065633ec142828d1b1a099436d8c0301460e6c0278066804300bc006ccb3001a019402084c710260f12006c0651966003430a80150042000c26d80250032004c04482a7004600ac024803b065100ae659810d02ae375c3a880fb02c232f403782f5061203e413089648047022401484bb09b614fc2d681f500ce156c00086350d821e72006ccb3002a008c03282b10b5600ac0248bb900b2131c012802900d623b400680668047019401080150006136c03c8cb3056200ac0248059004a01ac16780670afe178c08e8885004501e6659808880430cd40104003800626f2038c00303dd01be00187ca80d7000c15a4067800626fa032c0031cbd017e001818c8077000c01d405d800606ba02dc0030201016600184088097000c02540458006079a021c0031d4500f600187dc806f000c350402f800638fa016c003140500a600189b6804f000c4eb40258006262a00fc00313c1006600188e2802b000c4e04013800624da008c00310c500362ad80008007003400184e711ce0052001c00300b6005400688e90032004c0088015001a090c00f829f03aa0a6402685c50c8233ac24885a30b520e8200fc2431b1a2b9c14c83548027003400a80190562090c02a8d0718721cd40a988f30b2221a2008c01502d600440068013000600042a980250abe02cc0c482b10de2196400f82550532090c02b80550a5a07ac608873504720a541188233008a010c0978341004e0ab42e18d92804f15841a0805f167e197c53a401f804a02cc158800d0022157c00980010aa607fc00f85bd09ea01bc013807b00d60bb453281330fa1009e01280b300220054006801f09ea170c2af80130002154c0138c310a96077414d4027804e003400f84f30b86005401280b303121bac35782b10022000c2bd823906160eb40a381571652364c024805f0941009e00f85bd0b86009405982b10afe15c418c82b2803f005400680250166062437586af056200442af80130002154c00180290aee15e41d68249046e00b4618802f04f6007c14d8027010900be01280b3056200442af80130002154c00a800d000607341e387ab1b6a017c16a8b86805b190c183804900be39c2014c015001a009405982b1002600042a980030afe0acc18c864303c620cc02f8790804b001400ac015001a1f9c00ec2031971004673c8003002201fc00681f9003a39e40ff8e7900060074012801100fe003413a85a10b1e095c2ad81df032627f42df868d0365009e1d683c30092017c1034025800639e4012801d03650096006802500ce007473c8003002201fc00981ff05de16842c7855b0862077c2d980b10f2d009627680810116091c085401d801a164c017401180220ac401740118052007473c800d0bc613b42e486ef075a10e40c486eb0d5e000c0088025004d00462f184ed0b9210e40c4802d0022156c0da8138802300441224027804e0122017c0031cf2016a014c00d003a13b42f185c90872062473c802d005200dc0178ec4806f19041218708805f007473c800309762422014c00d1cf2) (ReplayFast.packedGroup 4 0x14003800900aa1d9c6ab8323064a31e2004c001000e07244608161001201dc14c8051067e0f32004c0010392001400381870c1207542e282ff0afa30bc00b8320800f01340174001801200bc14c800500121684033800b0c3e000c26c8265053e000418c800f00ae1e2c0ea8d55092206540034009800a002c132826900c60a7c1508001002a00240018011003601245dc801d064a32dc0a381cf004a0ebc0a6401d809207540e482ef0b8a067c6da89cf06ce017405d401b803607546aa82ff036209e2008c0050016099414f82a10022006c0ea81610b8e0bfc40984b2803700c401781a902810046017805b0092016400283190012000400a800309b6001c1858147093e1ad4383800b04ca0a7c0ea84c71772003c2d385ad143e0b4416a80ef0259001e15282b1000d002e00080050632002c00e85a100ce000c26c81eb0baa00940e7835109fe00bc361829917ce010c2fb400b801200bc00581571989002e00081eb002a002400180490016051c0e78025087a0832005c00500160c2a007c2b9061d002e00482b703f5001e0248059008a18540e9400180820014000802f149636340cf85b1007d0016002825f060200040054005805e00140248007060200040078182800b090c0038005092a00bc006803c800f0c040008006801f)) (q (ReplayFast.packedGroup 3 0x33740098061039d003e0a3800b004a000401a80030052004400a84db001e1ac435986cd0dea08d41828019001a0ac40e780390025004625c80010b2618e422f8067075a15fc2ea8e4d19f9003e1d78cfd1ae6392c023802c801700041888073030e0f144098b291482180c5254009895a0122003c4b1009100160ab8048800300040108001196600142d0806700120c94158830b1aae051c00184d9000e1cd430482a111e635d40f580bd04161484279857b044e0eb41e4804900b2128458e86b10a7e3742003c0050002001c00482b106160c8c19280550ece029c131800b02be05440f6811b03ae18642cf802a8017) (ReplayFast.packedGroup 2 0x2f00ca00dc00580350006003c00a800d000a000406083091a560c1c11a823b0b8e17042e2800700120eb461e84b50d96337403386cd0026208438285d91a2d003e006800500210036007800d0023090c0008308801b002c007803500060054000800d00220ebc012401180320c2411a8d2b09b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24304 : (runProg 6 (evenMask 217) (s24304,get4 s24304 0) p24304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h63 h64 h66 h69 h84 h90 h96 h98 h108 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have good : Claims4 f s24304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4969,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5797 u112 112),Z917,Z917⟩,(R u7 Z1993 7),Z3326⟩,⟨⟨(R u71 Z321 71),(R Z5178 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z7132 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2228,Z3649⟩,⟨⟨Z515,(R Z5378 u90 90),Z515,Z515⟩,⟨Z1487,(R (R Z7562 u44 44) u108 108),Z1487,Z1487⟩,(R (R Z2586 u54 54) u58 58),Z3882⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5600 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1818,(R (R (R Z7763 u28 28) u44 44) u108 108),Z1818,Z1818⟩,(R u63 Z2836 63),(R (R (R Z4463 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5015,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,(R Z6783 u28 28),Z974,Z974⟩,Z2035,Z3384⟩,⟨⟨(R u7 Z342 7),(R (R Z5237 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z7248 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2319 u46 46) u61 61),Z3710⟩,⟨⟨Z547,(R (R Z5418 u32 32) u96 96),Z547,Z547⟩,⟨(R Z1574 u32 32),(R (R Z7627 u44 44) u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2647,(R (R Z4069 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R (R Z5620 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R (R Z7808 u44 44) u98 98) u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u120 Z2910 120),(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5084 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z6841 u28 28),Z1056,Z1056⟩,(R u57 Z2097 57),Z3446⟩,⟨⟨(R u1 Z398 1),(R Z5318 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7359 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u63 Z2413 63),Z3763⟩,⟨⟨(R Z595 u108 108),(R (R Z5510 u32 32) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1704 65),(R Z7688 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2668,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z795,(R (R (R Z5648 u32 32) u96 96) u124 124),Z795,Z795⟩,⟨Z1903,(R (R Z7839 u44 44) u108 108),Z1903,Z1903⟩,(R u121 Z2957 121),(R (R Z4829 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z6993 u28 28) u98 98),Z1108,Z1108⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3525⟩,⟨⟨Z459,(R (R (R Z5348 u32 32) u90 90) u96 96),Z459,Z459⟩,⟨Z1386,(R (R Z7485 u44 44) u108 108),Z1386,Z1386⟩,(R u57 Z2518 57),Z3833⟩,⟨⟨(R Z646 u69 69),(R Z5566 u112 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1788,(R Z7740 u28 28),Z1788,Z1788⟩,Z2719,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5736 u112 112) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z3058 121),(R (R Z4905 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4979 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R Z5812 u124 124),Z940,Z940⟩,(R u71 Z2007 71),Z3341⟩,⟨⟨(R u71 Z329 71),(R Z5198 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z7167 u44 44) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2236 u108 108),Z3665⟩,⟨⟨Z523,(R Z5384 u90 90),Z523,Z523⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7584 u44 44) u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z3923 u32 32) u96 96)⟩,⟨⟨Z705,(R (R Z5604 u32 32) u96 96),Z705,Z705⟩,⟨Z1824,(R Z7767 u28 28),Z1824,Z1824⟩,(R u63 Z2842 63),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5021,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R (R Z6802 u44 44) u108 108),Z982,Z982⟩,(R Z2053 u56 56),Z3390⟩,⟨⟨(R u71 Z362 71),(R (R Z5241 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z7254 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2339,Z3719⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5433 u32 32) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7631,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2655,Z4086⟩,⟨⟨(R u71 Z745 71),(R (R Z5626 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1869 u108 108),(R (R (R Z7814 u44 44) u98 98) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 Z2914 120),Z4743⟩⟩,⟨⟨⟨Z162,(R Z5106 u84 84),Z162,Z162⟩,⟨Z1067,(R Z6846 u28 28),Z1067,Z1067⟩,(R u121 Z2115 121),Z3470⟩,⟨⟨(R u65 Z421 65),(R (R Z5333 u90 90) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z7434 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2450 u112 112) u127 127),Z3780⟩,⟨⟨Z620,(R (R (R Z5514 u32 32) u96 96) u112 112),Z620,Z620⟩,⟨Z1723,(R (R (R Z7708 u44 44) u98 98) u108 108),Z1723,Z1723⟩,Z2675,(R Z4274 u90 90)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5673 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1911,(R (R Z7844 u44 44) u108 108),Z1911,Z1911⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R Z5133 u84 84),Z270,Z270⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6998 u28 28),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3560⟩,⟨⟨Z473,(R Z5354 u90 90),Z473,Z473⟩,⟨Z1391,Z7499,Z1391,Z1391⟩,(R u121 Z2541 121),Z3858⟩,⟨⟨(R Z651 u69 69),(R Z5582 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1794,(R (R (R (R Z7744 u28 28) u44 44) u98 98) u108 108),Z1794,Z1794⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z859,Z5755,Z859,Z859⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z3092 u44 44) u58 58) u64 64),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4983 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5821 u112 112) u124 124),Z961,Z961⟩,(R u71 Z2016 71),Z3357⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5209 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1175 71),Z7193,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2240 u108 108),Z3675⟩,⟨⟨Z535,(R Z5393 u90 90),Z535,Z535⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2620,Z3994⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R (R Z7778 u44 44) u108 108),Z1831,Z1831⟩,(R u120 Z2854 120),(R Z4562 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5065 u84 84),Z88,Z88⟩,⟨(R Z992 u28 28),(R Z6808 u28 28),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u120 Z2068 120),Z3424⟩,⟨⟨(R u71 Z366 71),Z5250,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R Z7269 u98 98),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2346 u110 110) u125 125),Z3737⟩,⟨⟨Z578,(R (R Z5437 u32 32) u96 96),Z578,Z578⟩,⟨Z1659,(R Z7649 u28 28),Z1659,Z1659⟩,Z2659,(R Z4142 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,(R (R Z7827 u44 44) u108 108),Z1885,Z1885⟩,(R u128 (R u120 Z2924 120) 128),(R (R (R Z4755 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R (R Z5115 u32 32) u84 84) u96 96),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1074 u69 69),Z6867,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 Z2123 121),Z3503⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1372,Z1372⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3803⟩,⟨⟨Z629,(R (R (R Z5519 u32 32) u96 96) u124 124),Z629,Z629⟩,⟨Z1729,(R (R Z7729 u44 44) u108 108),Z1729,Z1729⟩,Z2682,(R Z4294 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5700 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u69 69),(R (R Z7851 u44 44) u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z3021 57),Z4841⟩⟩,⟨⟨⟨Z289,(R (R Z5146 u84 84) u124 124),Z289,Z289⟩,⟨(R u7 Z1135 7),(R (R Z7032 u44 44) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2189,Z3591⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z5364 u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z7520,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,(R u121 Z2548 121),Z3862⟩,⟨⟨Z663,(R (R Z5590 u32 32) u96 96),Z663,Z663⟩,⟨Z1802,(R Z7751 u28 28),Z1802,Z1802⟩,Z2758,(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨Z877,(R Z5768 u112 112),Z877,Z877⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),(R u63 Z3231 63),(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4987 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5855 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u71 Z2022 71),Z3376⟩,⟨⟨(R u7 Z338 7),Z5229,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z7217 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2310,Z3691⟩,⟨⟨Z543,(R (R (R Z5401 u90 90) u112 112) u124 124),Z543,Z543⟩,⟨Z1553,(R (R (R Z7608 u44 44) u98 98) u108 108),Z1553,Z1553⟩,Z2634,Z4018⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1850,(R (R Z7792 u44 44) u108 108),Z1850,Z1850⟩,Z2863,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5078 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z6829 u28 28),Z1046,Z1046⟩,Z2083,Z3430⟩,⟨⟨Z386,Z5288,Z386,Z386⟩,⟨(R u121 Z1280 121),(R (R Z7289 u44 44) u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u63 Z2404 63),Z3758⟩,⟨⟨Z586,(R Z5462 u124 124),Z586,Z586⟩,⟨(R u65 Z1698 65),(R (R Z7682 u44 44) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2663,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z771,(R (R Z5638 u32 32) u96 96),Z771,Z771⟩,⟨Z1898,Z7831,Z1898,Z1898⟩,(R u57 Z2946 57),(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5119 u32 32) u84 84) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1079,(R (R Z6880 u44 44) u108 108),Z1079,Z1079⟩,Z2131,Z3512⟩,⟨⟨Z440,(R (R (R Z5344 u32 32) u90 90) u96 96),Z440,Z440⟩,⟨Z1378,(R (R (R Z7464 u44 44) u98 98) u108 108),Z1378,Z1378⟩,(R u57 Z2509 57),Z3823⟩,⟨⟨Z637,Z5553,Z637,Z637⟩,⟨Z1765,(R Z7736 u28 28),Z1765,Z1765⟩,Z2695,(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5718 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1925,(R u63 (R u57 Z3031 57) 63),Z4868⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5158 u84 84) u112 112),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1146 7),(R Z7072 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2212 u44 44),Z3642⟩,⟨⟨Z503,(R Z5373 u90 90),Z503,Z503⟩,⟨Z1447,(R Z7529 u28 28),Z1447,Z1447⟩,Z2576,Z3868⟩,⟨⟨Z680,(R (R Z5594 u32 32) u96 96),Z680,Z680⟩,⟨Z1814,(R (R (R Z7755 u28 28) u44 44) u108 108),Z1814,Z1814⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z5790,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,(R u7 Z1986 7),Z3318,(R Z4948 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4970,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R (R Z5800 u112 112) u124 124),Z926,Z926⟩,(R u7 Z1995 7),Z3328⟩,⟨⟨(R u71 Z322 71),(R (R Z5181 u84 84) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2232,Z3651⟩,⟨⟨Z518,(R (R Z5380 u90 90) u124 124),Z518,Z518⟩,⟨Z1490,(R (R Z7563 u44 44) u108 108),Z1490,Z1490⟩,Z2590,Z3883⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1819,(R (R (R Z7764 u28 28) u44 44) u108 108),Z1819,Z1819⟩,Z2837,Z4470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,Z6793,Z976,Z976⟩,Z2041,Z3385⟩,⟨⟨(R u7 Z343 7),(R (R Z5238 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z7249 u28 28) u98 98),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R Z2320 u46 46) u61 61),Z3712⟩,⟨⟨Z548,(R Z5429 u124 124),Z548,Z548⟩,⟨Z1590,(R (R Z7628 u44 44) u108 108),Z1590,Z1590⟩,Z2649,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z5621 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z7811 u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u120 Z2911 120),(R Z4702 u124 124)⟩⟩,⟨⟨⟨Z157,(R (R (R Z5086 u84 84) u90 90) u124 124),Z157,Z157⟩,⟨Z1058,(R Z6843 u28 28),Z1058,Z1058⟩,(R u57 Z2099 57),Z3447⟩,⟨⟨(R u1 Z404 1),(R Z5321 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1341,(R (R Z7392 u44 44) u108 108),Z1341,Z1341⟩,Z2438,Z3775⟩,⟨⟨(R Z597 u108 108),(R (R Z5511 u32 32) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1706 u98 98),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2669,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z5653,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1905,Z7840,Z1905,Z1905⟩,(R u121 Z2961 121),(R (R Z4830 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z247,Z247⟩,⟨Z1114,(R Z6995 u28 28),Z1114,Z1114⟩,(R (R Z2161 u46 46) u58 58),Z3545⟩,⟨⟨Z461,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u124 124),Z461,Z461⟩,⟨Z1388,Z7490,Z1388,Z1388⟩,(R u57 Z2524 57),Z3835⟩,⟨⟨(R Z647 u69 69),(R Z5567 u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1790,(R (R Z7741 u28 28) u98 98),Z1790,Z1790⟩,Z2731,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5741 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z3059 121),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4980 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5817 u112 112),Z943,Z943⟩,(R u71 Z2010 71),Z3351⟩,⟨⟨(R u71 Z330 71),(R (R Z5201 u90 90) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z7168 u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2237 u108 108),Z3668⟩,⟨⟨Z525,(R (R Z5388 u90 90) u124 124),Z525,Z525⟩,⟨(R (R Z1498 u94 94) u125 125),Z7586,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z3967 u124 124)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z7768 u28 28),Z1825,Z1825⟩,(R u63 Z2843 63),Z4494⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5022 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,Z6804,Z983,Z983⟩,(R Z2055 u56 56),Z3412⟩,⟨⟨(R u71 Z363 71),(R (R Z5242 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z7255 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2342 u110 110) u125 125),Z3722⟩,⟨⟨Z573,(R (R Z5434 u32 32) u96 96),Z573,Z573⟩,⟨(R (R Z1603 u96 96) u127 127),Z7632,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2656,(R Z4114 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5627 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z7815 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u128 (R u120 Z2921 120) 128),Z4745⟩⟩,⟨⟨⟨Z163,(R (R Z5108 u84 84) u112 112),Z163,Z163⟩,⟨(R Z1070 u69 69),(R (R Z6852 u44 44) u108 108),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2117 121),Z3471⟩,⟨⟨(R u65 Z422 65),(R Z5334 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z7444 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2451 u112 112) u127 127),Z3782⟩,⟨⟨Z621,(R (R Z5515 u32 32) u96 96),Z621,Z621⟩,⟨Z1724,(R (R Z7714 u44 44) u108 108),Z1724,Z1724⟩,Z2676,(R Z4278 u90 90)⟩,⟨⟨Z811,(R Z5685 u124 124),Z811,Z811⟩,⟨Z1914,(R (R Z7845 u44 44) u108 108),Z1914,Z1914⟩,Z3018,(R (R (R Z4836 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z271,(R (R Z5136 u84 84) u124 124),Z271,Z271⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z7005 u44 44) u108 108),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3564⟩,⟨⟨Z479,(R Z5358 u90 90),Z479,Z479⟩,⟨Z1392,Z7500,Z1392,Z1392⟩,(R u121 Z2542 121),Z3859⟩,⟨⟨Z652,(R (R Z5587 u32 32) u96 96),Z652,Z652⟩,⟨Z1796,(R (R Z7745 u28 28) u98 98),Z1796,Z1796⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z864,(R Z5759 u124 124),Z864,Z864⟩,(R (R Z1973 u98 98) u118 118),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5830 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2018 71),Z3372⟩,⟨⟨(R u7 Z335 7),(R Z5215 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z7199,Z1177,Z1177⟩,Z2241,Z3677⟩,⟨⟨Z538,(R (R Z5395 u90 90) u124 124),Z538,Z538⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7595 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2623,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u7 Z716 7),(R (R Z5611 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R (R Z7783 u44 44) u108 108),Z1834,Z1834⟩,(R u120 Z2855 120),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5066 u84 84) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z6814 u44 44) u108 108),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u120 Z2072 120),Z3425⟩,⟨⟨(R u71 Z367 71),Z5277,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R (R Z7274 u44 44) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2347 u125 125),Z3738⟩,⟨⟨Z580,(R (R Z5438 u32 32) u96 96),Z580,Z580⟩,⟨(R u1 Z1663 1),(R (R Z7656 u44 44) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2660,(R Z4154 u84 84)⟩,⟨⟨Z754,(R (R (R Z5633 u32 32) u96 96) u112 112),Z754,Z754⟩,⟨Z1893,(R (R Z7828 u44 44) u108 108),Z1893,Z1893⟩,(R u120 (R Z2927 u118 118) 120),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R (R Z5116 u32 32) u84 84) u96 96),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1075 u69 69),(R (R Z6874 u44 44) u108 108),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u121 Z2125 121),Z3505⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z7450 u28 28),Z1373,Z1373⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3805⟩,⟨⟨Z631,(R Z5535 u112 112),Z631,Z631⟩,⟨Z1731,(R (R Z7733 u28 28) u98 98),Z1731,Z1731⟩,Z2686,(R Z4298 u90 90)⟩,⟨⟨(R u1 Z825 1),(R Z5703 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u69 69),Z7852,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z3022 57),(R Z4842 u112 112)⟩⟩,⟨⟨⟨Z293,(R Z5149 u84 84),Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R Z7033 u44 44) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2204,Z3610⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z5365 u90 90),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z7522 u28 28),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R u121 Z2550 121),Z3863⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1805,(R Z7752 u28 28),Z1805,Z1805⟩,Z2761,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨Z879,Z5775,Z879,Z879⟩,Z1977,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4945 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z6738 u28 28),Z969,Z969⟩,(R u71 Z2023 71),Z3378⟩,⟨⟨(R u7 Z339 7),Z5230,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z7229,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2313,Z3696⟩,⟨⟨Z544,(R (R Z5406 u90 90) u124 124),Z544,Z544⟩,⟨(R u63 Z1566 63),(R (R Z7614 u44 44) u108 108),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2635,(R Z4042 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5617 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,(R (R Z7793 u44 44) u108 108),Z1851,Z1851⟩,Z2864,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5080 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z6837,Z1051,Z1051⟩,(R u57 Z2086 57),Z3437⟩,⟨⟨Z387,(R Z5292 u112 112),Z387,Z387⟩,⟨(R Z1282 u90 90),Z7290,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u63 Z2407 63),Z3759⟩,⟨⟨Z589,(R Z5479 u124 124),Z589,Z589⟩,⟨(R u65 Z1700 65),(R (R Z7683 u44 44) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2664,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z776,(R (R Z5639 u32 32) u96 96),Z776,Z776⟩,⟨Z1899,Z7832,Z1899,Z1899⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z6883,Z1088,Z1088⟩,Z2136,Z3517⟩,⟨⟨Z452,(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),Z452,Z452⟩,⟨Z1379,(R (R Z7470 u44 44) u108 108),Z1379,Z1379⟩,(R u57 Z2512 57),Z3824⟩,⟨⟨Z638,Z5555,Z638,Z638⟩,⟨Z1767,(R (R (R Z7737 u28 28) u44 44) u108 108),Z1767,Z1767⟩,(R u120 Z2698 120),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),Z5719,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1928,(R u57 Z3032 57),(R Z4869 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5165 u84 84) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z7078 u44 44) u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2213 u44 44),Z3644⟩,⟨⟨Z509,(R (R Z5375 u90 90) u112 112),Z509,Z509⟩,⟨(R Z1473 u61 61),(R Z7530 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R Z2581 u54 54) u58 58),Z3875⟩,⟨⟨Z683,(R (R (R Z5596 u32 32) u96 96) u124 124),Z683,Z683⟩,⟨Z1815,(R Z7756 u28 28),Z1815,Z1815⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5791,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,(R u7 Z1987 7),Z3319,(R (R Z4953 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4972 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5803,Z935,Z935⟩,(R u7 Z1996 7),Z3337⟩,⟨⟨(R u71 Z327 71),(R (R Z5185 u84 84) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z7134 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2233,Z3656⟩,⟨⟨Z520,(R Z5382 u90 90),Z520,Z520⟩,⟨(R (R Z1495 u94 94) u125 125),Z7566,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3884⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5602 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1821,(R (R (R Z7765 u28 28) u44 44) u108 108),Z1821,Z1821⟩,Z2838,Z4478⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5017,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,Z6795,Z977,Z977⟩,Z2045,Z3386⟩,⟨⟨(R u7 Z344 7),(R (R Z5239 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z7250 u28 28),Z1235,Z1235⟩,Z2334,Z3713⟩,⟨⟨Z551,(R (R Z5431 u32 32) u96 96),Z551,Z551⟩,⟨Z1591,(R (R Z7629 u44 44) u108 108),Z1591,Z1591⟩,Z2651,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1867 u98 98),(R (R (R Z7812 u44 44) u98 98) u108 108),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u128 (R u120 Z2912 120) 128),(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5089 u32 32) u84 84) u96 96),Z160,Z160⟩,⟨Z1060,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1060,Z1060⟩,(R u57 Z2102 57),Z3449⟩,⟨⟨(R u65 Z415 65),(R (R Z5325 u90 90) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R (R Z7394 u44 44) u108 108),Z1353,Z1353⟩,Z2440,Z3776⟩,⟨⟨(R Z598 u108 108),(R (R Z5512 u32 32) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1715,(R Z7695 u28 28),Z1715,Z1715⟩,Z2670,(R Z4266 u90 90)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5661 u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1908,Z7841,Z1908,Z1908⟩,(R u121 Z2962 121),(R (R (R Z4831 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z268,(R (R Z5131 u84 84) u112 112),Z268,Z268⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6996 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3547⟩,⟨⟨Z467,(R Z5352 u90 90),Z467,Z467⟩,⟨Z1389,(R Z7491 u28 28),Z1389,Z1389⟩,(R u121 Z2535 121),Z3837⟩,⟨⟨(R Z649 u69 69),(R Z5568 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1791,(R (R Z7742 u28 28) u98 98),Z1791,Z1791⟩,Z2732,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),Z5753,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1950 u46 46) u54 54),(R u121 Z3060 121),(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4981 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R Z5818 u112 112),Z956,Z956⟩,(R u71 Z2012 71),Z3352⟩,⟨⟨(R u71 Z331 71),(R Z5202 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z7169 u44 44) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2238 u108 108),Z3670⟩,⟨⟨Z526,(R (R Z5390 u90 90) u112 112),Z526,Z526⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7588 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2613,Z3974⟩,⟨⟨(R u7 Z710 7),(R (R Z5608 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,(R Z7770 u98 98),Z1828,Z1828⟩,(R Z2848 u56 56),Z4498⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5029 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z6805,Z986,Z986⟩,(R u120 Z2059 120),Z3415⟩,⟨⟨(R u71 Z364 71),(R (R Z5243 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1251 57),(R (R Z7261 u44 44) u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2344 u110 110) u125 125),Z3733⟩,⟨⟨Z575,(R (R Z5435 u32 32) u96 96),Z575,Z575⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7643 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2657,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z748 71),(R (R Z5628 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z7821,Z1871,Z1871⟩,(R u128 (R u120 Z2922 120) 128),Z4746⟩⟩,⟨⟨⟨Z164,(R Z5110 u84 84),Z164,Z164⟩,⟨(R Z1072 u69 69),(R (R (R Z6859 u44 44) u98 98) u108 108),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u121 Z2119 121),Z3498⟩,⟨⟨(R u65 Z424 65),(R Z5335 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R Z7445 u28 28) u98 98),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2452 u112 112) u127 127),Z3789⟩,⟨⟨Z626,(R (R Z5516 u32 32) u96 96),Z626,Z626⟩,⟨Z1726,(R (R Z7727 u44 44) u108 108),Z1726,Z1726⟩,Z2680,(R Z4282 u90 90)⟩,⟨⟨(R u1 Z814 1),Z5693,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),(R (R Z7849 u44 44) u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u63 (R u57 Z3019 57) 63),Z4838⟩⟩,⟨⟨⟨Z287,(R Z5138 u84 84),Z287,Z287⟩,⟨Z1129,(R (R (R Z7012 u44 44) u98 98) u108 108),Z1129,Z1129⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3572⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z5361 u90 90) u124 124),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1393,(R Z7512 u28 28),Z1393,Z1393⟩,(R u121 Z2544 121),Z3860⟩,⟨⟨Z654,(R (R Z5588 u32 32) u96 96),Z654,Z654⟩,⟨Z1797,(R Z7749 u28 28),Z1797,Z1797⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z873,(R Z5761 u112 112),Z873,Z873⟩,(R (R Z1974 u110 110) u118 118),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4985 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z5841 u112 112) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u71 Z2019 71),Z3373⟩,⟨⟨(R u7 Z336 7),(R (R Z5222 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z7201,Z1182,Z1182⟩,Z2295,Z3689⟩,⟨⟨Z540,(R (R Z5397 u90 90) u112 112),Z540,Z540⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7596 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2632,Z4002⟩,⟨⟨(R u7 Z719 7),(R (R Z5612 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,(R (R Z7787 u44 44) u108 108),Z1837,Z1837⟩,(R u120 Z2857 120),Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z6816,Z1023,Z1023⟩,(R u120 Z2075 120),Z3427⟩,⟨⟨(R u71 Z368 71),(R Z5278 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R (R Z7287 u44 44) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2401,Z3739⟩,⟨⟨Z583,(R (R Z5439 u32 32) u96 96),Z583,Z583⟩,⟨(R u1 Z1666 1),Z7671,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2661,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z758,(R (R (R Z5634 u32 32) u96 96) u112 112),Z758,Z758⟩,⟨Z1894,(R (R Z7829 u44 44) u108 108),Z1894,Z1894⟩,(R u57 Z2939 57),(R (R (R Z4786 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z5117 u32 32) u84 84) u96 96),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1076,(R (R Z6878 u44 44) u108 108),Z1076,Z1076⟩,(R u121 Z2126 121),Z3506⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z7451 u28 28),Z1374,Z1374⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3806⟩,⟨⟨Z632,Z5547,Z632,Z632⟩,⟨Z1732,(R Z7734 u28 28),Z1732,Z1732⟩,(R Z2689 u56 56),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u1 Z827 1),Z5711,(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1923 u69 69),(R u63 (R u57 Z3029 57) 63),Z4862⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5153 u84 84),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1141 7),Z7034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2207,Z3613⟩,⟨⟨Z493,(R (R Z5366 u90 90) u112 112),Z493,Z493⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z7524 u28 28),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,(R u121 Z2551 121),Z3864⟩,⟨⟨(R u30 Z669 30),(R (R Z5592 u32 32) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1808,(R Z7753 u28 28),Z1808,Z1808⟩,Z2764,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z882,(R Z5777 u124 124),Z882,Z882⟩,(R u7 Z1981 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4991,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R Z6754 u28 28),Z971,Z971⟩,Z2024,Z3380⟩,⟨⟨(R u7 Z340 7),(R (R Z5235 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z7235,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R (R Z2316 u46 46) u61 61),Z3707⟩,⟨⟨Z545,(R (R Z5410 u90 90) u124 124),Z545,Z545⟩,⟨(R u63 Z1571 63),Z7615,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2643,(R Z4058 u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1854,(R (R (R Z7799 u44 44) u98 98) u108 108),Z1854,Z1854⟩,(R Z2877 u127 127),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R Z6839 u28 28),Z1053,Z1053⟩,(R u57 Z2089 57),Z3441⟩,⟨⟨(R u1 Z389 1),(R Z5293 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1293 30),(R (R Z7354 u28 28) u98 98),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u63 Z2409 63),Z3760⟩,⟨⟨Z593,(R Z5488 u112 112),Z593,Z593⟩,⟨(R u65 Z1701 65),(R (R Z7684 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,Z4206⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5641 u32 32) u96 96) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1900,Z7834,Z1900,Z1900⟩,(R u121 Z2955 121),(R (R Z4826 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z6936 u28 28),Z1103,Z1103⟩,Z2145,Z3521⟩,⟨⟨Z453,(R (R (R Z5346 u32 32) u90 90) u96 96),Z453,Z453⟩,⟨Z1381,(R (R Z7483 u44 44) u108 108),Z1381,Z1381⟩,(R u57 Z2515 57),Z3825⟩,⟨⟨Z641,(R Z5559 u112 112),Z641,Z641⟩,⟨Z1773,(R Z7738 u28 28),Z1773,Z1773⟩,(R u120 Z2704 120),Z4374⟩,⟨⟨(R u65 Z847 65),(R Z5723 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1931,(R u57 Z3033 57),(R Z4876 u112 112)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5172 u84 84) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z7097 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2214 u44 44),Z3645⟩,⟨⟨Z512,(R Z5376 u90 90),Z512,Z512⟩,⟨Z1484,(R (R Z7557 u44 44) u108 108),Z1484,Z1484⟩,(R (R Z2582 u54 54) u58 58),Z3880⟩,⟨⟨Z689,(R (R Z5598 u32 32) u96 96),Z689,Z689⟩,⟨Z1816,(R (R (R Z7759 u28 28) u44 44) u108 108),Z1816,Z1816⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5794 u124 124),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,(R u7 Z1990 7),Z3321,Z4962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4975,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R Z5809 u124 124),Z938,Z938⟩,(R u7 Z1997 7),Z3339⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z7163 u44 44) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2234,Z3663⟩,⟨⟨Z522,(R (R Z5383 u90 90) u112 112),Z522,Z522⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7578 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2608 u118 118) u122 122),Z3885⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5603 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1822,(R Z7766 u28 28),Z1822,Z1822⟩,(R u63 Z2840 63),Z4482⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5019 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R Z6796 u28 28),Z980,Z980⟩,Z2048,Z3388⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2336,Z3716⟩,⟨⟨Z557,(R (R Z5432 u32 32) u96 96),Z557,Z557⟩,⟨(R (R Z1601 u96 96) u127 127),Z7630,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2652,Z4082⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R (R Z7813 u44 44) u98 98) u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u128 (R u120 Z2913 120) 128),Z4740⟩⟩,⟨⟨⟨Z161,(R (R (R Z5102 u32 32) u84 84) u96 96),Z161,Z161⟩,⟨Z1064,(R Z6845 u28 28),Z1064,Z1064⟩,(R u121 Z2112 121),Z3469⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z7413 u28 28),Z1358,Z1358⟩,(R (R Z2448 u112 112) u127 127),Z3778⟩,⟨⟨Z599,(R (R Z5513 u32 32) u96 96),Z599,Z599⟩,⟨Z1718,(R (R Z7701 u44 44) u108 108),Z1718,Z1718⟩,Z2674,(R Z4270 u90 90)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5670 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1909,(R (R Z7843 u44 44) u108 108),Z1909,Z1909⟩,(R u121 Z2963 121),(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R Z5132 u84 84),Z269,Z269⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z3550⟩,⟨⟨Z470,(R Z5353 u90 90),Z470,Z470⟩,⟨Z1390,(R (R Z7497 u44 44) u108 108),Z1390,Z1390⟩,(R u121 Z2538 121),Z3854⟩,⟨⟨(R Z650 u69 69),(R Z5579 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1793,(R (R Z7743 u28 28) u98 98),Z1793,Z1793⟩,Z2735,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z5754 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1954,(R (R Z3069 u124 124) u127 127),(R (R Z4924 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4982 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5819 u112 112),Z958,Z958⟩,(R u71 Z2013 71),Z3353⟩,⟨⟨(R u71 Z332 71),(R Z5203 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z7192 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2239 u108 108),Z3672⟩,⟨⟨Z529,(R Z5391 u90 90),Z529,Z529⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7590 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2619,(R Z3986 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5609 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1830,(R (R (R Z7772 u44 44) u98 98) u108 108),Z1830,Z1830⟩,(R u120 Z2852 120),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z6807,Z989,Z989⟩,(R u120 Z2062 120),Z3422⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1256,Z7262,Z1256,Z1256⟩,(R (R Z2345 u110 110) u125 125),Z3735⟩,⟨⟨Z577,(R (R (R Z5436 u32 32) u96 96) u112 112),Z577,Z577⟩,⟨(R Z1605 u127 127),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2658,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,(R (R Z7823 u44 44) u108 108),Z1879,Z1879⟩,(R u120 Z2923 120),Z4747⟩⟩,⟨⟨⟨Z185,(R Z5111 u84 84),Z185,Z185⟩,⟨(R Z1073 u69 69),(R (R Z6865 u44 44) u108 108),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u121 Z2121 121),Z3500⟩,⟨⟨(R u65 Z427 65),(R Z5336 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z7446 u28 28),Z1369,Z1369⟩,Z2463,Z3800⟩,⟨⟨Z628,(R (R Z5517 u32 32) u96 96),Z628,Z628⟩,⟨Z1728,(R (R Z7728 u44 44) u108 108),Z1728,Z1728⟩,Z2681,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z5696 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u69 69),(R (R Z7850 u44 44) u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z3020 57),Z4839⟩⟩,⟨⟨⟨Z288,(R Z5140 u84 84),Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R Z7031 u44 44) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z3579⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z5363 u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z7518 u44 44) u108 108),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R u121 Z2547 121),Z3861⟩,⟨⟨(R u30 Z655 30),(R (R Z5589 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1799,(R (R (R Z7750 u28 28) u44 44) u108 108),Z1799,Z1799⟩,(R Z2745 u61 61),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z875,(R Z5766 u124 124),Z875,Z875⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4939 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4986 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z5848 u112 112) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u71 Z2021 71),Z3375⟩,⟨⟨(R u7 Z337 7),(R Z5228 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1194,(R Z7205 u28 28),Z1194,Z1194⟩,Z2306,Z3690⟩,⟨⟨Z541,(R (R Z5399 u90 90) u112 112),Z541,Z541⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z7601 u44 44) u108 108),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2633,Z4010⟩,⟨⟨(R u7 Z720 7),(R (R Z5613 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1839 u44 44),(R (R Z7791 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u120 Z2858 120),Z4602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z6817,Z1044,Z1044⟩,(R Z2078 u112 112),Z3428⟩,⟨⟨(R u71 Z369 71),(R Z5285 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R (R Z7288 u44 44) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2402,Z3756⟩,⟨⟨Z584,(R (R (R Z5441 u32 32) u96 96) u124 124),Z584,Z584⟩,⟨(R u1 Z1672 1),(R (R Z7674 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2662,(R Z4170 u84 84)⟩,⟨⟨Z765,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),Z765,Z765⟩,⟨Z1897,Z7830,Z1897,Z1897⟩,(R u57 Z2945 57),(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z5118 u32 32) u84 84) u96 96),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1077,(R (R Z6879 u44 44) u108 108),Z1077,Z1077⟩,(R u121 Z2128 121),Z3509⟩,⟨⟨Z436,(R (R (R Z5343 u32 32) u90 90) u96 96),Z436,Z436⟩,⟨Z1376,(R (R Z7457 u44 44) u108 108),Z1376,Z1376⟩,Z2507,Z3808⟩,⟨⟨Z635,(R Z5552 u112 112),Z635,Z635⟩,⟨Z1734,(R Z7735 u28 28),Z1734,Z1734⟩,(R u120 Z2693 120),Z4334⟩,⟨⟨(R u65 Z840 65),(R Z5715 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1924,(R u63 (R u57 Z3030 57) 63),Z4863⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5157 u84 84),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1145 7),(R Z7043 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2210 u44 44),Z3635⟩,⟨⟨Z499,(R (R Z5371 u90 90) u124 124),Z499,Z499⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z7527 u28 28) u44 44) u108 108),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,Z2560,Z3866⟩,⟨⟨Z679,(R (R Z5593 u32 32) u96 96),Z679,Z679⟩,⟨Z1813,(R Z7754 u28 28),Z1813,Z1813⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z897,(R Z5789 u112 112),Z897,Z897⟩,(R u7 Z1984 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5005 u112 112),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z973,(R (R Z6760 u44 44) u108 108),Z973,Z973⟩,Z2030,Z3382⟩,⟨⟨(R u7 Z341 7),(R (R Z5236 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),Z7245,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2318 u46 46) u61 61),Z3708⟩,⟨⟨Z546,(R (R Z5413 u90 90) u124 124),Z546,Z546⟩,⟨(R u63 Z1572 63),(R (R Z7623 u44 44) u108 108),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2646,Z4062⟩,⟨⟨(R u71 Z733 71),(R (R Z5619 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1863,(R (R (R Z7804 u44 44) u98 98) u108 108),Z1863,Z1863⟩,(R u128 (R u120 Z2909 120) 128),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5083 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R Z6840 u28 28) u98 98),Z1054,Z1054⟩,(R u57 Z2095 57),Z3443⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u63 Z2411 63),Z3762⟩,⟨⟨(R Z594 u108 108),(R (R Z5509 u32 32) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1703 65),Z7685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨Z785,(R (R (R Z5645 u32 32) u96 96) u124 124),Z785,Z785⟩,⟨Z1902,(R (R Z7837 u44 44) u108 108),Z1902,Z1902⟩,(R u121 Z2956 121),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z6992 u28 28),Z1105,Z1105⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3524⟩,⟨⟨Z456,(R (R (R Z5347 u32 32) u90 90) u96 96),Z456,Z456⟩,⟨Z1384,(R (R Z7484 u44 44) u108 108),Z1384,Z1384⟩,(R u57 Z2516 57),Z3830⟩,⟨⟨Z644,Z5562,Z644,Z644⟩,⟨Z1782,(R Z7739 u28 28),Z1782,Z1782⟩,(R (R Z2716 u84 84) u124 124),Z4386⟩,⟨⟨(R u65 Z849 65),(R Z5730 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1937,(R u57 Z3034 57),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z7128 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2226,Z3647⟩,⟨⟨Z514,(R Z5377 u90 90),Z514,Z514⟩,⟨Z1485,(R (R Z7561 u44 44) u108 108),Z1485,Z1485⟩,(R (R Z2585 u54 54) u58 58),Z3881⟩,⟨⟨(R Z699 u94 94),(R (R Z5599 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1817,(R Z7761 u28 28),Z1817,Z1817⟩,Z2825,(R (R (R Z4462 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5796 u112 112),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,(R u7 Z1992 7),Z3323,(R (R Z4966 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24304 ok24304)
