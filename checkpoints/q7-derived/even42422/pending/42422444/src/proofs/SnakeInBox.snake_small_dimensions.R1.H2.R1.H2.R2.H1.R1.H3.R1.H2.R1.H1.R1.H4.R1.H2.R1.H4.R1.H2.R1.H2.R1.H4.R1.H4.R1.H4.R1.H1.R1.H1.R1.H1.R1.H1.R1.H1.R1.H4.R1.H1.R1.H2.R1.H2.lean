import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37412 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258474123275) (lf 8560181059691454447664) (lf 90117)) (node (lf 123705863954589) (lf 13690830900) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259987013) (lf 1130496974353940492) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 7305604282303086018568) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 1144039659006836836) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 7822338327135587500096) (lf 57727649128485) (lf 57727649128485)) (node (lf 15101190345) (lf 1130534358420930582) (lf 15101190345) (lf 15101190345)) (node (lf 2007277) (lf 8560262102494514708488) (lf 2007277) (lf 2007277))) (node (node (lf 1450129) (lf 9150503880653881835548) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 1026932871938129996) (lf 16040452263) (lf 16040452263)) (node (lf 794715) (lf 1130512369261789222) (lf 794715) (lf 794715)) (node (lf 3244321) (lf 7305604289999667413014) (lf 3244321) (lf 3244321))) (node (node (lf 32437539397651) (lf 125351037157416) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107357) (lf 139646433312858) (lf 12685107357) (lf 12685107357)) (node (lf 61029942616103) (lf 134706147213380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 8781541979780278698016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597573) (lf 12483387450) (lf 909835988728627270) (lf 1597573)) (node (lf 2886000675) (lf 15033172020) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 1130491477332590612) (lf 15638143177) (lf 15638143177)) (node (lf 2056439) (lf 828752500516749320) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 1144050653854679160) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1144019866924826688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 1130531060154433562) (lf 14295916691) (lf 14295916691)) (node (lf 17249067201) (lf 8559955859918876213260) (lf 17249067201) (lf 17249067201))) (node (node (lf 1220629) (lf 9150593952646429409308) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 1026937269984608340) (lf 97318457409680) (lf 97318457409680)) (node (lf 105784551419033653416149022) (lf 1130522265135022122) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440941) (lf 101165136642070) (lf 3440941) (lf 3440941))) (node (node (lf 837756402512576650) (lf 16643981352) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557171377) (lf 139653278580836) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 1103503968992739416) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 8560081973902582349860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 116557292945492) (lf 1071965570347876414) (lf 1409392645)) (node (lf 55528894275619) (lf 9371810782835944980538) (lf 55528894275619) (lf 55528894275619)) (node (lf 927853687049044106) (lf 1103500665894404116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 8560036922513145774088) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 774704904928591900) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 8265096218100487585864) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 1103500666699710496) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 792710504794947596) (lf 3211529) (lf 3211529))) (node (node (lf 1252047976952643590) (lf 1144008871808172072) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 169328347742228) (lf 139652204838996) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321433) (lf 1130525564072607792) (lf 15101321433) (lf 15101321433)) (node (lf 3350935) (lf 6272613645666841002010) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 109962706092076) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 1130491476527284232) (lf 14161600707) (lf 14161600707)) (node (lf 57731139051561) (lf 6493884492663606050824) (lf 57731139051561) (lf 57731139051561)) (node (lf 85770966892555) (lf 972878685722574886) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 581639) (lf 9329000538) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 102261695660090) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731147) (lf 1130500273559961622) (lf 7449731147) (lf 7449731147)) (node (lf 141303956300009) (lf 891813890416492552) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7600842271574581133446) (lf 9371783744745506291740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 9371954905720602493000) (lf 1433647) (lf 1433647)) (node (lf 12691900403601495457864) (lf 1130514568150859812) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178773) (lf 7305658332095684329492) (lf 3178773) (lf 3178773))) (node (node (lf 12416458901) (lf 1116998268757737512) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 1144040757645852758) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 134703462531134) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 747685503637438496) (lf 3457353) (lf 3457353))) (node (node (lf 6375858207) (lf 9371972904725949218860) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 1103492968507588616) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 5682272789415183171592) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 125353654517800) (lf 1044936280029069354) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 155655) (lf 126453166161972) (lf 8781623053369664536624) (lf 155655)) (node (lf 12953329821) (lf 1117009263874179124) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 137998105034764) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017433774) (lf 6125039683181291503624) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 614411) (lf 1117019160754192486) (lf 614411) (lf 614411)) (node (lf 10920940888539839889416) (lf 954868679890862144) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15101141137) (lf 1130496975293464602) (lf 15101141137) (lf 15101141137)) (node (lf 2089087) (lf 5903624713299868942348) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 9150539909450900865052) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 123158993305676) (lf 35737416622125) (lf 35737416622125)) (node (lf 794709) (lf 1130525563401519142) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 8560009908611962896406) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 7114276904) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 125359358771296) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777123) (lf 1130522267014070342) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309929) (lf 7305658340891777351716) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597575) (lf 1035933476740448320) (lf 1071965575314260038) (lf 1597575)) (node (lf 11476967587) (lf 1144039658134208564) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874296258696) (lf 1130494775867523092) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2056419) (lf 7969732104954111623176) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 918820090991149084) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199679471754) (lf 9371981922920320254016) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973385285) (lf 1103473178908606496) (lf 5973385285) (lf 5973385285)) (node (lf 1157564758855778496) (lf 6272586616372495335436) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10182981059645083369476) (lf 126454307012636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 1008922871206723668) (lf 1466419) (lf 1466419)) (node (lf 140202833862863) (lf 1130534359763107882) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375413) (lf 82467935993878) (lf 3375413) (lf 3375413))) (node (node (lf 2214830107) (lf 94565113954348) (lf 2214830107) (lf 2214830107)) (node (lf 141300197630113) (lf 16643981418) (lf 141300197630113) (lf 141300197630113)) (node (lf 8781695141208057757862) (lf 1130534362850115672) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3449251) (lf 891802890871013412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 1117009264881107028) (lf 1044943972181000260) (lf 4630683653)) (node (lf 55528894341157) (lf 8265060181606887161914) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 1130531059751780372) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798679) (lf 7305676339897124077576) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 918820090991247388) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 109957203279944) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1130534359092019232) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 1044936278015803404) (lf 3326217) (lf 3326217))) (node (node (lf 1302679) (lf 136347495333928) (lf 1302679) (lf 1302679)) (node (lf 16577405095) (lf 7114276950) (lf 16577405095) (lf 16577405095)) (node (lf 141302345490593) (lf 1130534360165761072) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522881) (lf 828753601236353050) (lf 3522881) (lf 3522881))) (node (node (lf 846763051944411276) (lf 116559775957036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336097181763) (lf 1130494775062216712) (lf 42336097181763) (lf 42336097181763)) (node (lf 136904835916005) (lf 7453115184498247565320) (lf 136904835916005) (lf 136904835916005)) (node (lf 85770967367708) (lf 891803990382641190) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1630343) (lf 1138778) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 123157785346106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695947) (lf 137998776123414) (lf 1695947) (lf 1695947)) (node (lf 9445854497302812360888) (lf 1044936277747367944) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288473613) (lf 105563585773596) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (node (lf 136903762026697) (lf 1103512761596231716) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 1044936278552674324) (lf 3211543) (lf 3211543))) (node (node (lf 14564139157) (lf 954875276826345512) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371814629418) (lf 1026943867054456922) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339076) (lf 138003205521470) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260747) (lf 792721499911225376) (lf 3260747) (lf 3260747))) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821732469624815622) (lf 1130525561388253192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 6493929528659879837704) (lf 15906676941) (lf 15906676941)) (node (lf 327691) (lf 8781623050071129653290) (lf 327691) (lf 327691))))) (node (node (node (node (lf 286739) (lf 136348770959412) (lf 118759604551742) (lf 286739)) (node (lf 12953329809) (lf 7114244148) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745161) (lf 1103500665357533196) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 720650711330979848) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 1106026) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 9371900858127027437632) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159128408208) (lf 137999044558874) (lf 123159128408208) (lf 123159128408208)) (node (lf 1720444884563509310) (lf 6493920523659648335884) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 1026906483659063324) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 9150611993433217990732) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 696349) (lf 1103478677137915946) (lf 696349) (lf 696349)) (node (lf 3326247) (lf 747680006079299606) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856825886) (lf 9371981940512506298464) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407277777095) (lf 1130531063107223622) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162479) (lf 6494019616045590200356) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335443) (lf 954873077803057159) (lf 1071975470918910040) (lf 1335443)) (node (lf 12013854883) (lf 139646433312820) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 134702523645972) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 6494001586253917896712) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 85769020833820) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 1130500274231050272) (lf 119311307530389) (lf 119311307530389)) (node (lf 3252619) (lf 6493992581253686394892) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 139648446742556) (lf 10537312389) (lf 10537312389)) (node (lf 1532083) (lf 123159530176596) (lf 1532083) (lf 1532083)) (node (lf 139653010940062) (lf 134701986119728) (lf 139653010940062) (lf 139653010940062)) (node (lf 3522869) (lf 972859988790247446) (lf 3522869) (lf 3522869))) (node (node (lf 2214830093) (lf 7084387488397454164012) (lf 2214830093) (lf 2214830093)) (node (lf 1153027620096835744) (lf 1130480481410842632) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1908841) (lf 1103512766159634536) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 704523) (lf 8191327255104513048646) (lf 11074084997)) (node (lf 125905692565637) (lf 116560715481146) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167947789) (lf 1103469879702585366) (lf 5167947789) (lf 5167947789)) (node (lf 17114783975) (lf 792708305369038856) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433739) (lf 85769020932124) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 1144024264971305032) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 1103478676735262756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 675621312126959636) (lf 3260685) (lf 3260685))) (node (node (lf 14563860629) (lf 102261695397928) (lf 14563860629) (lf 14563860629)) (node (lf 135252279705750) (lf 1035951066443415638) (lf 135252279705750) (lf 135252279705750)) (node (lf 1153045214564909216) (lf 134703731900490) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227973) (lf 891813891624452122) (lf 3227973) (lf 3227973))) (node (node (lf 2214846487) (lf 11543429164) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 134702523547656) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 6124985639985762959368) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 1116978478555529244) (lf 7969885243834116915238) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9740061023700435124228) (lf 15033491552) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 1035930175990972474) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1130512368188047382) (lf 13893198023) (lf 13893198023)) (node (lf 2089211) (lf 909801896486141960) (lf 2089211) (lf 2089211))) (node (node (lf 9731940489) (lf 900805693421453340) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 954875277229064268) (lf 4228243495) (lf 4228243495)) (node (lf 15101272265) (lf 1130500274633703462) (lf 15101272265) (lf 15101272265)) (node (lf 3326231) (lf 999880487445495828) (lf 3326231) (lf 3326231))) (node (node (lf 14564139145) (lf 13690830888) (lf 14564139145) (lf 14564139145)) (node (lf 102816351084699) (lf 1117015860944044122) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425509) (lf 138004682096702) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277145) (lf 1044936279357980704) (lf 3277145) (lf 3277145))) (node (node (lf 1318945) (lf 105560230330420) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1103463281961631756) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438324327) (lf 7453160220494521352200) (lf 69826438324327) (lf 69826438324327)) (node (lf 139647037456424) (lf 999900284157935664) (lf 139647037456424) (lf 139647037456424))))) (node (node (node (node (lf 1106053) (lf 1026922976333217803) (lf 118759604551748) (lf 1106053)) (node (lf 8265006124671624773776) (lf 7114276916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638012103) (lf 1103464382010146836) (lf 15638012103) (lf 15638012103)) (node (lf 2023669) (lf 7969714090555602108424) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 16643981323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 105560230510656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1130514567479771162) (lf 5839167571) (lf 5839167571)) (node (lf 1153061709118619870) (lf 7305577262904345001996) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14161207443) (lf 1116978477548650524) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 136353133035596) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701915) (lf 138000118349866) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 7305703369191469744150) (lf 3244331) (lf 3244331))) (node (node (lf 6862900449933387776138) (lf 15435874344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 126459138850916) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1130525565817438282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342703) (lf 792723698934480932) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 13422911560) (lf 108856349327422) (lf 872488965)) (node (lf 8338730055520019054755) (lf 7822284280641524072506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 134700107071508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 7305658325498614562824) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 774704903854850076) (lf 647185) (lf 647185)) (node (lf 1351104630041640972) (lf 8265060189303468556360) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 134154714497172) (lf 137999447261216) (lf 134154714497172) (lf 134154714497172)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 1008900880973791272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 126458065109076) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 8191246163922941165590) (lf 3211583) (lf 3211583))) (node (node (lf 103914386186389) (lf 864785692495446060) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1130485978969063432) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 5682227753418909384712) (lf 66527500755017) (lf 66527500755017)) (node (lf 3383707) (lf 101166210334758) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 125351037190155) (lf 8781650096957661364312) (lf 1105927)) (node (lf 125355399856260) (lf 102261695627322) (lf 125355399856260) (lf 125355399856260)) (node (lf 129756131049612) (lf 1103473178237517846) (lf 129756131049612) (lf 129756131049612)) (node (lf 1693419988264484952) (lf 7969786148149640167432) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695879) (lf 8264979100320919928860) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 1117002666804461640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769429) (lf 137999715647524) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 6272586620770541846548) (lf 3244303) (lf 3244303))) (node (node (lf 12416376969) (lf 105558888153128) (lf 12416376969) (lf 12416376969)) (node (lf 1581241) (lf 1144037459110920278) (lf 1581241) (lf 1581241)) (node (lf 7181492323) (lf 134706147819630) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7969885237237047148570) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 11543461932) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 134699301765128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093896) (lf 7305577260705321746440) (lf 136355080093896) (lf 136355080093896)) (node (lf 9328558120) (lf 828759099868315690) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 9740205152083120300038) (lf 15301927012) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26940786663433) (lf 1116994970223198266) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 1103503964563554326) (lf 16040714439) (lf 16040714439)) (node (lf 2056381) (lf 8191246156226359771144) (lf 2056381) (lf 2056381))) (node (node (lf 11879456905) (lf 918820091930968092) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 9150539935839179931724) (lf 11879702695) (lf 11879702695)) (node (lf 6376087627) (lf 137999849865254) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 8781559987581718446100) (lf 3277083) (lf 3277083))) (node (node (lf 972878684649324680) (lf 14227767336) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224218816401005428890) (lf 15435874394) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099008066820260004) (lf 138003205521476) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277151) (lf 999887084515262496) (lf 3277151) (lf 3277151))) (node (node (lf 10625756950164884652048) (lf 1008916274136809524) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177416278150) (lf 1130491476795719692) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503584176538449985582) (lf 5903651732698609958920) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 11543830572) (lf 972874282441408560) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 155653) (lf 105562444922932) (lf 8781541988576371720240) (lf 155653)) (node (lf 12953329823) (lf 116554004594740) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 1103478675124649996) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017630414) (lf 7453178234893030866952) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 106507) (lf 15436144742) (lf 106507) (lf 106507)) (node (lf 57727112224777) (lf 8412634137495366893632) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101173961) (lf 1130491477735243802) (lf 15101173961) (lf 15101173961)) (node (lf 2007229) (lf 8781695088973470040072) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 954848888681562140) (lf 1204243) (lf 1204243)) (node (lf 1071953480082866342) (lf 13690945612) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 745557) (lf 1130514568285077542) (lf 745557) (lf 745557)) (node (lf 3277089) (lf 720658408315027478) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 704552) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 16643981402) (lf 12953559213) (lf 12953559213)) (node (lf 57731273252903) (lf 138004682096708) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 8781623044573571514400) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138823) (lf 1144016568994218042) (lf 972886383511928902) (lf 1138823)) (node (lf 3422871587) (lf 1117015860944044084) (lf 3422871587) (lf 3422871587)) (node (lf 14564270217) (lf 1103472078591655956) (lf 14564270217) (lf 14564270217)) (node (lf 2023651) (lf 738665109840494600) (lf 2023651) (lf 2023651))) (node (node (lf 112710479126669) (lf 774704900767809564) (lf 112710479126669) (lf 112710479126669)) (node (lf 783720904639398026) (lf 1026926275271098432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 116562394103954) (lf 1130534358689366042) (lf 116562394103954) (lf 116562394103954)) (node (lf 17249018081) (lf 8781316788803793485836) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801187861) (lf 9371954881531346681884) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 14227783764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658228184424664121374) (lf 1130525563669954602) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 891813891356016662) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 17046683688) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 136354877866086) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 1130525566756962392) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 891813892295540772) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 1008922873824018516) (lf 1071975465952673854) (lf 2483134469)) (node (lf 29140078370853) (lf 900822186095870010) (lf 29140078370853) (lf 29140078370853)) (node (lf 927853687049044106) (lf 1103503964429336596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 8781397851398063046664) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 94568469331996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 8412670170690432434248) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641372183) (lf 1130522264463933472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 7305703363693911605260) (lf 3227913) (lf 3227913))) (node (node (lf 1252047977422446598) (lf 5771788328) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12416606375) (lf 123151745499222) (lf 12416606375) (lf 12416606375)) (node (lf 123710025179297) (lf 1103509463866605616) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375425) (lf 7305631313796454940698) (lf 3375425) (lf 3375425))) (node (node (lf 720662262378037388) (lf 918828888023990316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 1103472077786349576) (lf 15235342531) (lf 15235342531)) (node (lf 66527500509225) (lf 828739306377019400) (lf 66527500509225) (lf 66527500509225)) (node (lf 112159246352395) (lf 999900283486847014) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1122439) (lf 737287) (lf 1122439) (lf 1122439)) (node (lf 10846892702916925472774) (lf 12482986042) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6375989319) (lf 134702523662358) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185305) (lf 909828288926007304) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187857) (lf 7379562406379015110684) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8486529204579442917448) (lf 3288719403) (lf 3288719403)) (node (lf 12691900407449987498056) (lf 1103500666968145956) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195157) (lf 7305703368091958116372) (lf 3195157) (lf 3195157))) (node (node (lf 14563942549) (lf 109956934729768) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115755) (lf 868438) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 138001997414462) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 7305658338692754096160) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 9371981911925203976236) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 1130514566271811592) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 5903633718300100444168) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 126453166161960) (lf 1071957877793341482) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 155659) (lf 1105972) (lf 8781695110963702595632) (lf 155659)) (node (lf 15100813469) (lf 1144030862041055284) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 137998105083916) (lf 57730333745221) (lf 57730333745221)) (node (lf 1144045712428351662) (lf 6272613635771236352008) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155211) (lf 1144040758250029158) (lf 1155211) (lf 1155211)) (node (lf 10920940892388331913224) (lf 954868681233039424) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 123159128408264) (lf 1130500273828397082) (lf 123159128408264) (lf 123159128408264)) (node (lf 69826438225983) (lf 6051198665889813790732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3422740499) (lf 85767947468828) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622121) (lf 9150593979034708475980) (lf 35737416622121) (lf 35737416622121)) (node (lf 794701) (lf 1103509463195516966) (lf 794701) (lf 794701)) (node (lf 3227943) (lf 6493992586751244533782) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 737320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 9150612004428334268512) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608643271) (lf 1103503967784779846) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342697) (lf 7969741127546529169444) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1204363) (lf 105560230330375) (lf 1044946176573243466) (lf 1204363)) (node (lf 12013838499) (lf 15435874356) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1130496974890811412) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 85767678656540) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 12885770304) (lf 1417261) (lf 1417261)) (node (lf 5973385237) (lf 1130494776672829472) (lf 5973385237) (lf 5973385237)) (node (lf 3187075) (lf 7305604284502109274124) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 10469851164) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 1026937269984641108) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862815) (lf 134702523875376) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391797) (lf 972859988790198294) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 11543150636) (lf 15944730714125) (lf 15944730714125)) (node (lf 869298094524989600) (lf 1144050653250650218) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076843046387410583718) (lf 1103509466953613406) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473785) (lf 7969885242734605287460) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 1117009265149542484) (lf 1071965570347876420) (lf 4630814725)) (node (lf 55528894275589) (lf 918836585679126586) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 1103512760522489876) (lf 1679437) (lf 1679437)) (node (lf 17114800375) (lf 8191120055436793167880) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 85767678754844) (lf 1433745) (lf 1433745)) (node (lf 130304007577765) (lf 1008916274136924232) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 1103473179177041956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 909804095509348364) (lf 3178765) (lf 3178765))) (node (node (lf 10805764245) (lf 139646432870440) (lf 10805764245) (lf 10805764245)) (node (lf 16577405079) (lf 737366) (lf 16577405079) (lf 16577405079)) (node (lf 17248821465) (lf 16845832254) (lf 17248821465) (lf 17248821465)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413179532) (lf 9150539918246993887276) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 46734143692867) (lf 1130496974085505032) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608659657) (lf 7969624018563054534664) (lf 128108608659657) (lf 128108608659657)) (node (lf 10470088732) (lf 972868784883269670) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1122313) (lf 139647037456474) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 9371954898024021098554) (lf 11745419427) (lf 11745419427)) (node (lf 1695943) (lf 134700241289238) (lf 1695943) (lf 1695943)) (node (lf 9445854497302812229816) (lf 1071957875511640072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214731785) (lf 9371810766343270563868) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 13422641224) (lf 3154468903) (lf 3154468903)) (node (lf 14564368585) (lf 1130534359360454692) (lf 14564368585) (lf 14564368585)) (node (lf 3227927) (lf 891794094777942036) (lf 3227927) (lf 3227927))) (node (node (lf 12416458889) (lf 112156226453544) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629402) (lf 1035951066443415642) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339044) (lf 138003608223806) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342667) (lf 7305703374689027883040) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 139649520484396) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 1103509461182251016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 828744803935240200) (lf 15906676909) (lf 15906676909)) (node (lf 1138728) (lf 101166881472560) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 548883) (lf 139647305891892) (lf 127555697705022) (lf 548883)) (node (lf 15100813457) (lf 704564) (lf 15100813457) (lf 15100813457)) (node (lf 12101532535098123534404) (lf 1130525561656688652) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811059) (lf 720650711733633032) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 868363) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1008911876090413120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159128375440) (lf 137999044608026) (lf 123159128375440) (lf 123159128375440)) (node (lf 141304358887647) (lf 828743704692031500) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14161191059) (lf 1035913683048022044) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 126457528238156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 630813) (lf 1130500274902138922) (lf 630813) (lf 630813)) (node (lf 3457321) (lf 7305658333195195957270) (lf 3457321) (lf 3457321))) (node (node (lf 102815008792731) (lf 15301640232) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719620923834398) (lf 15033253984) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 131407277777063) (lf 1103512763877933126) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244399) (lf 8560054952304818077732) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597587) (lf 13422362631) (lf 1044957171689521246) (lf 1597587)) (node (lf 15235080355) (lf 16643981364) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 138001058529300) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 828753600028393480) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 10469310492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 139650862661696) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154915848402) (lf 134702523744288) (lf 134154915848402) (lf 134154915848402)) (node (lf 3260675) (lf 8560027917512914272268) (lf 3260675) (lf 3260675))) (node (node (lf 14295474325) (lf 864785690750451752) (lf 14295474325) (lf 14295474325)) (node (lf 1466531) (lf 9150593983432754987092) (lf 1466531) (lf 1466531)) (node (lf 1144037465621381278) (lf 138000521003056) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359035) (lf 999881586957123606) (lf 3359035) (lf 3359035))) (node (node (lf 88521223397525) (lf 837764094731173932) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027619828400288) (lf 1103463281693196296) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500755045) (lf 1130534363923857512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3219847) (lf 7305703377987562766374) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 1138774) (lf 8560262136579375169606) (lf 10000375941)) (node (lf 94569074278532) (lf 9371900854828492554298) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480331) (lf 1130491477466808342) (lf 15906480331) (lf 15906480331)) (node (lf 2089207) (lf 792708305771692040) (lf 2089207) (lf 2089207))) (node (node (lf 1695883) (lf 10469408796) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 1008916274136957000) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1130500274499485732) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 675621312529612820) (lf 3293453) (lf 3293453))) (node (node (lf 10805764233) (lf 12482723880) (lf 10805764233) (lf 10805764233)) (node (lf 1107986675349635222) (lf 123152416637014) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859683) (lf 138002266783818) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 1044936278955327514) (lf 3342661) (lf 3342661))) (node (node (lf 4228128799) (lf 1116987273641639980) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 138001058430984) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 828743704423596040) (lf 136355080093924) (lf 136355080093924)) (node (lf 1116978478823964700) (lf 8191246172719034187814) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9740205138888510980100) (lf 15033171979) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 126456320278586) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1130514567211335702) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 972852292208853000) (lf 2056379) (lf 2056379))) (node (node (lf 10805715085) (lf 109961632350236) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 8265096220299510841420) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 134702523793446) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 8191246162823429537812) (lf 3162395) (lf 3162395))) (node (node (lf 828750302433935496) (lf 116554273030184) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1126003273486450858) (lf 1144037459110920282) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1099008067021611234) (lf 134703462531140) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3342681) (lf 891800691847708704) (lf 3342681) (lf 3342681))) (node (node (lf 53328528777233) (lf 12885426228) (lf 53328528777233) (lf 53328528777233)) (node (lf 927851487757353094) (lf 1130484879725854732) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076833839) (lf 7969669054559328321544) (lf 61030076833839) (lf 61030076833839)) (node (lf 139647305891880) (lf 1044936280431722544) (lf 139647305891880) (lf 139647305891880))))) (node (node (node (node (lf 1138821) (lf 1026922978950807610) (lf 122058139484228) (lf 1138821)) (node (lf 1335331) (lf 737332) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 1130485979774369812) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 6125057697579801018376) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 12885606464) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 1130522264061280282) (lf 6107603027) (lf 6107603027)) (node (lf 1148555360443678942) (lf 7453151215494289850380) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013756563) (lf 1144000075715526684) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 139651667968076) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701911) (lf 1103490771766001706) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 7969786155846221561878) (lf 3260715) (lf 3260715))) (node (node (lf 711654513434574986) (lf 1144040757645852712) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 15301689444) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1103509465611436106) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 7305703376888051138596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1117002667811340360) (lf 122052099473470) (lf 1409359877)) (node (lf 1351717) (lf 864793389076840506) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1103490770289606676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 7453232278088559411208) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 8264916049926136627228) (lf 253963) (lf 253963)) (node (lf 1351106279510409228) (lf 112163608428616) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 134154915848340) (lf 1103490771094913056) (lf 134154915848340) (lf 134154915848340)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 1026915279751708712) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 14227947604) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510338081) (lf 1103500667773452336) (lf 6510338081) (lf 6510338081)) (node (lf 3244351) (lf 8781541974282720559126) (lf 3244351) (lf 3244351))) (node (node (lf 103914386186381) (lf 864785693569187884) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1103466580228128776) (lf 5033730115) (lf 5033730115)) (node (lf 66527500754985) (lf 5903588682303826657288) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408255) (lf 101166210383910) (lf 3408255) (lf 3408255)))) (node (node (node (lf 73735) (lf 126452897726554) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 1144016568389910586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1130494776001740822) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 8560081958509419560968) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433759) (lf 8486340029205837201436) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 1144024264971337800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426865737) (lf 134701180813348) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 6272613642368306118676) (lf 3260687) (lf 3260687))) (node (node (lf 14563860617) (lf 105559156588584) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 15301640278) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 138004682702958) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 8781650062872800903194) (lf 3260743) (lf 3260743))) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 137997836648456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080077512) (lf 7969660047360073564168) (lf 136355080077512) (lf 136355080077512)) (node (lf 102263909990440) (lf 7453277332776530870314) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 13490004101) (lf 15301640203) (lf 13490004101) (lf 13490004101)) (node (lf 57727649128487) (lf 1144016568390074426) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 1130525562327777302) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 8560181037701221892104) (lf 2105589) (lf 2105589))) (node (node (lf 1187977) (lf 8265060165114212745244) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 112156226535500) (lf 16040468655) (lf 16040468655)) (node (lf 6107521051) (lf 134701315031078) (lf 6107521051) (lf 6107521051)) (node (lf 3326235) (lf 8560262109091584475156) (lf 3326235) (lf 3326235))) (node (node (lf 972878685320429704) (lf 1117009263874179112) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1126002723126591642) (lf 1144040757645852762) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1099008067021611172) (lf 134705073340484) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3318163) (lf 1044923081460056096) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225552) (lf 13422362676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 1103472078054785036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538181550126) (lf 6051225685288554807304) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 11543085067) (lf 1071953475719954480) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 286725) (lf 125351036878859) (lf 8191327243009885143088) (lf 286725)) (node (lf 15100813471) (lf 1008922871206674484) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745223) (lf 1130500272888872972) (lf 57730333745223) (lf 57730333745223)) (node (lf 139654017630382) (lf 7969687068957837836296) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 112163071557696) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758963857) (lf 1130493676758532122) (lf 13758963857) (lf 13758963857)) (node (lf 1941693) (lf 5534689831825006821388) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 8265096193911231774748) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1144026463994593356) (lf 1450033) (lf 1450033)) (node (lf 745549) (lf 1103500667102363686) (lf 745549) (lf 745549)) (node (lf 3227941) (lf 7305631311597431685142) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 123151745499176) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 17046683738) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 1130514570432561222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 6494001601647080685604) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 1144016569262653498) (lf 999907981276201030) (lf 1204359)) (node (lf 6644097059) (lf 15301640244) (lf 6644097059) (lf 6644097059)) (node (lf 15638012041) (lf 1130493676355878932) (lf 15638012041) (lf 15638012041)) (node (lf 2023635) (lf 738665110243147784) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 85765396955164) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654346) (lf 125357211287616) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1744981) (lf 1103472079396962336) (lf 1744981) (lf 1744981)) (node (lf 17249018049) (lf 675616914483101708) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182836931262867980292) (lf 125354795368476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105564995960976) (lf 1117009263874195540) (lf 105564995960976) (lf 105564995960976)) (node (lf 105785658228184424395685918) (lf 1103509463463952426) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244337) (lf 999900282413105174) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236565) (lf 94563771777068) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 139653412798566) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 1103509466550960216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408249) (lf 999900283352629284) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 972886377069330500) (lf 4630618117)) (node (lf 55528357437477) (lf 109963645616186) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263389532298) (lf 1130525562193559572) (lf 113263389532298) (lf 113263389532298)) (node (lf 8523800679) (lf 6494019600652427411464) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 116561655005256) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 1130525562998865952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 8560081960708442816524) (lf 3260681) (lf 3260681))) (node (node (lf 10256777031044682629126) (lf 123151745187880) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606359) (lf 125351037190230) (lf 12416606359) (lf 12416606359)) (node (lf 17248821471) (lf 1130531061630828592) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 6493992588950267789338) (lf 3408193) (lf 3408193))) (node (node (lf 846764701413228692) (lf 112161729380396) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161633475) (lf 1130493675550572552) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 630578719186059272) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 116557292929035) (lf 1044936279760633894) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1237127) (lf 1106010) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1144016568389943354) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 138001058545686) (lf 7449731143) (lf 7449731143)) (node (lf 136904835801273) (lf 972878683709308936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 864776896402423836) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493385) (lf 1130525563267301412) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227925) (lf 8781442893991406600212) (lf 3227925) (lf 3227925))) (node (node (lf 12416360585) (lf 1035937872303685672) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 16643981398) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 138002265882686) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7305676353091263610912) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 1116987273641803820) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 1103500665089097736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 6051207670890045292552) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9329000488) (lf 909820588183765034) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 286731) (lf 425995) (lf 12348588094) (lf 286731)) (node (lf 123705863938193) (lf 123151745466420) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 1130512367516958732) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 6493974564656153624584) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269899) (lf 1144040757645852683) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 1008919579920498832) (lf 134702523695130) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1720444884563640414) (lf 6124985642184786214924) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 1026906483659030556) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 9371954907919625748556) (lf 35737416605737) (lf 35737416605737)) (node (lf 794653) (lf 1130531060959739942) (lf 794653) (lf 794653)) (node (lf 3260711) (lf 828752501456273430) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 139646433181736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 1035951066711900256) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608643239) (lf 1130525565549002822) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391851) (lf 8560036937906308562980) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 12885426187) (lf 999917876880851032) (lf 1335435)) (node (lf 15235063971) (lf 868404) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 1103478675661520916) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056371) (lf 8781388844198808289288) (lf 2056371) (lf 2056371))) (node (node (lf 7526974222789667537028) (lf 1008892084880736284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 1116998268758081600) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 1130496975696117792) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 6272613637970259607564) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 1144000075715657756) (lf 14295408787) (lf 14295408787)) (node (lf 3557187619) (lf 14227816532) (lf 3557187619) (lf 3557187619)) (node (lf 139653010940110) (lf 138001058758704) (lf 139653010940110) (lf 139653010940110)) (node (lf 3424565) (lf 1044917583901868054) (lf 3424565) (lf 3424565))) (node (node (lf 1946378253) (lf 1116987273641361452) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620096901296) (lf 139654620758136) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266164902) (lf 1130531064717836382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506553) (lf 8781695104366632828964) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 123154362794070) (lf 999917870841004100) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 112162668904506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167996997) (lf 1130534358286712852) (lf 5167996997) (lf 5167996997)) (node (lf 16712130791) (lf 8781415865796572561416) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1008892084880834588) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 13422477384) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106603593) (lf 1130494776941264932) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 5903633724897170210836) (lf 3195149) (lf 3195149))) (node (node (lf 10134659209) (lf 102260621656104) (lf 10134659209) (lf 10134659209)) (node (lf 101167016493206) (lf 139646433181782) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272225) (lf 16443179076) (lf 15101272225) (lf 15101272225)) (node (lf 3178821) (lf 7305676349792728727578) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 94564040491052) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 1103478674856214536) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835915977) (lf 5534689829625983565832) (lf 136904835915977) (lf 136904835915977)) (node (lf 10469212171) (lf 999890383050145830) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 40134925950981) (lf 139647305891930) (lf 40134925950981) (lf 40134925950981)) (node (lf 15503515811) (lf 1026922976736215098) (lf 15503515811) (lf 15503515811)) (node (lf 1827023) (lf 137998776172566) (lf 1827023) (lf 1827023)) (node (lf 9187586568371679461560) (lf 909801896486092808) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288473609) (lf 7527172387765978988572) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 136352864600136) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 1130496976098770982) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 891794094777991188) (lf 3277079) (lf 3277079))) (node (node (lf 14563942537) (lf 1008918473160097832) (lf 14563942537) (lf 14563942537)) (node (lf 1414162721943142426) (lf 123152416637018) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 134705744511038) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 8781442900588476366880) (lf 3359063) (lf 3359063))) (node (node (lf 14966579351) (lf 102261695397940) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 1103512759717183496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 675614715459846152) (lf 15906480301) (lf 15906480301)) (node (lf 136348502523944) (lf 891813893100847152) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 548899) (lf 102263641817146) (lf 108863999754308) (lf 548899)) (node (lf 15101075617) (lf 136347495612468) (lf 15101075617) (lf 15101075617)) (node (lf 12101532535098123534344) (lf 1103509461450686476) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 1138794) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1026926274868330560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123158994157712) (lf 1103490770692259866) (lf 123158994157712) (lf 123158994157712)) (node (lf 9445881521099734106334) (lf 666609714825691148) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10403111059) (lf 85769021243420) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 13691076684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 138001058709546) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 828759098526138390) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 1117018059967332392) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732696719070832476190) (lf 136354475212896) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805324288199) (lf 1130534361642156102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 1071978769453793374) (lf 1597603)) (node (lf 12013887651) (lf 17046683700) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 134700107022356) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 747672309095251976) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253969) (lf 774704901304713244) (lf 253969) (lf 253969)) (node (lf 1351106279510458404) (lf 7822338331533634011208) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1098997070630109332) (lf 137999447212064) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3285391) (lf 828753600296828940) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 900814488306286632) (lf 14295408773) (lf 14295408773)) (node (lf 1466515) (lf 125358553464916) (lf 1466515) (lf 1466515)) (node (lf 1144037465621381278) (lf 1103490772168654896) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391803) (lf 1044917583901917206) (lf 3391803) (lf 3391803))) (node (node (lf 88521223397517) (lf 837764095804915756) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 1130484879457419272) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498697) (lf 5460866824533992112136) (lf 57731273498697) (lf 57731273498697)) (node (lf 3416479) (lf 7969786164642314584102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 136348502523990) (lf 8781623065464292442182) (lf 11074117765)) (node (lf 125355869642914) (lf 102260621885498) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980237) (lf 1103472078725873686) (lf 13758980237) (lf 13758980237)) (node (lf 2023655) (lf 7305703361494888349704) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 7527109337371195686940) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 109958277054536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 134702523777060) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 7305586274501646270484) (lf 3162383) (lf 3162383))) (node (node (lf 12416458903) (lf 1116994970222805032) (lf 12416458903) (lf 12416458903)) (node (lf 135252279607446) (lf 15033172054) (lf 135252279607446) (lf 135252279607446)) (node (lf 6913040483) (lf 134704671424600) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 891797393312874522) (lf 3162439) (lf 3162439))) (node (node (lf 6375612447) (lf 1035922479141044268) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 134699301715976) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542600) (lf 666607515802435592) (lf 128108541542600) (lf 128108541542600)) (node (lf 94567060045864) (lf 8560262118987189125158) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 79791760605864921497911300) (lf 1117015861950873696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 9371981919621785370682) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 1103500666028621846) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 1044909887320522760) (lf 2105595) (lf 2105595))) (node (node (lf 11879456909) (lf 7822338307344378200092) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8412670172889455689804) (lf 7449600047) (lf 7449600047)) (node (lf 16711885001) (lf 138001058676774) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 8560181044298291658772) (lf 3195163) (lf 3195163))) (node (node (lf 972865490509791368) (lf 1008922871206674472) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1126003273486450842) (lf 15301640282) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9003074085041039229092) (lf 138001997414468) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391835) (lf 891800691847757856) (lf 3391835) (lf 3391835))) (node (node (lf 53330676293661) (lf 1144019866924613684) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 1130485979237498892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324303) (lf 8191029983444245594120) (lf 69826438324303) (lf 69826438324303)) (node (lf 1026915282369413164) (lf 1071957878195994672) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1204357) (lf 1035930178205564986) (lf 127555697705028) (lf 1204357)) (node (lf 2617548835) (lf 139646433181748) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 1130488178797658132) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 6272631650169745866760) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017453136398098442) (lf 17046757502) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 1116998268757917760) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (node (lf 17249067257) (lf 7969660049559096819724) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161240211) (lf 8412724189696705167388) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 116554273046612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364451415) (lf 1130512369530224682) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 8560081966206000955414) (lf 3309867) (lf 3309867))) (node (node (lf 837756402579759242) (lf 868392) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 175926223028256) (lf 1144039658134257764) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1130531063375659082) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 7453277329477995986980) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 13691347020) (lf 130849266237502) (lf 2483101701)) (node (lf 29139809902627) (lf 864793390150582330) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385855918090) (lf 1130512368053829652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 8412490002516081475612) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 954873077937373256) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 1130512368859136032) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 8560054939110678544396) (lf 3383707) (lf 3383707))) (node (node (lf 1252017190627065862) (lf 11543085096) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 169328347856916) (lf 1117009263874359380) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690018337) (lf 1130522265537675312) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 8560262110191096102934) (lf 3277119) (lf 3277119))) (node (node (lf 88521223348365) (lf 900814489514475564) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1130488177992351752) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 6124949611188743929864) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441023) (lf 891813892429758502) (lf 3441023) (lf 3441023)))) (node (node (node (lf 188423) (lf 7114276871) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 1008908577555562554) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 101164197068808) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 837755299711893532) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 123158724870216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769417) (lf 1103490771363348516) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 7305631310497920057364) (lf 3293455) (lf 3293455))) (node (node (lf 14564139159) (lf 1008911876090232872) (lf 14564139159) (lf 14564139159)) (node (lf 2039993) (lf 1117018059967332438) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 16442228798) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7305649331493499338784) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943859833552900) (lf 1103490769484300296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61030076801067) (lf 8191020976244990836744) (lf 61030076801067) (lf 61030076801067)) (node (lf 105562444922920) (lf 8560081977201117233194) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 13490069641) (lf 15301959780) (lf 13490069641) (lf 13490069641)) (node (lf 57727112241161) (lf 139650460008506) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214409) (lf 1103509462121775126) (lf 13893214409) (lf 13893214409)) (node (lf 2105581) (lf 7969903241739952013320) (lf 2105581) (lf 2105581))) (node (node (lf 11879587985) (lf 8412634117704157593628) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 13690912844) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 137999849914406) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 8781695095570539806740) (lf 3178785) (lf 3178785))) (node (node (lf 972878685320413320) (lf 6040502312) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559227) (lf 868442) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 138003608223812) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 1071944679626932256) (lf 3342687) (lf 3342687))) (node (node (lf 10805829789) (lf 112156226453556) (lf 10805829789) (lf 10805829789)) (node (lf 1646665) (lf 1130493675819008012) (lf 1646665) (lf 1646665)) (node (lf 110621361574202983892762670) (lf 6125012661583527231496) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 11543863340) (lf 7969885249331675054128) (lf 11543863340) (lf 11543863340)))))) (node (node (node (node (node (lf 548869) (lf 125353654517812) (lf 8560262124484747264048) (lf 548869)) (node (lf 10805813393) (lf 14227767348) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 134702523580428) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 6051252706886319079432) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 352267) (lf 15436177510) (lf 352267) (lf 352267)) (node (lf 10920940892388331929636) (lf 9150503900445091135552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15101173905) (lf 1130494776270176282) (lf 15101173905) (lf 15101173905)) (node (lf 1153058959936815292) (lf 5682263784414951669772) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 26941189365801) (lf 8412724216084984234060) (lf 26941189365801) (lf 26941189365801)) (node (lf 745501) (lf 1130522264866586662) (lf 745501) (lf 745501)) (node (lf 3162407) (lf 7969714098252183502870) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 126450683035688) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1144050653250650202) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798918) (lf 1103500669249847366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457383) (lf 828753601907441700) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 1026926277485690944) (lf 1044943977549987910) (lf 1335431)) (node (lf 11208532131) (lf 1117018059967332404) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906121) (lf 1103473178103300116) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023603) (lf 7305649318299359805448) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 837755296490520604) (lf 112710479093893) (lf 112710479093893)) (node (lf 837764100167843978) (lf 126456722931776) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5704933397) (lf 1130493677161185312) (lf 5704933397) (lf 5704933397)) (node (lf 17248821441) (lf 7453160222693544607756) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981046450943836164) (lf 1035913683316555804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105564995944592) (lf 1144030862041071700) (lf 105564995944592) (lf 105564995944592)) (node (lf 105785658223678075989245982) (lf 1130531061228175402) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 1044936278686892054) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 1008900880973856812) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 9372063008604333998182) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 1103512765085892696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424633) (lf 1044936279626416164) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 14227767307) (lf 999907975236206660) (lf 2483200005)) (node (lf 55528894308389) (lf 918836584605384762) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163810721930) (lf 1103509461987557396) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523800663) (lf 765686707604766728) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 9371720694350722990108) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 9150539933640156676168) (lf 103915728511141) (lf 103915728511141)) (node (lf 103367511405016791359471638) (lf 1103509462792863776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 891813890684928012) (lf 3293449) (lf 3293449))) (node (node (lf 1237139) (lf 426024) (lf 1237139) (lf 1237139)) (node (lf 12416508055) (lf 126450683035734) (lf 12416508055) (lf 12416508055)) (node (lf 15101321377) (lf 1103512762401538096) (lf 15101321377) (lf 15101321377)) (node (lf 3440961) (lf 7305649328194964455450) (lf 3440961) (lf 3440961))) (node (node (lf 846764701413228684) (lf 954857684774584364) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235375299) (lf 1103473177297993736) (lf 15235375299) (lf 15235375299)) (node (lf 108807751456828358694338600) (lf 7305541231908302716936) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 954848891969896476) (lf 1071957877524906022) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1368199) (lf 737291) (lf 1368199) (lf 1368199)) (node (lf 10847144907794660253702) (lf 1008908578226700346) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449862223) (lf 134700241240086) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812360920) (lf 999900281473581064) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214731789) (lf 864776897476165660) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9150611991234194735176) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 1103509463061299236) (lf 15101272277) (lf 15101272277)) (node (lf 3162391) (lf 891813891221798932) (lf 3162391) (lf 3162391))) (node (node (lf 14563844233) (lf 13422362664) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 17046683734) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 134704670638142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 7453250305681208459296) (lf 3244363) (lf 3244363))) (node (node (lf 14966595743) (lf 1144008871808679980) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 1103503963624030216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164155175485482) (lf 6124994647185017716744) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1105960) (lf 7969903260431649685546) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 548875) (lf 1138740) (lf 108863999754302) (lf 548875)) (node (lf 123708011454621) (lf 125351037157428) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 1130514566540247052) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 828750301493461000) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 1144040758518464614) (lf 1400971) (lf 1400971)) (node (lf 58827026571307) (lf 9150539929242110165056) (lf 58827026571307) (lf 58827026571307)) (node (lf 113263389507728) (lf 138001058578458) (lf 113263389507728) (lf 113263389507728)) (node (lf 1720444884563640382) (lf 6272559594774731063308) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 1035913683047989276) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 125358016593996) (lf 35737416605713) (lf 35737416605713)) (node (lf 696397) (lf 1130534359494672422) (lf 696397) (lf 696397)) (node (lf 3309863) (lf 828753600967917590) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 15033172008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 126458870415456) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805726957799) (lf 1103509465343000646) (lf 135805726957799) (lf 135805726957799)) (node (lf 3441003) (lf 8781397866791225835556) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 1144019866924613643) (lf 1044953873154637912) (lf 1597579)) (node (lf 11476983971) (lf 136347495776308) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 1130500273425743892) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 6272640657369000624136) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 1026906483658653724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 1144019866924957760) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704818709) (lf 1103478676466827296) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 8412724220483030745172) (lf 3557187603) (lf 3557187603)) (node (lf 123160269275294) (lf 138000520953904) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473717) (lf 891795194289618966) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 1144008871808237612) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901280) (lf 1103458883646619656) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9076870067985174806694) (lf 1130534363252768862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539321) (lf 828755801064947750) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 1106006) (lf 1044953867785797700) (lf 10000343173)) (node (lf 125905692565667) (lf 954865381355978810) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1130488178931875862) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040055) (lf 828759097586614280) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 1026906483658752028) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 1117002666804428872) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 1130496975964553252) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 6493929535256949604372) (lf 3244301) (lf 3244301))) (node (node (lf 12416376981) (lf 1008908577555300392) (lf 12416376981) (lf 12416376981)) (node (lf 135252279705766) (lf 1026943867054456918) (lf 135252279705766) (lf 135252279705766)) (node (lf 17248821409) (lf 134703463465030) (lf 17248821409) (lf 17248821409)) (node (lf 3195205) (lf 101165405077530) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 1026915279752052780) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 1130500272620437512) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 5903624711100845686792) (lf 136904835899593) (lf 136904835899593)) (node (lf 10470121500) (lf 1044926379994939430) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 40134926016521) (lf 1026943867054456843) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 1103490770423824406) (lf 1958095) (lf 1958095)) (node (lf 9445854496202495295672) (lf 891787497708224520) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3288604689) (lf 7822320292945868685340) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 139651399532616) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930377) (lf 1103478676869480486) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 972858889278619668) (lf 3293463) (lf 3293463))) (node (node (lf 14564139169) (lf 112157300195368) (lf 14564139169) (lf 14564139169)) (node (lf 103916399583387) (lf 15033172058) (lf 103916399583387) (lf 103916399583387)) (node (lf 1603338648727093284) (lf 138004279394366) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178841) (lf 891813892027105312) (lf 3178841) (lf 3178841))) (node (node (lf 999887088878043286) (lf 12482723892) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127007083520195) (lf 1130534357481406472) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999)) (node (lf 136348770959400) (lf 909828291610361904) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910252602) (lf 111063023042628) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 123151745499188) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270279) (lf 1130534357749841932) (lf 14564270279) (lf 14564270279)) (node (lf 1666396739890462770) (lf 7453205256490795139080) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 80999653353768227677749252) (lf 16644104312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 1035933474257289280) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1130512368456482842) (lf 1728595) (lf 1728595)) (node (lf 1153061709118619886) (lf 666609715228344332) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12013723795) (lf 10469720092) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681310224) (lf 1117004865827848268) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332690034775) (lf 138000118300714) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 792716002353086486) (lf 3195179) (lf 3195179))) (node (node (lf 102815008776339) (lf 1144039658134208552) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 1130522267282505802) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309935) (lf 792723698531827748) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 13422362635) (lf 1071984267011932264) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 7527136375461634375738) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 137998641905684) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 747672309497905160) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 7527046286976412385308) (lf 385041) (lf 385041)) (node (lf 1351106279510458380) (lf 918844281186779208) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1098997070630109332) (lf 134700912377888) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293443) (lf 747674508521160716) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 94564040146984) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 9150611997831264501844) (lf 12550824099) (lf 12550824099)) (node (lf 139652943691934) (lf 1130512369932877872) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162431) (lf 7969885235038023893014) (lf 3162431) (lf 3162431))) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1103464381204840456) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 5534653800828964536328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359103) (lf 8560081975002093977638) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 139646433148939) (lf 8560262138778398425162) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1008908577555529786) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480269) (lf 1130493676490096662) (lf 15906480269) (lf 15906480269)) (node (lf 2039929) (lf 7453277314084833198088) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 837755298638151708) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 13422510152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287332425) (lf 138001058660388) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 8559964871516177481748) (lf 3211535) (lf 3211535))) (node (node (lf 14563942551) (lf 900825483422728232) (lf 14563942551) (lf 14563942551)) (node (lf 135251876954262) (lf 1117015860944044118) (lf 135251876954262) (lf 135251876954262)) (node (lf 7181475939) (lf 134705745166440) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7453376403172240179226) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 94565114265644) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 137997836599304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117020816129425608) (lf 666607516205088776) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 94567328481320) (lf 8781695105466144456742) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 9740205152082650513412) (lf 1035953267949748324) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727112241189) (lf 12483117114) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 1130522263792844822) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 7969885227341442498568) (lf 2056429) (lf 2056429))) (node (node (lf 1187981) (lf 918820091662532636) (lf 1187981) (lf 1187981)) (node (lf 11879702699) (lf 116561923440716) (lf 11879702699) (lf 11879702699)) (node (lf 1117015867454554312) (lf 134701314981926) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244315) (lf 8781541973183208931348) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320429716) (lf 1026937269984591912) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1126003273486385306) (lf 126450951569498) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1099005867797004452) (lf 134704670638148) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211615) (lf 972865486348386336) (lf 3211615) (lf 3211615))) (node (node (lf 10625612834976808796176) (lf 109957203165236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035937878814244998) (lf 1130488178260787212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438291535) (lf 8559964864919107715080) (lf 69826438291535) (lf 69826438291535)) (node (lf 1035922481624170540) (lf 891809487940780080) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1335429) (lf 12482723851) (lf 130854232637508) (lf 1335429)) (node (lf 2885984291) (lf 123152416636980) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 1103469879568367636) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007219) (lf 6493992579054663139336) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017453136196747268) (lf 17046683659) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082649251) (lf 12885639232) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916739) (lf 1103509462390210586) (lf 14295916739) (lf 14295916739)) (node (lf 17249067233) (lf 8191020978444014092300) (lf 17249067233) (lf 17249067233))) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 1008922871206690900) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364451407) (lf 1130514568553513002) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391789) (lf 8781442895090918227990) (lf 3391789) (lf 3391789))) (node (node (lf 837755303000948874) (lf 136347495776296) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 175926222913568) (lf 136354743648356) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941383) (lf 1130534361910591562) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391859) (lf 7969786163542802956324) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 1117004867103031372) (lf 972886377069330494) (lf 4630585349)) (node (lf 29140078338083) (lf 105565599039546) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 1130514567077117972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 8191102041038283653128) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 8486276978811053899804) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 954873078205808712) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 1130514567882424352) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 828759097855049740) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044682629126) (lf 1116987273641295912) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387137825643986964) (lf 136353669906516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1585320401457315872) (lf 1103503966308384816) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 8781623039076013375510) (lf 3309887) (lf 3309887))) (node (node (lf 103914654638221) (lf 8265042159511796252716) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 1103469878763061256) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 6272523563778688778248) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539327) (lf 909828290939273254) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 9060565082) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 1035930175722438714) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1103478675795738646) (lf 6375989323) (lf 6375989323)) (node (lf 206716307046488) (lf 101164197117960) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695919) (lf 102265050841116) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 9150593976835685220424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691792317210438565960) (lf 1130512369127571492) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326223) (lf 828753600833699860) (lf 3326223) (lf 3326223))) (node (node (lf 10805747849) (lf 12885426216) (lf 10805747849) (lf 10805747849)) (node (lf 16711688377) (lf 15435874390) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 16844881982) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 828753601639006240) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 9150611975841031946284) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1130512367248523272) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 8559955857719852957704) (lf 61030076604459) (lf 61030076604459)) (node (lf 9060401192) (lf 891813892698193962) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 900799099506311300) (lf 1117018061242564708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 109964048269376) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101190349) (lf 1130531059885998102) (lf 15101190349) (lf 15101190349)) (node (lf 2105533) (lf 8191327221019652587528) (lf 2105533) (lf 2105533))) (node (node (lf 1319057) (lf 112160655638556) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 1008918473160212556) (lf 16040452267) (lf 16040452267)) (node (lf 12765570287405265141786) (lf 1103490771497566246) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 693636810550755350) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 123151745466408) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 136347495776346) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616135) (lf 134705744511044) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490145) (lf 7969885240535582031904) (lf 3490145) (lf 3490145))) (node (node (lf 106113677910173) (lf 1008918473160097844) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964805) (lf 1130494775330652172) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452495) (lf 828747002958528520) (lf 140203773452495) (lf 140203773452495)) (node (lf 1144008872681259052) (lf 8191246178216592326704) (lf 1144008872681259052) (lf 1144008872681259052)))))))
set_option maxRecDepth 524288 in
private def p37412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc4da89e7071626ea905c62d0c420d5a904c36b0d7b0e6c35e8732a40f0a6438c87a10e1648168ba92038afa180a900c6470a361a428ffc32b067547f68d98d64a3f735942308d70a3f3023433982a7054a00c406d90d6a3ef472462751f5851a0e9489191a9180a0ac4669425d83d209728f8c08d0ce647c28f9c08d0ce600e401d8c09186e47c608781b7033d44ee079913a8f6f1ee43db90ce8dc71b8c3d986c0a3df32242ef8c9894b329645de51ed88de18228f5c67108f618228f4c46f01c146f6231845f2379479e13f8ccca31703c48c551e58ce218228f1c22704a5439606480cf21c947868f091e317e606945fb51e3835e069c60e51e19842320c0d58bf8a3bf033430451dd8ce247628edc6710c09476606e8608a3af116c30451d5997e074463951b7865646da8d6d1ad189e073c62951c9827a04240828c1c8bef017c36d870d018617dc13447158f621c528d4d1c9235230028e9cd1f216a3472894c05f05d244a28e8c4452366112c01c8098a39f1e8438551cd827a31728e5c0ed01d22ec25e2c27304f22f128e4c2b3055e333a8e3c701238b1e8436151c397c642d45ef51a780be09e48d351c180ba04f28dfc5df1a0546f668190b51a0146ee02e8145818645240a251b98ce2130c29b8d08a36f0cec861836aa36b16042c28d90a367024485a844508aa30328d8c0ef01da2f028d7c33b219a196a8d6c1d103ae320a8d5c4bf169146a61568bfca34f00ec03851a58e560cea8d1cd030b0a36128d0c7b30d9943ae8758312a33f43ec5ff519d990e32642c290b5192d466e07b919980aa02aa358c0c30db21ac43858266a32f1ecc38b5195841e0ed28c9c05f22e9464623b916ea31f073c0d380c30132463636a87b10d95462e045804d0155462633c8153230f05340e251858cf2013402781c8a1f711a487d46bb88c211946c246b98ebe030c35d86de8d571c1c38786ab0d721afc3ae9142a3071ac48c0c6d9018545fe06186d50db21aac35886bf0eb2450e8a18074a2fb1e843ac517b8e1e1dec3ae517980be0184680517784360aa28bac22104c943ee04590faa2e734dc8b8c3bd09860fb28b7c6710a6d45b601882a8a2d7448c658516988c211948b3cd39216a34da8b2c5df077a13f421f425d811a09728b1d0b51b194586375813ca2bf19c4233907d1a45457664b90b51931456e4ce829112a5456603880030279455e0289094a2ab02448a9c46901c145468a480c2a29f1ad4061514d8f421baa8a5c67115662aac2f88aa6a2931bac3d086d88d6b1ad436d5147883616928a2c0c30dba0c54393c6b90e4d450e00383e6a283177c639513f810a021c644513d80aa094a89dc08b037a439289cc7b10dcd44de12389aaa26b017401e80eb226701c4874c0c321d21afa898c4c302891be63ca86f8a25f19cc11782a8a25b087c04384551b06367c02583bb002d44ae1cb81f6a253030c36c86b10e1643ca35ac6b50dda04f2893c0c30db21ac43858262a207440c383512583ae04f2891c1b5222144863d88706a23f1ecc37a511d84520aa288dc4730a6d1d563d88754a2331ecc36b51178df21e543b451158dfa07e2889c1f7018643a437e51118ce6443e046819ca1cf439c0d3808b182d4436064831ca2171aac35f8070a2131bb43ca870ca20f04f403891058dce440e3d886bea2031bfc87fc7b30dc543f62258438a1f71154222509f8122427a87cc6b90e1d43de3dd878d8f6a1e32877c70f01861ae436e425d8ce643ba12ac255003e097287ac08d21dd43ce1108262a1e314dc6d750ef822a0682876c31121d7030c39190e98f621b52873c1a3034a069c6268c1721cb014c05550e388c6117c870cd95216a367a86fc6770c52186c0288578a1bb419432c50db804200d412950d98cee18a430d8572896718ac30d84b2a1af19cc86ac08d0341434e23b8536a0cf18fc83350d18c7612ca861d0c30e6508ce11882330c69433e31f8690a183430439950cd8f4a432e3da872aa193193c31b86a506b619aa863c22b006d1af635e8742a18b1edc861c7b90e5143063dc87a28edb1ee43b650bf8ce60dd41bb8337054542f63d4872ca1770e14343449585fa0a8a245c48b019a125285cc639096542de34e866888830efc22050b5812211c41df8448a1670c4c38387b10e450de6339837f06f142c606480cd0a5d42be0f6852e8e6f1ec439b459d80d218d42ce83faa15b19c435090ab87061a1a854c06907e5429e3ad90a58f2a1bb2851c3f50b17162c2ca8634845b034c06c8036845708ac1168634a14301a423883f2a13f11cc224509d80d2199c32683faa13711b484cc1e70a5d19be352866ea12f1934336509580c6109403f50938c6e192c33550918a8e423e2368492a11b19c43398a7aa117018c07c807ea11303f4843c3a50649421617d860a888302442388440a107153c34350818a8a1a1a83fc46d092603242994a5997c613f45f445318ce62962296c53101ba14b283ac46b20e941f60f3854720f711b4299507980c611ac20d83f4a0ef11ac20d83f2a0eb106c2495073870e1a1a838c22f054141be32d906d8ad641ae3d287838f6a1e0a834c5ed0d0d1226240848901c1419e32d868f20cb1e8c831c7b90f6d418608e819aa0bf417c59884cf16a9417e26984d9164541762e184dd0cbd416e24f84a1006d) (ReplayFast.packedGroup 6 0x4472612cc251945239e11488e6984b0d946944bab889234e23a8c7a10ea12e7611482da955f0bdc676475f8e821d7a556c08b0ce60afc1524aa385f61822536d18d0185284602a82c10452094a4f8c6d7018527b668983651a5d26a6047873291cf19cc04782bd054d1cd68e381f68e5b015c8f1472b86ca062a394c05b01ca025c0398713a38a1b3a373c10902791af61b282928d2318246a4436381b6239a143c0870525067618a828713da06744dd90d904b1067618a86910e5206741b18a6d0ce616c45a987a50f6a1cac51691ff14ed0d8e12e808d0cf218b4310867703c6448c4d48350850f067418a808d050e078c86b912300621cd2143c691062a097462b819d0e5202344ce805b00d619e431686210cee29b4653863f01d607441ab825f0e660b7416b91f1060a05d461284c90076041432e813d0f561b9c3cd87b10e261afc14385c300e506763948691062a267450886bd0e5a48cc1ac91f9199e097431686210ce60d5c66c920d033a334c142830d16a628f44f887a506c628c63da91a4833b023433c867305f20c7406480f5033a28be86b810f03951cb618a825d0d2228448fc808d0c5a188433981e3033a448c104820706ae336490691a90e5a334a35eca110d22335c18a8a6d011a19cc0f1819d0e5226741ae8209155a29e435e8a2e94230c544dd825313db09743168621044e0d5a4f3c30d073d26ee04686790ce6007402b8055033e06840f181ca8f4f0c345554729862a1ca40f191230ce21a4412e808d0c5a18843d389e706a219e431686210cee26a61ab873305b61ea607e83a50e351e9e0f190d7003a00c4891825d0c5a188415591f904a646a466980fd06a20d5c1ac872d85f20c72348c315011a2674338823b0d221ca40f190d7224600c439a8a310486279a348c691133a0a0c13f83150ce62d4c3d387a90e8e26a4396923306b227b44f889b587160e6a4d4c99d05061a445a987a70f521d1c13f823b062a097404681f103c648c486b912300621cd48fc89a904860e7c4f891f5074a344a4d4c315011a08ec0f1912321ae00c439a8673133a097491889a9136a1af41ac89ba8d23267413f823b062a097404686710ce629b40f881e321ae448c01892310d22090c39a89e7136a279435e835b13751cd633c86770ce60b7c16e82f705511a463388673146228bc4f68a1106b627c41cf838b0e8a1d243da874b0e6a1efc1b586110d2129b618a8a6d24660d745174a6d8e520c54919835d06b226743398aad14f21af61c586bc8e5b2674141831524661ca45a987a70f521d1c123827f04760d6430d86290cee19cc396839b071615e453647338ce648aa396c61b0c5219dc2bc8aa28e530c54035923306ba0d6412e899d0ce219cc53d8aaf14622eac1958b9d0e520cf419d812104fe0a0c0ba839f09921d2432f874b0f5d1ca65ce899d062a01ac91986710ce629ec1ac8aaf14620d745d586bd0656097433c86770e621ca4396874b0f721ea43d787330e8e0db41cf828d060a0a14186865f241a132416d91f102e92e764ce8315246619c43398a7b06b22abc518835d17561af412e862d0c420d5c12f832b0c3618a433b8399246a0cec397879b0e260a1c2d885bf0ae62e7291ac99d062a01ac91986710ce629ec1ac8aaf14620d745d586bd04ba18b43108357065619e433b823b0506090c90692350f721ccc1b6828d05ae0b7407a871aa46b1ca43d1833d0cbe048426481748d7b0cac8db836b04fe1af2919c25d246318b43108350a45f182466452098f7630763da87349533016c07581d103ee04f4545d14d0e01239e0648324862b0c5460e88e702c2323a473c315183a239c9048bbc91cf267418a8c1d1516320c645828504f2323c6508c8706b205a40a78c4f1922239c1cc8a98a413059464751c98ce214b42408536943319d450c4a8b951618b431091c906b20d428e4ca8b062a488460e512f81fa0c92545c315183a18b431081010e360d3c0a7920a925b03d4164831c91cf019c64d84bf0982327464b847711a3165c25ac41907f10c560908c8f06b20c540aa816b02de313c5de8c9b00ba00ec648920b03ba472437387b10d7e12d464580fd0e370be419244b581da01cc2068c92862b320c18a81d319210c5618a8c8b0cf204840e28c8f06b212d48f09199190a03d40458c9111a20d1c17c8c4f225e0c7402e91c9191244fc15586ed05da087c3ca871a91a3323c4ce8c87241609d40ac8bbc8e371c6c14a44b58ce219cc46888e7125a2374195838b24110c5633c8121038a320c6478359062a48bc47343159906048464783590c3618ac18a84b5151648be1cc8c90a35b32148ab8ca095172a2c4f843158242478464180ef191e26740ae8171189e46b45de805d239209fc13c86e7190a321c3d88055044e1c8c648825305ce0e6415583149517048c5455199811603d41649198a45b48643a3522b845e0bf415452298806324a913c5390a591ade38e80170ef61ada912c79b0e25488e00e804d0396067a910c6790cea053c0a583aea43f1824640521d84e633625a9c63f0cb5286629e84bf0a2a15445a947758f6a1dd2508ca190a3a284290dc419091d48663d487a6a42f1b74061521599220974634521386560cf2908c4491ac9483e1548d169b5b19cc8468a6114f2299c5368a710a3216cc6d6520d8ce2)) (q (ReplayFast.packedGroup 6 0x71c5ff81a7123549ce233912b039a016c04280c30db21e843ac926b24da1b6c3ca87790c5218841ef85af24e633e4681853b8d1613f429d8522a4e7119c0e6805b010a030c36c87a10e161b543d886cb01b6033c339858524e20aa41528aad11ce086c155826504ea41745fe52718ce2345c68f868b09fa2dea936c0dd01b6033c02d86730856112401a83b705523464676926923a549ae233912b039a016c04280c30db61e5439e86d90f421c2c3ac86d70f661d9437a86d50f621b2c4dd81e501ba033c0d490b5088a112422583b721f649ac937926d181a069c8e8526f810a33f45ff803f034e0262936c08500b616148ba83e700da100c8c78c0aa4d7016c6558cbd197249a62c292388353021423381cd18ca498c6b284fd0bbe06a421f52638d16487e1b2839498cb19cc6328cb4a31b177c530512b93760794933810b01b619cc07580ed01ca320c65a8cc5199232c45fc8aad21f632b4632ccbf06ca177c27e8a609377499c4dd810b039a036c067805b0ce6313c62d8c7b010a498c8958c6518ba0aa401a822918ae09d49178c8105e6487c87780ed01ca4634630521f81ba03542be858507f631c2877d0ef04c931964dd80dd01b619c490f89bb18b60bac9338c7b2256042c627867118ca31cc27e85df17021a2c63441a9802606a40c64c65a4c6042c6278085039a0374067805b216a112463883b70b0a31b401f840307ce1d5c3ac87b30f421ab436c80170186041c0758c1b18a6058463252678c5a1884932c1ed06ad498e06d80cf0ce6086c11082a918b948c623084652461498606d8608a4bf177c68b525d85e6016c07680c30daa1ec43918316a4b7079c65a525987ea0ff403a479f8f6a1e7c30b525785560a4a92acc9d03ce320a929c54d24a3105c249524780b609d401e8070a46f0d941c7522f81ba036c8f2522ba38a1c92913c109010a45840c5520f81b6033c339821b0442483a8f9c1f10276042c0f786711abe10346b485410a59458633886f50f661bfc88ed22703f1417601c905ca23303ac13c82e5220d41760d3809698ff34a44738cea970f18346a449bb8276482a085c62d0c4209741ab80dd01b619c44d492511376491c08549bb810e020c0448c01051f43ec68f410b935231fc0f181cd00b60a3c68b8cad01d626ec06186d902161e840019160937726a406e80db0ce20bd43048d28821731fc0f189a9195a03ac68b9251039a032406d80cf00b619cc36a86d90f621e8436586fd0dd604f488e8103072e0e640cf8d1303460c7408582ab012d0a3e4dd8c7f039a016c147800323e604f41769150851f26ec9288c7f039a037406d80d5019e016c339828f033e00c40198103089204f437687950db61d6c06182ed05de09c46b28d710afa168c8b88d62937703944dd428f83c601ac1479237051e28740d1925118fe05fc0ce81e3039a016c06186d50db21b6c08587b10f421e5492986fd0dd61cf41578291028632c469781f90a360e5250ec2ed05c634ba147c1a324a2073406e80db00b619c414789bb0216030c17682ef0c1235c2085cc7f03c609740e6805b0c5a188433886d50db21b6c3d887a10f2a1afc37e86eb00e201cc09e8143020a042c88c922b03f2146c1a8835d143a2e1c19e90cd20b944665fc91f1184126ee0bf819d03c6037406d867101d62fe487d922f197d0a3e0d189a902fe06740f181cd00b6024c072925305560a3c15880c30daa1ec437e9119044e26ec129525381ca494463f81cd01ba035402d80970e521b3c36683fd0f421ecc37586d70286030c26182ed05de358c6b885a307f149464d48c7f03c607ac0e680c901b6033c02d86731ad6331469180eb010e0bb492880c30daa1b643d887a10d961bf4375911d027a0e5c1cc8103000604146a0819f188a0c740d191f10556025c609525183d6037406d8671249e366485a8d8d08ca18246d7524f81ba036c338845d08c236346d7924d8b461832925c5df1b3130a601c803b17fe47c4614524980b600fc2078072a48f119c30490e2a48b0bd4694522f8bbe48ba921c399062d49062618a5a9b23168c91d8cdf0506364291cc40307cd31fe12e81eb18f644ac634923918b626a462e82ed03c6314c07581cd00b6021c06186db0f2a1cf436c87a10eb21b543d886bf248231fc640868b07260e6491f8c60a28715f41384c7f81ba036c02d86710c1a168c91d857d18e231fc2049142a48309740f58c7b225631a491c8c5b1352317417681e318a603ac0e6805b010e030c36d87950e7a49046308399050a0e4c63f868b24763202920c25d03d631ec8958c692472316c4d48c5d05da078c62980eb039a016c04380c30db61e5439e80dd01b619c490f923f839a032406d868b072648f61cb8324a477037406d86710b26183291cc25d0c5a188412f8356a46f03ac8d88cb0a20f016c8ac877b0e1e098c0088005220d456602d86c70dde456291ac46721c548c665f90b5197948ae38186ed039a033c02d8673027a050c0818517033e068c0fc520d8d160e4a8fac7950e79478e65688e7194d44760e680cf00b619cc09e81f7020644728d2c39705560c728c6caad17e944ae22f846318e642d4638511d8346067a88cc1cd0192036c33c867705ba329c895831ca1b31b9c8a686f699a7005c06191190d591c763bd871c999f19cc6698d13011e) (q (ReplayFast.packedGroup 6 0x328c6948daf21f635c40f381ed182e0d946648c81034e489a5c3c4491a3d1a4692d8d6a83130624697818901ba036c3388b8722d21a425c3c82f13520624689810b19160d9406e80db0ce62e1c69b90b51a722eac6a485df24e92eae338924c886f0bb41b28013002a064421b8298970f042c41789a9227e062468982ed039a016c06186d90f421d6406e80cf22fe35142048b8707ce0edc1de8baa970f037406d86710afa15fc5c3517f8db61e5439e86d90f421bac0858189191620bc0e6805b247635248bf8d4103da1b9c630517f9352344c1769262a1c71a2c1ca4c2589861a2c52d418981ba036c338860903112906142840912a3016c8bf41898312042c41789a9227e073402d925924ba254441789a924b20624085913f039a016c33c86710cea19cc61292290186438c36c8c83195a0ec43d08365148228f43ac85df24f548a62309230a1c7079c0c4882f135249644a88c25021644fc0e6805b01861b6c3ca873d21c61a2c92a92371a45438e085882f135244fc92c81cd00b6030c36d87950e7a25441c94c25821620bc4d4913f039a016c6648c2503ce36bc871908d81861b6c3ca873d071d254641789a924b20624085913f039a0374067805b24e625446518cc9184a07940f38c811b5e042487180c30dae1b643d987a10dea1d640c884fd1b3e42d42248d95076e130c1f284031b05254602d810b105e06244d4925924e644fc0e680dd019e254484685df2462030c36c87a10eb249ec93e8c8324aa32640f290b50892313c64b83b7098648a41f2527ba4620374067805b0d1617c466781e7197e42d42248cbd076e0f9c2018cb8999f0374067805b1b3242d42248d8d076e333a918d23108ce49ea93ec365021620bc4d4913f039a016c93bc0c322bf1b6c3ca873d0729423689f81cd195a32248af81e503ce030c62e8d230dae1b6436d81090f661e843ca86f50dd61de45c0913123a52e06345810909fa0634286852292a344fc0e68671062a2544656915f03ca079c62e8d23021246ec34584c3170213f48e94951839a0d94846868b24ee254438b87b30dae030c918927b88ca079c8b15279a16a36624a8c673052e0c344a852778ce649d627d8a60a4e726a489f81cd24bb496c65a8c911ae2345c6b581e523c631a406181090dae1ecc37a876523fa177c27e818d2423144c21e51fd839a478c6b290b51ac6456e26191baa28b20bc4d48d17021644fc06e80cf00b600f410f8017052a0edc2ef9210831319d433c81f1105e037433880db0c120ec44d4810b0ce645148ad8ab3153e28fc55582911a52322468b868b0312061469181ed153231728adc9a90ce60e64186915b1a2d451641789a901ba19c406d860924b219d433c81f10762042c0e6805b0cee45141cc91fd1922024c0d381c705b6230a8a2d13f0ce219cc8a28ab3147e2aac2fa8c251ae147f606e83991ae24974230846523f949761cc810b192220bc4d4913f039a016c06186d924ba1e8463486eb0dcd1aee35d8d9508ba367a936cd6b03da31a2935c6d50185499e87d8d6493630e641b289b0a4bb0d1c6a55259943a0b9c68b482f81ba036c3388609105d457622f846322b948e66a285911a6d478e22f84631aca44ae85a8d62905f20bc4ddc9bb05e60bd467c49bb9a1e0bc46b8482fa25626ec0f292670216073406d80cf00b619cc4178d0f194633246b88daf21c6021406186d50f621afc8f18d29055208a49238ceaa3c7042c6518085039a016c87180c30dae1ecc38b86f501ba0324067836504420a4c15590e70316063c00184fd1b3e1114225918f17fb43ec60b482fa256499c085882f1a1235ac64e8bfd1a460d948f1846108ca458e8b18d98a3c72ff469182210216327404281cd01ba033c02d80c30dae1b643d987a10e2e1d6414c85df1b3242d42248d8d076e1614667d2391af92ff60858c9d010a073406e80db01aa033c02d8673055200d410d8229089233946cc8275007a118487780c30afa161436a8d8d0f624172417d12b137607940e6805b0cf219c433a846717fa0ec48f1882f010a030c36c87a10eb249b46678cab19f2340c678868b24b1449e1cc8aa0999f036c92e912704f209d4667525d8cea19e40f283b101b6033c33886730436087490782a9199e1a2c6568d1f24b30e6427e8aa0a24f119c0e6805b010a449a417c6750cf226ec0f283b108ce042c0e68671190e32446418c8b0d1609e41cc882f24b9478e4dd81e517fa119c08581cd010e49ac6438c911906322c13c839924b92ff6233912b0216073406e80cf00b62ff40ce8c8723c644fc64491ef0186177c85a84490db2467464b83b70f42324c3ac9238a3c7042c0e680dd01b60354067805b0ce60aa455688e7006a086c5fb8c85010600e413a80c321de1b542be85850f62325c82ec6bf24b12ff6233912b137607940e6805b010a030c36a87b10d7e49ac5fe8cab248e478a5fec4672256073402d808501861b643d0875924d649b436d87950ef21b543d886bf0d9626ec0f2810b01b6033c339927324ea49dc3458bfd09fa347c1528aad055641746075277810a036c06786731a2e0a9455682ab20ba30225fed12b137607940e680dd0192148c29c853d17fa34749288d2097fb042c06d86790ce22ab447381c71236069c9238bfca4eb19e43388cf91a0633b434584fd155a) (ReplayFast.packedGroup 6 0x37406d805b052e07940f391651b2231b4622836501861b5c36d87b30f2a1bd439e922f07e642d460d85070212062a60dcc7b09fa31ca535cdaf09fa43821f9c9a918da0d946ca90e31b190a5e0c0882f039a037406d8a6b03da0a5c6c88c1b21ca1cac85a8bab23f60d9488e922707e54476640846118e51cae0f68181021620bc4d4913f039a32f48b0872aa1cb26a468e8bab18ad36466c882ed05de358c5d58d709b2326a468b8d1d1756333a60dc29714d607b40c0810b105e26a489f81cd01ba036c02d80c30dae1ecc37a87170e5642d45d58a4b1836062c0088109053245046404c1b94d60a5c52586d50f621bf40e6867106ca447465a4a4b8db21e8437592448e5731c468e8d6302121caa14bcc1b245e0a5c1f9d22919910a5e41789a90302315c0608183030a068c0c4810b227e037406480d500b606940d3829708c246cc61f8c0f1b0a46648728ce1055600f410f82930e321e8435786c3002e01cc1db83fd07e50a5e0d380c10306061433990e121ce305c21a842d05560b24525829719d644b438c87a10d5d315e8e984611a51306e53581ed105e26a46c88c1b187b333c9414c1b94d607b46c88185034606040c4810b105e26a489f81cd0192033c02d80c30dae1b643d987a10dea1c5c3b286eb226a303485a8c1b1992496c65f84370bbe10ec14b844b012a0aac0588bf8983706140d181ed0312042c41789a9227e073402d81a5034e1b9c60d8bf52332315a606c1a3197a06940d38c3d181a4664872923d19bd44d6085882f135244fc0e6805b01861b643d086eb248136460d181810312042c41789a9227e073406e80db0ce218345d58cbd18e234746b181a705da30348cc8d91226a337a535c10b14d607ba8bfc1a7236529ae4178181188a26a4636810b227e073402d916506ca0bb40618a6b0dae1ecc37a8717245e062c008829305320aac8bf8d8d1b5e42d4925517f821620bc4d4913f039a016c06186db0f2a1cf40c081890192036c27e90e10d1649cc1c84c4581ba036c8f292351b1a493c93c4a6b834620bc4d4818118da45941768365021644fc0e6805b01861b5c36d87b30f2a1c5c39e922f14d636346d78cc5216a06940d38d99188a304c2ef90e505560a5a535d16505da0d9427e90e10d160e445358cbd216a3192535c6710cea19cc0d281f514d615440ae8151186545966b18d6b216a451627e8d6498db474c27e8d228303042c41789a9227e073402d922f22fe06046518c8924fa0bbc061453b8bbe35920c0c1810ce6298c0c091650a7607348a28c6d24b6489c6344c6d98da459494051fd821231728a2cc6d03064512636d1650a7648bc41789a903e21a4468b8d7123fa31a42618d650bbe13f45a44181830214ec8bf922f021620bc4d4913f039a016c636928522ca14ec085882f135244fc0e686d70f661bd40c6810918d131b60c0853b22fe48bc085882f135244fc0e6805b18da4a1606192839a2e0bbc6b85281821607ba93fc4031a3131b629d81cd0ce21b543d886fd18da447492d4c6d8db21e8437581cd00b61b9c8b2917f105e037406d80d5019e31ec27e8c730892450c63651658a7645fc917810b105e26a489f81cd00b604ec9368d171ae20bbc06186d70f661d948fe91651ac947f6085882f135244fc8bf81cd00b614ec9178d711a2e0bbc06180dd01b6035406784492286357a0c0c53b245e042c41789a9227e06140c0914503e207943488c691a2e35c426182ef1692177c8fe5145834614ec8bf922f0312042c41789a9227e073402d8d171ae232d417781a5034e030c61b8c090dae466487287b319b20aac3568717228949f68bf922f105e042c06e80db01aa033c92e84492286324a93dc44b0889495e65681a51855315e62e8bf518ae439491ec21f24ad48c602d813e9817043409c453b821620bc4d4913f22fe073402d922f199e030c36d87950ef21b643d086eb1816497491e8d291a3e48c465692450a76348a91ed22f181649741b2810b105e26a489f917f039a016c66780c30db61e5439e81890192036c4d48ccf247a0e3a93ac0c901b60c828d2c05b01861b6c3ca873d0db21e843ac86d70f661c5c20183b907ce15f4138821b052646941c75273872e0c72931c6710ce6299452d84fd098631ca92ec82f1352042c92ac19d249b47bc651443f8bbe10fa922c10b105e26a464481cd00b607b4920c6e718b948ee338868b09fa246a918c1cd03ca079c62e8d2309861a2c27e8526999f0bb49224c0ba2fe48bc085882f135244fc0e680dd01b60354067805b0856111422490fb0896302c6948d1905ea450c0614c0b806a45fc917810b105e26a489f81cd01b6035402d82ed0186333c8a18d831926302c3458365007248c48c781e5197148c63388673248231b28a1c6d90f421d641db803500b6100c8a183e6999f042c41789a9227e45fc0e6805b05da030c36c87a10eb2036c06a923103ce450c6675231821620bc4d4913f22fe073402d82ed01861b543d886bf247648c465c523b85da45fc085882f135244fc02d923b03da32746be924d182548ee176917f021620bc4d4913f00b648ec6368bf5189e493601f918ea477042c41789a9227e45fc0e6805b05da030c36c87a10dd61b543d886bf0dce48de6499231807e100c039517fa45e0f7c41789a90216073423284630d76)))) (q (q (ReplayFast.packedGroup 6 0x339485a872b1b1a348c6be803f080643ec60980e514b60b8417d83011a823424157822104f20a4c03a91c50e3133966538023010a016c3388d9908de2e1c17082fb06020bfc6a08d091ad6348c076822104f207646728435240d3396237805b0ce2315a520c0ed08ba2902653cb8705fe0c0417d82e101be034427e81db004602146c890b521f611241db8ca7180a016c33886030afa34cc6808ce51a6d34ce02d8463230633f2602c0ed01ca301267ec05b0eb21c2c1f3840319fa34cc110827904c9329e27e81db010a016c1478d1323a633b468c80e50072118c13c8ca69b230bfc18082fb05c2037c02d8d1f1a72340c0768ce584f2088433886730c0615f4877851f14f9329e20181818302030a632c40312a1315e90190ee905f19cc04782a9004e20ba533cd391a3e19e433a86770ce603fc07b8cbf0762303c16d82af136120be33c86770ce6023c15282a901c208a4417453b800601ca011ca67030a061c042805b004614ec17082fb05fe292c68b91e31a5e039401c82af14da025a5c3c46f23c929e601480e08a77296c8a2802389fa19cc1b2853b004e008c01480d701b20aa45c34a679ad619c41b28d2305fe47b252dc47523c914ee27e867106ca14ec63682ff0e5636142358608905f03dc16f472b8ce6023c17f82a9006a11d4224453b86ca13f40c28187010a042c02d84630a7603fc23782971a3e0a3c048844501ca00e4070844b01320b84536453b88c613f4042805b0ce211bc14b8d1f195a0a3c048844501d600e4225918f0a630b84304429788de062633882ff0c11060636c91c500e9042e33880db01ba042c0c080e503122fdc87d860924b906260c080e501ba036c339829703ce06248d9853123ca1cac29d8d6b1b3236bc1b2918c8a771cac298818101ca03740c491b30ce219cc4178a6114ca296c345853a94b719c42988673105e299406d80dd23ca0a5c0f28c8114aa12fc28d8da90a9a2972417c72b01b603740c0818923ca14c407291b3052e07941b28c691ae235942ef882f235635a2417c29701ba0624395836518ae358a395c0db01ba20bc0c491e50a620a5c0f381e5135203543388d171a3a31746918d290d162d3425f8d21082e2b6c1fc85971a32103c69345318302039406e818923660a5c0f381e5105e26a406d86710ce64594636872b06ca479453585311b321a2c5338d97097e296a533c189052e03740c080e5236614c462b8d848a63062414b81e701b6037441791e514d626a4636916506ca079431686210ce613f42ef8d8d18ca368c298820514ce134c1a8835d14f1319606e8c578192494a5c0c54d0925062614b81e703ca0604072882f135219c4339922f0312306c612836514c229545328c450bbe1a2c4968b8118f531166d784c3190130966b58c691ae2302426190fb0a762d2260dc6711a2e31746918d2909861a2c5a64189a45e0a5c0f381e503020394076882f13520a3c3958a4b06ca2e0449684fd031235025c0cbfd17022fd687d8c12970319c43398c24925b367c6cc868b24c5062641789a90302039414b81e7051e292c1b281e50e56042491780b7021644fc06d83bd09fa36bc60985df031233948cc81ff1259292e6b58c0909fa499a395cc1b21f62fd2147cd23180213f414746b78986295214bc18101d603945fc90fb197e0a5c1dd8cb8852f060407580e517f243ec65f882f135232b49178cc90bbe03b465880b7021644fc65a8c6506ca33140f68c53021206246538227059244f20c4c05b007a087c35b8298830320bc08580dd01b606040c48c97216a2eac92e41898302042c41789a9227e073406e80db00b60a5c0c481e503ce364462280c30dae1b6c3d987950dea1c5c3b2877914962eac395818d18ae47f2395ca4b216a2e043959161021206441b28d650bbe4842395cc810e5635c25c0cd1723a631746918b811a51292e6388d1d1ac61cae08483650321062614b8181021620bc4d4913f039a037406d805b0ce219cc89681ed1b2248bc0c4872b216a292c62b86f50f661b5c061911d23f60d945328a61244e17d46644c57831a063c084836518d1292e06d80dd105e06046c8810b135244fc0e6805b18ae292c0614189a45e44b40f682970302042c41789a9227e073406e805b226a062460690b5223a47ec084836521b20642606ccbd22fe1aea0c4d135245e036c06e882f030244b46c881ed052e062408589a9227e0734064805b01861b5436b87b10f661afc37a87170eca439460690b522c204240c88365196a35948f9843f2443001c039516198d231cc21b843e981b358c1b28c0ca26b48bc06d80dd105e06048968d9103da26a462b9134a25b20bc89680db01ba06046c8512da45e20bc0c48181188a0a5c08589a9227e073402d80c30db61e543bc86d70f661d9438b86f5227e073406e80c903de44b40c7818d002645041b28d631ae242d421f8d64a2831b6c3ca87790dae1ecc3b28d171a3a474c6568d231a5210e4345844b0a4614e429e8d21082e1232896c1cd0192033c0d190e321ca44b46b18cb5216a06940d38d65186e30242ef8053087a112c056512d8ce219cc1b28c0d14ca298485a90e78d16492a872ccc91ae2439c1b282ab0322004414950e38ce2345c65692571a4634a4345852303ea488455043f38dbe030a14bc181021620bc4d4913f039a) (ReplayFast.packedGroup 6 0x41f45c38cbf05f60c0469c8d0304f20e6403c91c703f5296e3388a5a9a67016c2be90ef04f209f491c4d19880e15046cb4cfd819a037c1904a5b86021822471c09108e619c40858533088a10ac0bf86790cea474c68c8465080634a487d8a5b20fa120c60081c705f632b41d881a71a260e644714ce5821645ba011cc6d004532ae085867121a6340263fc05b0b0a09d48774c6d821619c4632c46d0a6d2ff623685410a652fd636a87b10d7e34a404787331a1e491c63f4a7588ba0a5c68f418385ce0bc4678409d8ce2042c23d85368047008c04e818314ea35ac556cbf5010a07641b28aac97eb03945fa4aad9b5e0bbc55690b51b1a11945fe86710ce629f42f88a7697fb016c06186d90f421d641f383b91af929d6011809d1b5e060c85a8d8d08ca02440428d230e663424179858517fa35ac0ec8a7497fb0274691818301da44a417b8d4094eb02443998d09155a42d46c68a7512a209e46a04aada16a36342018d7c94eb042c17b828e8307008c04e8daf1b32060c07680e51a82304c6b584311a46292e2ef83650ce629da411cd091b5e18a431086731b1a16bc25ac58514e110c617b8aac830702746cc8d6b004602746d78461010a016c0ec82f501861b5c3d986f50e2e060c4d48d230bbe0d9428382990022062a0c1c023013a36bc230808503b2016c17a80c30dae1ecc38b8d090306348c2ef836504420a620c1c09d1a12008c6d78461010a076402d82f50186060c6a08279011e0bd406186d90f421c2c33990eb05560a9c10d82628307023c36b87b30d5a1b543d886cb013a021402d867305ee2ab415282a918260aac10d80390f2e025c2188183002d027601184b5013a29d44118c6d013a008c25a8a75104635c41778091246a076c042805b01861b543d886cb17fa34bc6328a4a94f30abc53c4bfd896a29d408582f9051d208e0ed808506ca208c17c913510460be45fe48239046042c048806701c6454a411c82317fb339491a82ed00b6030c36a87b10d9635240488bfd18cb0abc2348a79a4f61e5a53ac09d096a008c53c8a7518ca31b60728a4a98cb008c25a809d14f229d404880df08920edc170923503b6021402d80c30db21e843ac80231ae2016c8b28cf924d2357a53ac09101be11241db82e10c4242d431485af246a076c042805b0ce219cc1b28c65018603948d98bfd0d1629d42c2919e98cb0b840ed86710ce634cc36d87950e7a1b643d08759246a016c6ca8d83072a100c28e83e494f312d40858a79051e44d253cc09d004629e46b882ef096a42d4048923503b60214085805b01861b5436c87b10f421b2c6328c6d21f611a42228449089600a41db80e119fa03fc2c2926f195531b66b88d011b4634da632c82309690a3e048828e94f3008c25a809d03b60214338867306ca34cc53c80e517f929e617690b5246a016c06186d50f621afc89688238122042c147c469020229e4224409d813a0a3c4d48d16851f008c04e8d71246a076c042828f10460b8417b916519f234bc2c280ed04f231946af4823851e12d4048867321b10a3e68b809d896a0244011923503b6021402d86790cee208c06f82e1088a1124225803500420edc04e89a905f231b468c8d13007e100c076828f0186024c36a82db0f621b2c3a6809b07b246a436ec56504ad027625a80911046037c224803505c219cc36e82f7054e027489ad0fb180902761558023096a42d491a81db010a016c338867301861b543d886bf225a1a2c87d8a7d010a016c06186d50f621b2c04884450896061404e91d117fe1614533512d80b6343c6ca8d491b0609e401f840300e91b760118d290dba03941474823896a0244011923503b6021402d91291046019c4d48c6d199e030c2348d1922861122894c091021619cc07180e5051e0aa401391529047008c4dd84b5012248d40ed808500b619cc06186d50f621b2c41186dd21b30aa401a8ceb88d211223cbc03901351b763458023246a02140ed89bb00b6030c36e877b0f2e31b467685850bf5208e04880850ce634a415282a9055600d4114844719d6112c22a803d0136305a25ac4fd1aca13f425a8d1f10460b840118d9f246a076c042805b06ca1a2c86c82f91a7203b493b50d9804613f46cf84b51a3e208c170923503b6021402d8ca7018603ac65f905d8c5a18846cec35702aa0d3a653c68b06ca076c8af44b5804648d404281db10460b8402d84fd05ee34e407680d10e66340c6cf8d650d16037c06b8a670afa16048d184b51b39299e06186dd0ef61e5c2fd4823804613f46cf810b194e41746b28d1f0ce219cc1b2868b104a208c070810114cd417601184fd1b3e329c68f82ef246a076c042805b019a417406180eb01da32fc69c8325074a354a82ec02309fa329c68f8d65125b1b6c3ca873d08d636146cf82ef03b60d943458391125a0e5c6d48d39073232fc0aa8d529b5303341924d919b3e18a431086710ce63642653c02309fa367c91a81db010a36a46538ce09b5303b40728d39155a303a6d1c279225136462d791a314e934ce3458a7c99c3016c339808f0e660aa46818027006a086c11482f319c2030c13a803d0daa43bc3d8857d20ba468a672c68b0ce219cc53e4ca781a6008c27e8d9f246a076c042805b0ce61ccc1548d0304520bcc67080c304ea00f488586d48047021402d8023194e)) (q (ReplayFast.packedGroup 6 0x123c00a90fc8a6314c404a8a1d0a76008c042805b0ce6030c36b87b30dea1c5c5fe8cf906ca205c0c8818f0022068c14982ab055e0ab4666cbff233633325fec6d90f421c2c237805b0ce209e490245318a7611bc14b85311a2e076493f920293db112c247486184364a0229dc09510c214ec69b846b1a5e35240118ce5244e350229dc0951a5e0764042805b10c2352417a80c30dae1ecc3b28023021619c44f689a91a2614ec5fa8407155a2ff469e49ed98da49da430c46f14b602542378d2f03b2008c042805b0306030c36b87b30dea1c5c3b2886122ce062468989ed24b9218604a8d2f03b2008c04282971a2627b429d8191080e041c0848860a50f46446a0512ba44e44aa942c00525014a0e9138d08a503021402d80c30db21e84385827904c5489e3389226a4fb088493dcd330c0549e62d791a2a4df0d94937527787be188431485af0ce234bc6788d491a8249ce345858516f514ee042805b012a287406186d70f661bd436a87b10d7e0a3401189ed0a75480e042867119da09e49019238a4df008c934c67314c5499e6a084c318c148463af83e4a34719c45c28b7d0be22de25facd2f234a3522430cc611a7a054461740958046042c338809500ce26a417c8bf508b6468c8f292111ae20404070886d0bea2182908d2350046042c6c691d1a3222aba8d1c45b05f20f7c1478aa30d752fd65fa917783b247448d18ce097eb2fd404a82f91352019c011810b24be47948c691772422498a8c6cd7102020a3c8c680e0a42319cc90852638ce234a468b868b020221b4070525f88da11bc6c190e7247646946c6523b88d6358a8d2c6710ce60d943458a64a1cf11bc2358d949b0711ac68e4bf5812a0be44d48023010a042c02d8d8323ca30f406186d70f661d948d290e7010a016c04a89a905f2360c8f28c3d0186019c011810b0ce62fd4908c365102e337a6c1c0951352021402d8d8308de30f4061921108da35aa908c6d70f661d942378095135211b45564d83812a0be44d48023010a042c02d846f187a030c36b87b30eca360c8d2cd171ae20a3c6c48d649b07021402d80c3019a025417c8067004619c43398bf506ca29948d2868b1b052fd636d87950ef21b5c3d98765012a0be44d48023010a042c5fa868b051e148c68f83bd0a1610e28c6cc0d1ac945de4d48023021619c4895c5371b1b19cc6c68d231b5e42d41b2918d1b31439e36b87b30eca02544d4810b0ce214dc556c023010a36bc6918aad1b123662545ca8b03f536261de843e9a0f19c46834d758ce219cc5328a5d0a362952683cb4907d617c45a64ce183b2076c6b54cdf82020382496c2eb21e502560118095125a116c55191fb035a44aa496c095021619c44968c651ad524b604a810100460214085805b03b624b455189bb1ae2030c36b87b30dea1d940d68d6300d242d46b28c0d01c20bdc68b85df087e10f4009851303193036047925f10c106b66b88cf90c5218841ef81ac925b025467c80230c521884235846f1ac616bc66f8d70812b008c0858671012a116c29b892c955f116c338810b0a66008c0bf86790d76024422290fb20fa150424181c71aea30346c4840d11e124b649692351b5e11942309279247924b622d8aa2812b31b404a41ad8b5e337a04ac023021619c4339892d154602546848d0f0d160404532886b10da03841b28aae812b0764042805b125a2a8c4dd80c30db61e543bc86d70f661d9436a87b10d7e008c3388673035a0f7c85a809519c20d9453090e714c9338685a83df00d20764042810b2276341c8e982f719c144ee69190e582024912683c1d900461a2c29185390202341c870c3fd0925341e29c8023010a484421c844b092110de0d3923a812b0764042805b01861b5c3d987650e2e1bd4011867317ea43840808365044210dc21c8817031e0a4c225809503460aac0588c16835b26ec01186290c4216bc91e81ad19bf16145bc41ad8dae1ecc38b86f503b2008c0428bf502020d94110818f03220a4c8728107055631340d6913b182d24b623789bb125a11ac66f492d83b2021402d80c30db61e543bc80230c52188433883df0b5e24b46848d0f0d16149c5bd84bd07c615fc6838adb08423432496c1d9010a016c06186d90f421c2c06f80d3004619c4339892d0b0a297c5bd83650d16348c8bb8268925b0764042805b01861b5c3d987650e2e1bd406f80231b5e2fd4234892d06ca497621b818f0a2610e292bc75724a71ecc3b25245811e0bdc07052418122111229dc53b032148f63388d8d244e365291cc05b01861b543d886bf00ea001487752298776357a913c68b1709149e345852699bf008c33886731b1a34046ca868b14ca0d9468e88e719be09d44c6522199da10c45ff521180b64882903cc090862345a8fec0c30daa1b643d887a10d7e1d64039800707c947ce33891f28a6319c429851f3a0fa32d28e8c1cf196946ae07a9144a34719c483e519f812211228c1c999133a17c44d1517f997e2a6463951618ce629ca8afd1911979451603382f901c1450e338907d19612fe6338907d195a10c45fc51359a5210c460b512986ca43662ef8a769b4702442398671021614cc22283650ce615042418a451af3101c2018d7897570c045d54d7d873228f2551c67115453466338810b08b614cc29c81d900b60f7c22e86bb1a32) (q (ReplayFast.packedGroup 6 0x31cc4adc5df18b925366649123182d238e694858519d921b61788cec902f023488881a1004a043c40b80e0905f040c8ad481781ea03f40e544818eaa1afa222c46f154502c6011810b0ce6324468b808d0161063e011810b0ce6326468f80b1a2da068204ac1dd03c231ec12e8c9c8047025407680eb004602c40c7844522862fd46a04445831e042c01180b1088a0be414784811ae235942ef8989010a008c04a80b9031e02c42408d710216111417c8067231a48ec072828f1aca36243b387a10eb203ac8f98c25077a35ac65a805b00de0f940ab84bd1ad112060858023012a111417c828f031e038c339836514c2205c8a2846d0902469492544818216008c04a80b101c611143398817228a11b46d7894d012a008c339806f148612046ba4445831e008c04a80e5016211146048d7119f243ec6b285df0e6626240c780b11ae2008c04a80e5181243ec6b285df00de09f456a84191add1cce67c8d710c5218842d78d630b0a2dda222c18f051a008c04a80b101d619c4339836514c211141ef90b50e6646942ef8d8d20fa32fa399c4450ce6008c0c783650162343c4a68023012a02c4339806f04fa290c20c8db2888b19cc011818f06ca02c431486210b5e297c05880230ce629843388a650be202540758cc90c5a18846ad815506ad063e011809501da02c40758671031e30148a18d2f1a92344c0458d410e661a2c67892771a6e263404a80ed004619c4037827d088a2b6a0c7c10b0046025407280b101d644d45fc9207031e019c4d482f9195a348c931868b24be306c691867102ae2d3425e8d20831f0254072922101d62fe405891350216008c0718671031e205491e806922761a2c43680e105ee263404a80230ce201bc13e8adb0832349a40ac6290c4219c41ef85850b5e216c5bd868b2275063e01180b10c52188423592788163025407680e30046042c339846f1546063c6028d2f01160d9440a80e1060233c40588d37129a025407680230ce601bc13e8a43088b10646a240b188de2a8c04a80ed0216063c6978365012a03b40758cb12286008c3398d2d02aa499c52a409d9a72117c6a040958162025401186790ce219d4339809d088a48d421f882f06ca298453285f51b5e41f41d88cc910c30e6451d482f8162111491a91fb1ae235ac85a8465155d11160588445060219c48eb44458162116c0858671088a478c29dc5371ad51116222853b013a0254011810b0cf219c433a867306ca20bc83e83b114760e648af482f905e19cc011809d06ca14ec6848279129920be058853b237a09e404e83650ce6008c4a644458a760274058845b004605fc08586790ce21174231882f1ad6359429991f320fa024487d84450a82120c0e38c091af2069c478482f8162118c22e809500460d944178da31a3120be14686790cee19cc6cc90fb05b6304c15789b28a770254697809d0162042c29d8d3722ce117c943453b8162025422e84631a72368c6a0409d81620254011810b013a48d421f853108ca11848e891628a6319e433886751ae234a46d7808f0e6641f468783b1199209e41cc895a887f45a46a4409d816210f468b843f23a6117c04e8d22887f118c53a88e31a4510f622d8188831f344c17f882e816314ec04a8023010a016c8bb818f1352496406186d70f661bd438b87650a62218453c8aad1ae2358c85a8d65181a177c21f843d00260054225818d052a068c15582af181203dc0584a7990c214c48bb808500b614ec04a818f1352496406186d70f661d9436a87b10d96008c5c38d711b12359404890fb08d229e46044b87a4de2182556c36524d12186298818f1352008c08586711a52345c68a886124be44aa468c06711a12186430818f0a62008c08589a90ce20d1c29b8c1a90c3063c4d48d170a6234a48bb808500b614ec04a925901861b6c3ca87790dae1ecc3b2802308da11a45568d1f0d160ef421c850b0a4514c60c7829386022e1a0c7d1770a76008c042805b031e26ec06186d50dae1ec43d986bf0dea1c5c3b288610a620a4c6b18d71216a3594914843e8527008c146925f137645dc042867306ca29840c8801105260abc8d98bfd237e343a5fed177010a008c1b281910006016c13c80708a6321848bb808500b6063c4dd80c30daa1ec435f853b012a008c08585311ac648ec67c8d1700d242d441782791aca032c5fe8d5f007e43f25fec0c30dae1ecc3b286290c4215f42d390ef08322ff2298c861031e008c2988d0f19564a0a298c86122ee021402d818f1376030c36a87b10e4614ec011867104f2333429886b101ae037c2be9127131a19cc2f88a6107160c5a893c53b04f2021402d80c30daa1ec435f8d95250a43f603a83fd07f13336430818f0a760254011810b0cf219c433a83031a52347492f806918da3634345886d01c203fc1d89127195914c6047853b0ce614c2430c18f22ee26ec310862907be16bc01191a3012a0f7c042805b01861b543d886bf225914c643082a8831f45dc04a80850ce214c423790fd143a063c93e8cf8831f021402d80c30dae1ecc38b86f508de14ec04a80230ce60d9440b8191031e00440d1829305560abc1568ccd0ce249ea87ec46f21fa062468b50fda2ee14c4237853b05ce06248e98ced24060ff4042805b01861b5c3d9876508de025401186710c12180c0658d3317fb) (ReplayFast.packedGroup 6 0x8c6488673011a042c0d0810f186e22348d386bf0f621b54172808900b619c4061845b08be14ea04ec0b10046042c338809d031226a41478531031e42d40488023021619cc35a870f192d1ad6048810b0ce61ad4383870f834200cc67547078046042c02d86711916313c89f8ca301da119406186d90f421d64234919f076e324c20183e5098614dc64e46b58046016c12e8c8b227e328c076846501861b543d886bf246d14c623a8a5a83130274011810b0ce206240c7d11b012906260588183013a42d421580230312459c64b8d0101da097413c8aac831302c404e862d0c4229540c181890856008c02d8ca31916321c8ce846501da09e4649840324721aac0068264831342d4011810b00b619c423a872b233e00cc86b8c931916325c6438c89007e100c076827900ea1afc3d8870724090276011819d013a063c4d48a4304ba262404e818f1352290c339808d0216068408180b1111a0974667805b0ce206246398d1f010e10d4061845b246a10fe29b8d98886b016c35a4189813a063c4d48a430ce6023408581a1021e040c01980b1111a0974011819d102e333c0c4805b0ce2022421a80c308b6117c23090f0886b008c0ce89a900b61b643d086eb086a177c8e644358daa1ec435f806700b631346ca803b00e201cc14283fd1b66165c1fb418f831202740588023021619c44dd888b04ba063c0ee809521a631c20c7c0b1013a06244dd888b111a09740c78a7522cd063e04e89bb01620624445808d04ba2234339810b034200c4081818f004606744a6828d0e1e10fc22f8461086a14c2387d1f905560224339808d0216068408191110346223412e805b01861b5436c87b10f421b2c35f86eb13661c3c614809717fe01c416091e68e1f022438749b380b604f4630494d936633944a6488b8046042c6518c8b1932325c643808908c2222c8c88094911703b402d80c30daa1ec435f827901da008c02d8071007e324a0c4c09d0162008c0ce81891352290c12e888d1312333c636888a93370e640fb488b948619cc046810b0342040c12e83df0d76008c0ce805b1116022406186d90f421bac4ad899b0bbe311409f499b80b644c4691495b92b63202445c05b1a3e31cc6cc80870986051240bcd391a26177c6a44189813a02c44c681888e1f0aac13c805b21d5063e33980df0552063a0c4c3df0c4218a42d780231946321c2c28023191609e43388c6d193a1a2c4cd409d88de296c2378a1d08de042c3388537016211bc40b8189011a042c4468673034200948f282ff0066060c02d809d19e233b46808c291a12021c1fd91bd0b22030c68686d5050a442a04ec0b108de205c0c4808d04ba042c4468673034200948f282ff0066060c04e827911162ab41fd870f220e31ca556d10718e11c3e110808700b615f4699917508be1c3c63d877b22b102760588d391a6e022404e83fa9117441c62e409d9a2602741108d328313060c011810b0ce2326464385370046062464482210112322c0768671012a32748ae927a902f11bc52d846f102e097450e80b1111a060c8f282ff111634e453acd0318e6299613c9106943b008c08586710a6e0252446c10b01d603b48b58c0491170ef422e8089030619cc046810b0342040c12e805b01861b5436b86d90f621ecc3d086bf0d5a1bac385888b111a316c8dc813e911b19cc046810b0342043c081805b0442005c01d8c2f04f243ca445c673011a042c0d0810f1a2630ac8d38cec902f11bc0118c9914b602c40118c8b021619c429b8023190e09e48f282ff1912088422e808905ce03b402d8671012a315a147ca1d24b2344a058c023033a042c3398445051e32446b8808d034200cc05885df089333ac6b240b1851e02c417b8d16851f1114085828f089226a417c881714c911261478023021619cc445888d012242d42248c9700660682446c88b088a18b43108a55111926ce339808d02160684081825d0046067402d808908c2177c62e813d0dda1e5436d80c301d6039465691231801253601180950ce6023408581a10206097402d8d291b5e26cc04392350dda1e5436d894d01852236011810b0ce2325c6518c871486239c8c88c85193a09d434589a291170a3c08586710a6e1884222862907be16bc4dd828f0046042c02d8671012a222c2158091089200cc1db90d71926328c64e919d0806119434583e7111a1d643d086d90186039487d8bf691171884222828f0c5a2954445494d81d603944a6488b8c4218a41ef85af0046042c3388ca3190e327452181010d16161404782f71116038240bc6790ce6205a521c02324a90a3e52180df088a26a4532825d0ce6034c08581a1020644440d1862d0c420d441478a7494f3021c8dd4a75819a037c011819d21120c941cb8a7514f2177c8bf4a7999022a646644a7598ba2a646564a65804606740858ca3051e47ba521c02308da037c069819d021619cc52190e714ca068401882a91b06177c147846b1b0929962358c969487037c085828f0046025422289bb0c5a18845218a5584ba0d5a521c45b01be034c011819d0ce6328c6438c9923de02244738431055232145fb821b01ca31fa0c7c45b0046067402d818f010e030c36c87a10dd626cc2ef813d18e526ce02d813d1901063e22d80df01a6016c0c78089018645248e6498d84ba482a4c4c1dd1902))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf436b87b30eca1bd40318d17060636240d4923b01c10a5e67c870b052d218617f860c9047018c028807e8e1711ec338926122dd0a5e65a81cf010a35ac22f84fd052e34bc077805f05ca030c36c87a10e16345c0118bd701f611bc69782e500be19e433886770ce6180c5318b7d0afa0a448ba89d905ae09ec8ab8d6e896b008c21fc67322522f2a0d6d05d096a18b43109265012a008c0d6843e8e6719cc51d8a3d09fa177c6d7472b86ca28fa25ac0950ce212d463281ac83df14e40fd41ad8cea19e404a83b103de06b4011867117de2f0452c8be907321c1e3458aa08d23069c27d88e4896b008c21fc1ad179d10f6011867317de2f2c5e085df06ca35f20f7c43d03de0bfc8ee443d8cee19e404a81ef011e0bfc33982a5055208a416f843d01e6009c8f4443d812a07bc17f867123b219dc33c808f05fe19cc15282a904520b7c01382ab087a060c0ec8085096a10fc0118bc9178246c45e2805f073243b225ac023179e10fe07891e883df19c40f7843781ba4982218c41b00fd07be82e846f0ce214dc0f743df8db6030a0f7c6750cf202541d881ad0215061e0ac83568217008c3398bcb179e2f0452c836510c1025631686210ce6025406780db039a042c6488c99190e022402f82f1245e0c5465188e708620a942308c8517ee0aac0218187013a039c64181e506ad061e2278c928217025406d80cf004618a4310867302160f7c5eb818703de345c15480351046169c83c41ef87be061c8fd8d711376025467c920f1aca008c5eb810b039a032406a85df086e07bc92d841b0312017c0118bd7010a302407380c30dae1ecc38b807f052a01441588cd883df008c5eb81ef02d6352a21bc0c903ca07b40ce43df8c5a18841ab83df00461c1c5f143df8c5a18841ab818702160f7c04a80db019e19cc0f281ed0892106c8c4843f003e01341548436887f032406a807e886f19cc21b8365096a36348d288d7087e332225ac67309fa29ac6628c130bbe069c46e44379a52300465684371a451126011867917de29645f48bc1234a2f2c21881c7086e2ec20c3d22f0129042e0428095039a03748bc8aa30d7626ec0858d6519f235c46b1920f077a16140c38c69021211242ef8d17240e239c66c8043002e1ab43d986d70eae030c8b880e70d2111263108cf901ba2a8c6b88d630b0a008c5eb86290b5e19e4339873314e213f40c28d6b124e352c0f3818f82ca07120c3ccf901ba2a8c6b88d630b0a188431485af0cf204ec0f2926d196a13f439985df1a2e481c21881a7038e244a085c6210c5a0d5c04a80dd154618b431081ed0216112204ac62d0c420d5c04a8023177a05646474095888a19cc04a808f05ee0aa4013801f004612d45eb8d7101f203840c383df23221cac8b291a2830f025414684b5240e239c66c804319f2017c22291fb1ae2359404289bb0ce6023c17b82a90436358c1de8585030e31a408481d7002e1ab43d986d70eae030c8b880e7031d061e011818717ad12d63398095011e0bdc15480270e1e12d2411c0f9004e007c40ac41f00fd1cae07c83f100fd1c3e080846b01c112d6316862106ae19cc04a808f05ee0aa401384b50d6b0404298c46d01c112d622281870893188431485af004619c45e48bef17be29649398be8835b482c0c3c62d0c42042e0ac834e813b29b404d40958c521884339810b012a0c540ec8ce11aca33e468b8d712322177c2d78d630e6616140c38a70812b06b4648809d012906b604e8ce0833b008c5eb83df00d2459420d807f009e01348c291e112290626026807e821718b431083570312111418a819d02a6062422283150d6a06b48c883df033a042c25a8d65196a45946b885df083646242248915034e302225ad19107be0c5489f84b51496340c65f916300be48d4653841b018611240738c0e896b0d948c883df0ce63324535841b2312112446b843f834e305a0d6c19d02a6188431485af033a19e4339843f1aca33e46b18d71035a16142ef8a71030a461c493443f8ce20d9425a8d9f1b221a2c21f44b580ca19c429b83650ce219cc25a85df14f61a2c41144b58c4218a42d780f91b2a36bc27e84b50a610c5692683148e0f05646a946b5888a01940c4819d08da11ac06686290c4216bc25a86b51aca36646cf83650d16364235ac6b51ad636bc1b285df10451ad631086290b5e13f492f85310e66177c6b845318ce60d948d28a5f1a1e160c6d944b5884a175486f807e833b008c31486210ce62f245eb8be317de0d942ef8a6114b246442d784b517bd06260118bcb02a6347c2228d2908c233b402f8023179603e4644810b227e19e431486210ce232b40c4819d0186039c600808b009a1124212841b0b4e46d49388d230a66120c8c380ac8893013407c806500fd067633885370db61e543bc86d70f661bd4694846100462f2c07c8ced1a2e348c27e90e3031a20540099140831334a431486211b0611b423588e31a4616bc938410b82160bb41758cf8821721b468b40b185f60c9204ec47b1545008e011810b0ce60274648808d034200cc2248023013a48546488673011a042c0d08103016222340ce8089031233e44d48d17051e177c6b88531086a077c6b5853b88f6296a21ac05b086a030a298c45b08ba2eac6b141898046027490a818903be07440c7d1f31ad50626058809d1a5e) (ReplayFast.packedGroup 6 0xabc8fc8bca827b0a5c04a817f004606144d4828f027a48545eb8d65196a34bc02e81d102ca02240778c37020a05c46b4818303d635ac30d8144830702540bf9215196a0a5c69780ef1aca02240118bd70306074402e89a9051e019c04686792222072c078807f08360ff429d8d5f1ac6030c1dd84c124221b7a09ec18500ce19d433c82970762025412e8023027a2f8c69c8cbf18e60594077839902e2365c0d081eb1b32154425f853d152506866cb825d18e630fc082802317c601740c18cbf23aa19e488881a3039607dc078870100fe1e84375813f097e47246cc413d852e06144d4828f00ce19d433c83b1012a12d40c1816502e20a9402e81dd0342036c06481eb00fe0ff430d813d1842330c6628105097e1a4209ec6750aa207744d484b5087e03bc1cc813c8c37117c927413d80ba02240468673027a067c0d19112887f19c43398d3d1a8212fc29e8a9314ae0e2c5ac413d80ba02240338031020609c42be813d0dda1e5436d875b018603bc20d91731a81068604a82970cea19e41d889a9051e12d415281dd00ba060c033808d0ce644440d081cb020603c403f83fd0a7610fc30d8691827e1bb43ca875b083632e465e83bb07c9186e66184bf2392331229dc06708b60384180841b0d7510fe04a911103460a5c33a8679076226a414784b5054a077402e8089087e03bc1cc9112887f019c04a81830cf244440e580f100fe023414b89a91a7a10fc40b8a192392350221fc067060247a2152c089052e26a414786750cf20ec404a825d18a631841cc853b087e117488e82a518e114ee4d48061105631c4152895a896b022412e8023179e46c45dc8bc100ba07741cc84b5176a041429d81eb17d2117c8a7453b804609745dc805d011219c488881a303ee1c0c3ca86db0186116c22f853717d112d60118bcb179e19e433b91f1021e2ec416d90d7055e26e40f584f917d1051625f8144887f09746298c6103a603bc1cc80c30daa1ec437e81fb03ee31dc29e81a318f607ac888443d820a04f2218c0f905f206b214bc09504ba18b4310829706a10c5616e830381ea0c9214bc18505f20a4e08081ad86b20c920cec08d03d61ad20c7c02317a506164c680948307013c04686790ce6488a085c24720dd025604a89a90216326418a82a5192e11741de8185030626a489f8c911906074c1528c9700c232241768c8b01de030c36c87a10dd61d6436a87b10dfa0e6433a867907620c040118bbd00ce18b4310819d044e063c13883510afa07ec0ad83e707da134464d419d99160c044d48c890cf219dc64282d7055a24cc8ed82810b2632820c7c2a5192e01840118bbd02ca05648fb4185821602544d484450629042e0c28d4b030a0a5c0854185821618b4310818f030a0d9404a89a9004606b40ce8bd2835b008c5f184b517dd067601182a517be0c04339834723d62ee452c86b717d1063e0a9816b06a106260f280e0830b0254085802313522f2c0b58d148217042c6b280951352345c1498d710bbe008c5eb86790ce629dc5be81851a96063c495410b8cea19e40ce83b1012a26a4339810b1a7232fc68f83990e55042e33a8679033a0ec404a806702160c0c07d818906ca06b42188095033a19d433c83b102160c0c0c48365035a10f4045810b06ca06b407d89a900ce19e430d86290c4219c433b807f084a108c2d28573087e112416b80af090614b2224c22704b110fe31086750c36199c1b287330aa236b440b85df0732332221ec679135219dc16d836501f6019c30d86290ce601fc2128573087a436433c867705b619cc6a48cc9235226c221ec22704ad062607d86750cf20ec44d4828f00ce344c6948cad073210f420d8189195a19e40e38691180110f64d48d13195a0e6421e8d2301de11840ec913f0ce2347403080c30daa1ec437e81ef0a5910f633884fd0e0d10ce06480cd0a6d0c0e1498094835b19dc339804f009a46148f0845911ae237421988d4821726a40118bcf021614ec21e419d812a008c0ce81ad17ad067604a8023033a06b45f1419d833a025418181ad81f20be40d6430380462fbc01189a9087d06760ce809505f247aa0cec095135244fc033802319c20c0c5eb8d651a2e32d46b580f908be13f42228d71187a177c42e819d1ac636243b387650f421ecc3ac86d70186039c6048c25009a01fc0ad83fd1ad212f46834303812a0be4011844906062f8a224c09505f21114224830381f206b60d68324854b11e45d541ad8cf219d40d4c359075d025604a81a90307323c011816b177902560d480951922322c33c86750762320c1cc81830e16328c31686290c42452c2d7835703da46420c1c0950352324464381831916320c0778c990112074c02f8c9d22ba030c36a87b10e46490c0118bbd01f609cc13d91ac835306b40d48d4b052f008c0b58bd6835306b404a8d65010a32d40e7829723f606a46978cb501de33e402f82e51ae219d433c83b10ce60c0c04786f5054a0aa41558229243a43aa37ac0db01be45ba181c0ef00be0b9406186d70f661c5c68b82210bbe0a543d3899c835335c46b2802317ae35ac27e8c0d03520c0c6b886290c42169c8d1430381f6018c33c86770ce610948ab807f003e013416f82a68353008c5eb8d651ad613f407d8d71181a32d40e780851a5e03bc67c805f05ca47ec06186db0f2a)) (q (ReplayFast.packedGroup 6 0x17a42f580b298ef0b8c10f82ad052931ce232857f07cd31c606f80cd04e2007c03f4c4588e23112636c1d118d345440a14c658bc60a341b9432781ea02ba18fc32701960c7a630d0bd0e8d17d619883728a3f147c2fa868c98bb02a40e54c5b8aa213c42474a339466251c2df8a2498af08541d74c538d4a1a1a627cc3d21a1313607b8490988b0efc1fa4c3f81ee02ba27fc51d09fd30f63178572986f083c1d74c2f8abe157401b420d86fe1a1a100c20d04020382615c32b06d930a611482a2984b02240438c218aae179260dc05f0eba45f487c8c17a30200341324c13811211843c04c0f803a094a606c05704b129b607f8a6c98130f9c2408074980b079c07f853098030174261879b214e04fa5ffc1af012d2ff61738399071d2fe631c825897ef00fc0768285081e01d25fac2e7073242325f7c0e9089e011404e4be9807e100c1f38be3890201ca5efcbdb1ffa10347fb4bdb8806101c7fc4bd7809a02b25e9c2fb179f11bc3034bcb83d204540cc4bc98bda116252dc09714b607e25e2c39903a61aea5e0c1dd23812ef6028842700fd2ee60e88105098204fc27087730de12ed608083208b3f00f403a45998b32167c31a4bb187860f0431a4bab87f6442413143a997560e8e1d483a30d0d2eae0df9083064a0c9c06f80a9092124b6167892c92b708744ad9246970f0e843434b5980e62b563898098955f14e42494aada2724452551c2fb06392a8617d8320952714e4297418980ca062253dc101064929d6177918094e3037c2464a6d8a8e0862535c36503b2062a39cc2cd0e7129861dc83e494bf07e404c8a5ba3421bfa52cc47707f1295e37286ce94ab471c0fc4a4b88ee42a2489d1c50dca45344898072948700e4038436986560da2520c1f90e02453421e4a3d81f6425251dc46b21511d163a2839a943b44844454a19827e44241344017827e429400b49cd88d6123239cc0f30e7126e616982d10d0d26ce261813e93631e0488a424d8ace09324d4c541092526762568126931b0ee46694989804e094a4adc6bf2242098a4a6c46b075524ce2568a8c925b115c05742d988f2038216ac2d90d0a0b52493c6cf229a470248ac0f70155244e09384cd027d239e03888e5a20a21b2471c69d2125234635f913923811ce6249853b091d0d568cb8738869b0d343138354902b45ec1f3409d810602723dcc05f21dd1ac602f86b08bef0bcc2fb47b581ce463a3d9c06921451ec60448a408d57018435546bd810e1af23d0c2e724851e760448d888a4f119c293479b88be45c2394c0830e511e6631b909c887b074421e479780d22052387c0690e1d1e560e892308f23074488c478b81061e5a3c4c05704a501d602d807480e3016c038407780b601da039c05b00e501e602d8078831702140c5426380be098a04dc0830135027e041809e852b021c14a418d810a06320c8c08503210fa603083e887cf01841f340978106025a21dc08908750f9603083e487db01841f643eb80c20faa134c05f04d1099602f826484cf017c133413f80ba04fa0a0c05d0281050e02e81428873022421c40998106026214cc08705311c7e3da871e8d5f1e8435747058f421c12372c7a10dc91e063d8926a8ec71ec43c8474b8f621d8a3a4c74b0e911cc63a587308eff1e043bf47878f361e1a3b0c79b0ec11e163cd87848c2f1ee430b47418e821e623bec7410f151dee3a0877c8ee71d043b947538e821d4a3bcc77b0f111dc63ca87788e9f1e543b847038f2a1c0a356c7b30d591ace3d9874e8c2f1e7430b40178d66005a357c6af002d1ab635680168d7703ac02d86ba911b0d940ec82ed071d222e02f892c90db042402e91248d6f073c35b485d88d6234224ac08f092920ae31b90b6902f18dc84b466f8c6e19ba3d3c06920ed1dae07d90748ecb03fc84840b3811602ca057c08b015d15d631c85748887024422144478122111a138c06704e10aa604782a88543023c15042a3811e0a8a3acc08f20e10a9e04782a68d3719c434d46978ce21a5a1bac67306e91a5633886948d3319c434c46678c6e199a1fac06907e902b604580ac8157022c05545738c7215ca2bdc6390af515de31c85768af318e42bc44bb8c7612ea25bc63b096d12e631d84b880ff018c03f46698c6e19a2336c6370cd919ae31b866a86f719cc1bd43778ce60dda1b9c67306e51cfe0469060833702340cd4199811a06620cfc08d033d0fde03483f687f301a41fc473d8856025239ac02323851cce1df90a08e570144845471781f6455a385c02317dd1c1e0118be28deb008c5ef46f380462f6a376c023179d1bae0118bca8dcf008c5e446df80462f0236dc02317711b660118bb08daf008c5de46d580462f5a366c69f0d0d1b0e2f486868d771cd403846b7810a041c0d2818a8d231b0c3d087252485186e07691a68a77115c84144b585ce03bc1cc8310887f1a9c1c1906887f7076402f86e68767151c84d43ab80d20fea152d14d0e750a5e0f38534851f03fc247425da2b206863bd873e830b0ecc33f83aa8307146c4e641458e821daa061c7b10de5025604a80c3246504f604180e90566010c04b40c3852e0254011813d02d62f8c5eb808903c644440d981a3224609740118671179e2ee48e58bb1176a0b9c02e81dd0082051404b86cd0f661b5c061845f20fa2fa20a2c0230556) (q (ReplayFast.packedGroup 6 0x15262a48403080e1514826454980d2019c2a485451fa5152617282791cea03b403487ed0f2215223f6c4110fda077488347ed8d461a7c3f887b70fd939d603480650a8a3ce22a4d0510a923dfa3dbc7b716a51f567a18ef11e4a0194031854702f60ff406c80c70faa123a700ce011ce30dfc0cc4e599cf60ffc73a47d59e8636bc7788f250faa01a40318be51b8b2f741ff8bd88fab43c422585470a8a43bc1fe80d7018e01a4032806300b2009c3ea8e771be638647148e7303a2012c6e2868721ce17b422b8e7d06420a8c6e5845d1cb243b407390eb013937160318e2900ce38f406b90fd1ce239623ead0f10a8e151487780d700d2018c6e28e270faa42048798e5521fb0e8453d50f380ce01a40318e391ce309cc3f347d580c601a471380671c72035c06380270bda115c19082a31b8e395487582730fa937161fe80d7018e019c032806307fe101471b8ded1c26389473a821d09820744879868721ce17a42f684571ce217541908dc5011211742be8e5301ce365e1398d96a1e7018c712868521be018c0338e3701ae031c1af87df064a09cc72950f18a8a43bc06c80290032009c3c48bf91372467c5e450ef81b203548b750ed80ce018c17282e31c5d43ae15782b31c393c96792884e9de33d0c6d780631de215040b48e669de7035c06383208e7b03640318029233e1cf43834edb8ca63b6a778cf431b5e3bcc77850e781b2031c229848e9de7100c03485411de53bc67a18daf0a823bc268bcd1724253bce0b490249de305a480d4ddd891e17a42ed4daf80c601a46d78ef300ca37747a14daf87fa367c6d784031de201940318ddd8a82151c0ba4dd581b2031c247422580c6019c6e882f11ba9088e11282230c2d36be0318ddd00ca37346e98e5b1b5e373c0b78ddb0982151c4264daf80c6377403281f102ea15040318daf1bb9438e06c80c7155d43863ad917d214a4604005813e9cb714e47a14e419cb6390286fc5db0bb2156c2bc50d981ae031c2ed85eb06411ed604287b4a17b0bc488345ada1960d022d4c5ad0c4616a27a1c0d9018e438252bc1af14ad3aae7558f4303563aba755c1af034a3aaa85bc63f0d1942b6166831ca1570bc463650a38716433a850c3bd087137e651887a49a33346432f4dbba14236ec0d58df8a14306bc0d28db894af026452b8126a13b00540028c089057192c415509b807e01cc84bc3d921271acc36050918bd642b2693c64f06b6349a846c5eb0d0d2fa61dc8be89f6701a403380631c723e267c4827f1f65422e13982751cb141de397833aa0e348ac1894ead86ba3ab2802ca7b20093ffe53d8ffe9e4b01a403280631cfe37d42608e789d5b3ab4838902d00d240940328f2520eb1304427507181b20354838869d0a6941c606c80d50cd6192c29a5061a04a161481a505d8e921efa72dc2731cb531761c38c5c9fef09ec70f4f4181ae031c1924edb80ce019419883569db309e413a8f949d5b13d46cf4ea980d2019c6d9c55b0b5536be06c80d50a5d36b603480631cc209d47d14da384f23fb26cfc0d9018e124a6ccc06700ca0d32678c68319e12ff60e98bfc9b2f0b943dc46ab8d5609926cac2a905460cc46c8c37f06e936361dc83ff07c9362610e8d8585e609926c1c3e7018209926bec021005200bc01a905b096d35e611683f49aeb11e41fa4d718b2e330a6b7c6530d2d35ae17480e9230135a61c08686832313f40c84d6583ae042409f4d63878e18d26afc2eb04d1356e0ee813e9aa703c403f4d4b870e35260e381cb021e4352429c6431696190c31e864116be214c427869f0d321a5c29585290c020384282848715f935161be85f49a83019c138802d01c134f6339837d0d0d34e632086589a6f1a9c855494d929a10a22b4c5570ad134ce3298d009a5f0f442de85689023156c4084d2d870e17b405482da9a5338cc7dd84031f79349e35286689a471a94276866a9a433f8476482af1fe5347e279866a9023172c2b947d39022048c3e94d1d848a15ba68cc7a52196484a68bc7310f5e197268ac08b011e0b6c16a85eb19c1344e27290d08e5f1e143974d07870a022c0468d069a1f42f48ff4d0d8fd616fc43e48078f4a432c8ff47e1900e090c12487e0900f1f6412288069a13155c2b54ced811e33b468481a703563b6a684cced0116023c74781a51d59341e10781c69a07006c01682529a031a8434c45898b1218d267cc3830116006c047802d215a33c65fc82dc99db022c047808d1d523d040d78ed899d70b6c672c0d1018a0c92670c01b005a0962389c03900e61c4c3c54cd984120eba667c08b011a082c0e34ccd81a203141904cc985fa08bc1384cc591a2492211bc2f9198508d611a82370c69330e1138270997f30fc1c380ac997b03242484cb98202124265ac461077a16141f64cb18112117c3c04cad850a3f12655c2f103c24602653c0e901de36ea651c0f5057e02ba650c3a5063d327607e81e701c1326e23c83f899330bdc1904c9788d6123a36ec2ab0db90d9e1b3879e992716f45744c918b7216cc57247b78f6e1e8a2b6c5570ad92f8e5f183e4991f13f421c4c8b8bbe10ea644c6f90da202620c5c1d70212062a4cec0491339321e25684de8dc7103425686e300e5321608281091d0d1b8e37181269907115c2484c818236435263fc56118f7195431a40b38af2) (ReplayFast.packedGroup 6 0x9c62e832104a61fb21e5ca41238a03ac01d806900c61bd41fe806700ca0f2c7898cff020a244c6e68fd0879703ac03480630dea04841fe8065248e0f2c6e68174879701a400c802717f23372111c415044a03ac01d8701238a01c437f91a1024201a4033806500c6016464a81cb18d21f040ba84c909ce13cc3e387c90fa2126432185c30cb21eac3d187610eda104c26383cf079604146e886ad04463ae264ac415044a03ac01d8701238a1bfc8d083fd01b2031c64a8dcf13da02623f6c7ed1f66491c7cd4989803226226eac3a70639373e341868500d2018c37a80d700ce3b1c75c861b1bba3b0a64ac0d701aa031c0348067004a068c0d78eab1d72066430d837d06fe32526e1c539082a03ac63481f8992b0c747614c6981aa068c0128069044a1054520819b1d5529060d281a301aa031c0128019015a1154520819b00d2018c37a83fd192a3d546e6840d1eb1290606381a3003202ac0d280eb00760354034806700ca016401282c305a20dfc0cc8f571e8e3d347aa8f4b1e020eec92381051ba61b0220ac06900c61bd411283fd01ae031c0328bdd1cc237bc08284151b8639dc6e78e1503a204fc8a687011e86290407380ef1b8e39546e68c69074e42b2520c53900c601a40328def03a22f7437a81f9148206bc6e68dc69ba306bc6e84dd3810e08843564dd181ce02626e7c06900c6370c0b78e769b87018c0348dc3095a39ba6e1c121099212ec4204dad8dca1bda520c06300d201946f781d100b229040348063035e371c06a80c700d2018c01280190346069470080aa94ab06bc52f44159e860894090841514aa13cc03480631cf6225c2e187e694ab2954031806502e91056112806300ca3d0c52a8121082a05d252bc04101ce295a20ac5b100c601a473084c90cca10543b087ab0cbe225a52ac06300d201946f785470a9a39e425f8e768a9315cc2a2c62f097108961fe80d9018e124c52a8549044a1514031854d02d2373a2a2c22514aa1524031854d1c1d08966e8853914aa15242a283fd00d2018c0ea8225031e2f446e98e611cbe118c1dc8dd51bae370c6e681c11b59375e03180590106039c1f982f11cb9375603180691cc201946f584c308c6036406b875f0ef60fb4292857d0b0a1a243058e6a844b29542a4806900c608940b48dd89b9b152c6348686844b152452a8545044a37545324c6981b2031c22b848e94cb0ff403280630db62edc6f684011bee152c3328a64844b01940318c69044a05a46e64c6980c610040b48dd6844b130c23181d51bbe39d4031805902d236d4112808301ce31a2769d0a5028539d600c802705a2094a6efc68507fa3bd403181691bbd37761d38a7a9ba329542a4806700c638cc0b48dd094ab152403480671da629547de81691dc129966ee868694ab3bb401f8ed3004615242a280691cea3d0c29c854d0a963b740ea8a651dce353c3438a551b5b009400c84e7027129560758019004e068c1c38a5504a636b2532c06900ca05a476a8a651876008c1d38f2294cb01a40328ed51dd603ac06b8a7b14ca3b8a791c7911dc53b760348edd02d23dba52aca5500e13bd633290de9ceb3bb42078ed30a920ff47918e7500d23bd43328ddc9e473bb401f8ed30a9215141fe80d901ae031c034806500b2009c79190e71efe077c24790211ede112c2f6845708be03ac1518ec71fbe0bac04e82af06423fb26eec0d9018e37727d5c2b301353dfe2a68d9e9ddb01a476990150a9205a47764f778ab615ca790c7ab0cbd3b4e20185450a9237540328f2102d23b4a792c06500c607540ef8de2970f3d041d3c3a7170d3bae03380691dc20bc47754e7582d215226edc381033515260328ddb0a92100c2038f310a8a37542a4c54500d2019c03285491fa239d478945499bb601a403285491e6e103479745498a8a15240348f251cea3ff2792c2e51bb609e4076854503be441a778c65b219a0cf23efc4c304f21f7a6edc54500d201940318ddb1cee37546f94ddb9bb61512777c405081639ba6edc06900ca018c6ed8def1ceb12fc4274ddb897a213a2a4c06900c6152473a8dd91bb60ffc6eb4e758a9239d420184071ddd39d606b806900ca018c773908902e9152603480630a9239d47308e6507fe397a73ac0691cea408c20690149ceb100c20390188a9315142a483a71e813756261884e9b5f36bc8228411209136be206840f20a51f562018409080e413a2a4c51502c215447a145459e863bc43ea85491b5e0ff420184070a8a008c1d0cd7701b2035c063901914f60e842474daf9b5e3d0c77887d50a92101c201806700ca37547bb8f311f961e445ed4e5b84421ee26eac54702c240b22b7c72f0add1fc61fe8dd48f130bac8c945498faa3bc403487f11e8636bc2a485471efe03ac6c380671fa2408c2a280231cb6035c0139045007e39d492380711f5609e43c48c0d17be17ac87e86869ceb01940348f370a8e3dfc0e880eb00ce3f4406b86c50e0607ec1cb8a7b0f223ff23f8cf431de21f542a4854700ca018c3f8817a92b709d44ad47f18faa10347a18ef10a92151c2a2802307fa036406b80c700d2123c7ba8d730fe22f7c53d83a1874241a419047f180d2019479780670f223f223f6c30504f23eca2a4c06920a21034823454581ae01a435385490fda15147ff47ed8d4e035c20385452009)))) (q (q (ReplayFast.packedGroup 6 0x1a3230dc5911ae9125611784948c0b047486a43cb9f1209e41e5460388e614ca20ac4150c0622d412388bc8c07090c12288ce882b228c45782491149104e30180df0c090f2610483850d420eba150c6230c3a18a43178233044b0be413842238446210c269884084471364267884c80b316146c2402380b2008c1118065044a101c2018f30844b01940318df307fe37b202cc0591e8505ce0d783c880b3008c0b98223044a0ff4150840300b2104c01d85410a9a14e403280630db603640638dcd1e063ccc75280eb03aa27b452a441380ca31aa02cc4030a821534032805908260754799441380ca3c0a02cc4030a9a019402c8f0286471afc03840598812100c2a083fd00ce019402c80eb06463ccc7888f351d4a118c20a84131e2e3bfc172861b010a43a2191c0eb007614e452a844b0fe10a862a0854d00ca018c01186db02e6088c1128bb71bc637d4792876106de1dec15083231b6d1dee231806500c6031c00c8cbf082637b422584551bc20ee46f88107034a13f421c911703190c8e03280630046088c0b987610a9a15046fa8f2508c6378c29c822507fa010407381af0ef637dc19182ab14b50c8e031802300ca019c6f382230b06118c5db86db02e6035c06389891bca0c8c6ea8de88ef7018c03280671bce016420a8de905ca27c48d083c9012e379415589888ec31a1453246d3836a02b21f0c68d20ca19721d0c04114a90c8e10e8d96805315042974023804600a406c919e8047088c1d080230da60c8c0b9816f044a0414033806300b21d8422e83bd07c238dc7098e5305ca0744077914e87c30414033806300b201241f08e091c1a384417281dd1782453c3748ca70d5a374c10e8e0b1422381a1f0c049020a019c031805903a20f847288e3117820bc4374914f0d5a374c073821d1c8a37045088e1e87c3074408280d901aa019c031805901de1dec71a839905ce1c741f084c303f62a4c71f477b81de0744082805905ca453a3b0c3fd00ce018c02c8e171c76395c73681d101de0b941cc83e121c607ea38ec1d101de46ea383c2530af11b4e06c806300520224369919f0e0d1b4e36982a101120ff406c80c700c61c7422a8be11b9a124a38ec2a107fa03640638063091a1f0c2738dcd0f8a0f3c5ec46d38542022404183fd01b2031c0318baf0db23724873854f89260dbe2a5868685430214041808701ae03540318025004e153c6dc8dbf06de0a841c381988a9f021404480c700c600642098cbf08aa380a1f0c7010dfa45343c083e1027d0c8e01183a102e6088c1918224898f429c1f6432387fa018c20a84c707fa05bc06c80c7091e124c779854b0bda0c8a263cbeb08022f62191c73d01ae03540638063004a0e9c3438323070e0b341bf81991b761f2a20ac73d01b2035c063866514f6436424985db064218e469b4023882a088c20183a102e605bc0338f61082a088c204840300460e840b9816f07fa035c2638cb71ef6199453d90d9074d131e20a8223080608941d0817302de04141fe80d9018e3da430d86bf22720e3c4d48f78882b088c201822507420ff406c80c700b2131c20a849301d6041406b85390a82152c36981d1020a153c8a6870103f207ec0d7839714f63b02369c53903a203ac01180d7018e00642a7914d214a1c0436281f903f6491c0d1839701560c9469889b91f31153e1c78bc12075131e0e880eb044610242018225074204141fe80671b3e15042a584f3098e153c1c78fcc8a9f14e40758023018e019c00c914d0e0207e40d180ad0156115c7e78cfb1372437a263c3a10a8214e40e88225020a088c0338eb71f9a06bc556838e882b074407581050c3609e417286bf238a44e4890879507c60f8460b43a1844a0484032806302ea3d0c2a3854f082a088c201840700460ff40338fcb209a0e843ef8bda882b105483a8222882b0894090806500c605d4111822507fa03640638493020a03540638063004a006429c85471cfe077c23184c3071e1bc4105877b0f9214840cd8e05035613f46e58e7d08aa02b20bcc041020a07444938dd082e705cc1fe80d9018e2e040318225024201940bc438f83be26ca111c3fd01b2031c1118b81044a01941c78063024205e21e4c2b3012d0e3e1118415044a0e3c034806700ca05bc5ef83c91e6e3f44082861b0d7e44e45e0903e879301a40338065081a3cbc7e481050c361afc89c806900ca3cbc5e09038871f0e947a042cf881e35ca111c415044a01a41118f6f0ec23dac1c78ef3059e01a465d80630dea2e1a1c7c06900ca3c1408280671ec600ec02c8eaf010603941c784c70d9e025c04c82ab13123d74923821d0d820f2435644c780d201947828105229a131a1c7c0691d5e03940328f05020a019c7b1803b01ae0354063802503463aac0cc83611ee607741788bc1220e1bbc13a81a11eba0e3c1cb831d05560af47b2806700d23d8c11082eb01ca020c02c82870e321c7435786d30f160f261e48f748ec30894034806504463c1408280671ec6105430d86bf2272131e5e08f7282e70894090806500c605ca209c0d5018e009400c81bb1ce202aa111c22303a2019403481d51e72089403181211e8615040ba422387fa0364063822309250f2e13a8f9a8447105411280eb0076048406380191b861c048e28071044629041e58cbf0f96035c06380690032) (ReplayFast.packedGroup 6 0x3bb61c08339006e3bae0ca8374906b008c41a4339866e0ce401b4ee7811a022c0e44ee18abe08e25b8c37706ea023c3138ee0878b2dc41e24de59bca1162771c0f709252dc61c086390ce60cc432988fb06e6064c77182a316e208d2771c33106e6037c17f852f1ba13b8635090bf06ee3b7617f86969dab0cc43298b0d06ad2dc6319862507022dc2763c127220207e21e2c52d0789319631c8673066e157c31a44f98ab217c463243c589f20f14761ce5d170513e628084f89d83172433643c589f20f142808e158a162c0a432c1330c2b13ac25d43c5878a13e432b85e91c1e11643548501014e17a44328e14867b125c30a833c89f32e5c27c8b6e8cc7090c19d44f9972613e41e28ec70bd211643318e0e9c2b022c4828d45036e32ac25c829f20b5198e5ca8d9716aa104c6af8b8f0a3a385427d8f5b036e12ec25c8663187913e61e28ed51d8e18fc2f4845909f23b026fbc9051a8a06d465582f7030913e63d287a30f1a418c2f484f90ab63b0c2bc44f99abe2e3c85b84f91bed3b5632b86a91c1e3b1e2828b089d8728446a24ec18cba196c2648eb98b62313a75bc5ab0b4e11e48544eaf8bd22042707c6390bd235a21e2ce5d078a0cc41c086390ce61aa434385e92482111c06f80350e8f0a8c1b9433d867a12e21e3c22b04a50f166a283c52482383c22343c58bd2351465580cb01be467c1e283c721a215cc2108492856f0e043908747073e07c41b981cb051a024c15b4eab89da39ba752c4f5102d39fe2ad85b10aed39761c083310c9e0dcc24a8e5c9cfb17a42bc4e7b899239ba73ccb53146341bc3d28613146139d630890769ce3014c0554e6f826612ea736c50b0a022c0272ec35d1169395e12482471271394628c868c96e30dcc24a8357116a04cc5b4c15d097524861248247127d246648c8b710a0e248248cc5010a1a2462586c49506e52476317862512392c1658685010a162c12586cb0d0a0a2dca583cb070a0a2da25a6c63f0c862d3248ec26d0b5d0cfe48e833e8e5f1cbc2b649ff848a251248ec12109712336466850b0a1a23f2456c5131159233658385131239232646489ff0a262332464c50b0a1a232271fc6370ce60cc43278634995732ac1514e3b86b222d270bc33106f537e61828df89c2b37dc87b868c9c27140c2878b009957157c6554b6d8a0614245b64d698ce635a2346c5f10c8a1a32708c24520dd285e2818509142d2bfe281850f0a122bfa707c0df006a0a8a706c0f30155382e30c861d0b49382674c84c31d3d381e3bc875c9c0b091c4a04e0387c616e426a865d0f561e1c2c34b2196422cba397c72f0681380632e87a50f06432c2b684af068137e60f8839e9ac70f146b14b4f899e13645a74df78ab217c42f0490586fa23ee198837491eb23ec6fb88f50a1624126fbc50d0a262bca47dc50f0a12144447d4df580aa02b269cc5b31a7137ce86686589be3194c34c4dd99bb22e2a116c3c5023a08b48cf4def88d2434424f919e841b19cc1064c978196033464b4ded819a467a5a4cb6d09a62d226f4c5ad0cb9379e866865e9bcb11a48cf4de38706314a41dc0231075378644e88710a36213a6efc0db01ba325a615c17f18550cf6090833c890b12140704ddd8c6e1a8c3434b2189a62c826ecc4cb16b9375e0fe80e09bab0f1c8cf4dd38d421a526cfc5590c821e7c6cf449989322d2a6e8c6530d350da686183689b9f0e2c5a990c106d1373690990cd16a5372e32885ae992f0aa401a919e8f7b325c3de4dc98b7625e26e1c4cf09b62b326e0c4db15b936fe1a88dbb83d204540cd4db9847615e26dbc0ff092536be6fc865e9b3f1e9432d4d978b923dda6c2c5f115d135ae101835f075d357e2f88b8e9aa717c459c4d238be228aa55ec4d309ba2af22d6c5ad0f4933c628e8b508db717c436d410b8b7e042a65fc02104b1314e31b8c52995708a42bc4ca784a215e264bd21916a532560f180e098db01746364c9386b20d32648c38b236d320e11782fd055131a620c85af0ba5305e0878138959f135c26c84cb159d2e1e0f18218942b13642658a148e7b1cf45c34a5b81ce296a0b9c0ef02e50e8607383a098031a046784bff810635aa5fcc05f19552f8e07581f897c3077c6004bdb85da487a5d5c2f11755010e0218faa97af017c6e947d58faa36ba0c8c1db03212ebe07b8c82974f16cc6494ae78202325a571c04117fd13fe24e84fe8d7b0bb435e47a181de1e823cec45d0f39149e0f085268f3701843cd472980721ca2301c1eb0c052ab60f5819a952701046e84a6d85f64222532c35f1a45295607b8cbe9483079c536492d81ee24b221ec05d08791e5e07c8796937319cc0cf8033221e26ce06e919f012918163508d6e8b1b07ac30242a18b1a0a824c4c04d1aa5249e0f5873e8eb30bf43ac49138b0a1aaa47cc085010e30aa467c47b05fe038245ec121068122d6198834e915f00c400e8258914b47f4000800f17c5228e07686aa909b18cc1a94843a20a01ca420c3b907d11fc615684b48fdb11d417f86068d57427435547df8442357a3e8c69f0d311f2e02b81388f8f140c3e347c9a05640dc2ef8fe08f8f144428788f88c9319243218647174d1f1632a855b0b491f0e5738c9115c51f0602684251aa51e5610e82f104c51e2e0788bd68ef708a412b47618ac600da36dc63f21ba)) (q (ReplayFast.packedGroup 6 0xc6e18d831901c13d5e2b090a89eab194430086969e9b03fc8f44f4b89ce12da64ec2fb19393d1e1be83ae9e83032c8ef4f218116024422c4b498faa39cc5a48e809de7117c27e90a09dbb1894313811e81e303c40574ed98aba15ca76ac6310c460d42761d11f0d8116862d0863495730e1410781ca956b2ad4284850f157139e632a85aa8c93157c12785748adb19242b642b585220ad271dc32b1c7539de24f84b89ceb39d452e8505149139d6280850b148d397633f81ca9caf0e2c58f4e4fa01a406c345901e9c770e2c1b54e11818a034418e4a2f8d0e28bc0e34e0181923bca6ebc0db22190a9e11482a69a9718c42b94c0f8062303a69cc55d0af134be005878096ff041409f42958bbe0a524d9c035006226cc86a4b7789ce12ea5b6c34f02ba0d5a5b4c38b07392d8e86291fe9693100473b4b43a02240b4345903086d30a441b44b3d8caa285c31a4abf807601ca4d3c9a71c423b647c34a53848647fa50bc33314a5269e50b89a694a70cd401b448d88da123250fc30104e10f8631f83e0942f09fc1398e32941b39a47f982791f89282e0e581c903fa43524ebca5323fe282a4eac633069d269e7d88ed91c9d229603088a4931b07b41a64987840e375a29fc53f1f6209f4727494586ba0d3a1b4d1ff07160da249cc80716a51ef610080e10142352a2b6c64116c114fe13d82851c6512a63de90b6856f0adc2648e6f056e12a449c856d1676133c5b144a9856e12a44a2853f1392133c4e8453f8a7e140c4bec4cf169514fe3cf853f12f1251628f8939856e13240c186a30c9e3c42254c38106621c1c0c1869f0bea35bc26282ff095124de49b84db099e2b2249bcb1d09aa2afa422c4530d0d15be2b7833a8f5b155c697479f8c7e190c5b346db849239e2347c28d0db50ade15b868f1cdd1b6e21585e4895312a414f468f856e139c0c145e18aae17822dac5b51745126e2de85bf12cd0ade24e82b68933126c24c44a9804e0a8a24ec1830d4e083c1c081a8856f0cc4347849d056e1e143cf877f0492140c5a684a8856f1b6c5968b41167627244238a07056e2c8a36dca8d0a062a7a24ec68f0306214c24e87850db61e7e2818b7c8f0b140c4ec46db8db61dfe2818a1a893b131459688450a0a127457b476d8caa169a397cb2d0a0a2bda347ce5d0a3d15b659e850316fd155682e868e89df193435184ef0b9a199a28fcb830a062cfa262c38103260dd224ec1830d3e0e0438385f51ade0bfc14f447f9dba0dca14fc48708fe03820c1c18316860a7c78981838662060a184c1330971060e0c1830917250c3e73a856a86131dfc2aa81830aae1e1431f810b12721dfc3c2863f0aaa092473c85bd03061cbc4328adc856f147424e82490c7e155c32e8de90f4a1e8c90c81210f061e7c831876d056e15b4196832f0a3e433c2628309061e01241c6806113191e160c18b9716d21cba3b0c5610ec11dfe0c18f468db7092425445558db615540c1872f141a135443289f88db7060c50f85550306269c5068643128915560c18e5d1445060e28081828a7f155c50b44dd8f0a15aa0c1c4dd16da286c700863f0306134c5a48557021625f20c1cd45092a38ec32a818313ae2ddc12485550b6641b469c41838c7e155c085853f1e8209240c186db13a914fe2d9898689bb2db450d8e010c7e13744eb8557126d13767078b6d0a7e134c26e8865159114fe50d82491c022db431f8a9f0cba37a43d187ad24320484831877f056e2d2c28d9201073214fa49bc10b126d38063978b8516d30e0476a865302662da479b4b6d8a023b0a50bc5bf1c211cbe3978a1716870a7c5c44a178e5e0a7c2848b3493ff1d2c36547858f0a3c824a2c94513fe16fc7a045e3851a17bc2f1472f96ae2cc47a38a171cae2db428184a90c862d0a254ce01095212ac3974a1796ae285c5984f479cba2e527a1c28d05693d0632c906b1a113ce6236852e93ff09244ff4f3786622c3445a4f3396de140c598498592da14144c240a7814e072a6afcd5f172d38161248e049e63145c5b34f2582fe0712532ca650c4a3c92702ce05135d3cbe2808b84830714640c14f25826613b425b4f238aae178a789c50116e93c461ae866a96af14245ab4f05a0ee3422780c14f02aa071277fc4730a5d121623a8d63233d11f623e848485b301a416c4ef597620eaa779c0dd09193bb632886969dd711a49204edb89ea0d7c33744d789ae132c566429f9cba0a7a707c509165937de1ae86689b83156c63dc5e90ae531961ae866c96af14045964b29806200d42514af1806a2d5a1e2c68d171d0a7e14f83c515e11c6610f86af0e320a1a57fc55b0aed2bce1c0837495e32bfc579850b0a022bc2579caf30a0a2ca2560c6390ab631ea55acab50a162b02592c5e90042029c6f24b1f861a0e6a567c0c501a6124a55ecb1f159e2af45924b578062128c6324b3386720dca58fcb1f1b822d5a58fcb1f166613545604707811a0dd214fc5e9078a37dc3838edb053d2d5e56f84cd16ad0a7e2f483811bca383c04580a70c4e0a7c1b94e0f8bd23794707808b014e31947764b25964a13445634cab8a3614645a5429f9956035c14f8eec9c1f0e043198eeb094537de2f48df70e0f00d4010855d0e0d37de70786a90bd237dc6f249fd93fa28826fbc3591bed27f6285850113f90dde046808f06ed) (q (ReplayFast.packedGroup 6 0x12421bcc08f011a0cc41bc43559d16159c74b425784ae16c444d864f018a006c03f84f518c9096e047808d1c2d095e047808d1c2e096c12b8b730e8a160c34480d10116006c047802d011a09c412c8e1b1c5e37f46de821f056238d45ed83550d791d16068801b011e00b404685b110ee222440e8d27105209c43f182591012091c8ff8dfb1c3a386c865836504f61d1212dc2570b62096c3eb8889111e207469388290716034400d802d04e21f8c12c8e3504ee388a3ebc25b04ae2dcc2d885830fae16dc3f780d1005a349c13887f30fb61f7471a47d781a200b443f88811036349c413838b04e238d212dc25716e6034400d808f005a0234198837904b61fdc2c187d70fea1f841388e1a8faf2dcc2c1801b005a096c12b85b701a200b413887d90fae092470d47f7803600b4047808d06620de412d8d4501a2031443b88090fee092413887e3063a3fdc70d4813834e07e212bc89504ae226a401c0cf0a69095e32680d301a2033c062808b0036023c016808d0b62349c70b835d0cd219f433f86a30c1214d419282db04ae1ff47238e4b1c9a1a2c40947dd803600b412c808f011a0e2c41388031c221f72409c01b005a0964047808d110220943f988131c23091c6fd83651c39225644d85b110560d6c06880c50116006c047802d011a096419282d51c2e1ff470e8e450fc20a043eb47fd8116023c16a87fd112a0a444104b739136022c06880c50036023c01685b11a4e09647138b731b8f0c9416a4b738116371c0478e49056238443eb82811ca915162a28e7c94bb16fc7c646cd8ce21b3246cc8d914ba143446b48d98a0e140446c491b923614345b951258a16144c46c4ca78bd6329a891c55f049e39f288ec5eb015237940998e768aab0e2c2aa8b68a22f18e488b511b82ae0d4288cd1450b4d444e082814092f72cdc123897a895712ac88951178592095288ac6130675444e31d8b22a22318e431b85da882b06bc20a4b2f8c72014412c822904aa1a0c34089890e560b6a502c7550edd25d631c863b165e25d41238a04a21b12045ac510b843a44061728264a1ef468454950f3890201da425c4191afd1f4e09086830c6e18ec77387d31095217e024885ea1e3130425f8d8aa1df19541ab50ed8c7641ca6f3c121242613246f350eb84920c3a7c6c247061d327623d8c9c9c8307ac1ba4e2b9f1a39047154f8d9f1a09e413a8fa09f1b3e3413f8fb6a1cf089c606505d937209fc82e46db8c7e1b6a85bc519216d3b1e08281d11d8d03c602680f0a1c7015461f50b3856603a485950e18bd215ea86ec08f05fe3d3286cc68303894336178826693ab18944ea491388ca244a84bc03f0776113c84b90cca19f113c4e250cd81ca01d2862c4130c0e11ec34c50c385fe0aa2860c46b07f142fe85f8fa71fe609cc7e250bfa17e0a0413b8fb0a17f3e5413d8f869dfb160c2c28efca15b28ec855c02100fd41de1ff83b90442119440a48ef87fe12b4477506fa0ee41bc4d0509d932a2524124893e944f090c1228a26a0ef41dc4c985b3133141de2dd85bf173141d602883c6a0df2e7c2db8ba28b8317045cf49b9807a26e2836c28500f108ce1388349046541ae01c8096a0d30e140e34fab83a23eaa77dc40708123bea832c22f0b2609c282ed22b0621414e32b85da937309fc03846d793721b5a828c4c109bd41361de845d07cd412601c8072a08f032406e848ea08b139c1ac817c9517074454591c0a07f0874132503b80a2096412990398bd615ca81bc0fb084a124c4c4848b08d21162238c471077e0eaa80fc41b00fd40462c08d890e221df42e24a3198360f9c3bbc00f002a1ee2307c2fb1b524212150c2a1046e15e22fec4670bf90c3e3bb860f061d1dde518865a8a4314840c6911f0eed40361018184a00b0d641048184989b11546264fff89fa3d22451c2e511453ff60f1808d01fe454a7efc1e303313f4e0db819a8303016c0c04ec38076041c0d280eb031a3b0c0394fcf86860d2477a4ead83be12fc5bf4de188c6363268bc6e921fe04a25f1c08f05fa03825acc45d077a0f92450c107039e063243ac40d089e2d62438c53d03aa2f8a435c11515591b8e01d86e290bf0ee41ff84ad07ad216e21180fb0a82123242ac0f708d2115405680210885212627688e2908713d4471483b81da01d232ec6431a2d18f62f58810887b03ac21e803b1085088e327863d044618f431288550992434443a463d8cba3ab431e887110761424424483b8c7a1974756883b09d63ab443886250a124344424465d8c9e18f44388653114118f66f088710c7a194c280886a8c7b18f432e86550f46418c280885b0d1a217a7e6c465043a20527d9c06700ca324a6f0c6531bc1088e31284c921a2088a1b5c32b06d53eae07581f7238e01ca450c8a10a3621527cccfbd09863f0a7c4c32b0c2d3dee865832b067a185a7bcce330b0a39827bbc6551cf218c41ab4f758bd615142bc48758446212426588749ee7168c50f4d6b8d4a35aa0b9c04102e52f6e0ec8bda9edf02a45e44f6b8bda329a021c0e900852b9e20c8ae695c7039c57146498bd619224d9c6731365347e32786a306ba347a2cecbb10b393da617a923e9ecb017c8554f6380ba453a5fac1d317e90ea607b83a89ec3017487048158b0a205402c4f5d83a22dfa7adc70d0d8a3d66038800504c9) (ReplayFast.packedGroup 6 0x15f40e681430de21d7c8a083ed00de003c00991071ec53dce6da80c901b60a147498e91068e3a1466290871d11001e06d82710b263dcc74c800722a1454e0f681e71d0a331474440079d420524742800709863a7c0f38e8919da3312003c0db02923a1475082710afa07340a186f1214a1d7c3628ced1b6a102403b800707d1454606d82710b263a847b98e990afa073474e840502923a1426081430de21d7c8a7c8411d2d44d689a8ea08a4b12f46f0852522971dc43ad514988ca118474c8e9b2287105c3994f699ed23a428a0c4c307d544fe2108b80a27733147508db501d63a5406e8bf317e23a4c89a8ea3225a3a642cb8fcea26b037406d91318b26181a896c1cd05ea119489484c31d3e07ac7438c85010a3d8a894cf6118da021c893c00f1d1e0fb42be8cc89a5f33147508db501d6036c6b88cc31d3215f42c98ea308ca2fa474b4cc59b6a03ac74a81cd198a3a8c69782831d1644c474c912d1d3e07ac64291269a5f33147518db501d607346978e8b007a239c0388e870d7e07ac89c8e9f0286130c25f8e991d3a168c20b8c9a9a5f33147518db501d63a548988e99081244b403c8e9f0d7e07ac89c86b0937326e47454cc59b6a03ac8948e8703d63a7c2339107039a016c74b9249198a34bc35f425d81d60e64142825d072544c606d85a3198544b607581cd0192036c20484c308c6229417382ed1d223a3c895c2bd064144a608481cd1b6a449e6628e96886b042404281cd0869441e17a8e94a1e333b46da50e581a63a5484ac2e705ea3a44751810108de451283cc0f905f206b60d68e929bf73a5c1dc8dfa898f131c0a15073883642ac83c50119d160d548085065881e3a5a50cc1dd00ba00348c091bb239e0044134400d8016003450c503f85c20be474682211fef09a48848d649f3b09d481f4f9787321e0437e921703420d1c5fe888d1d0a0d847438f63112a040c7254f9185c60ab41894f8d83a63a527c2ce9b08e23a627a2c3fd01c603ec20c8db520da3a8200ac013002a04fc88482649e171d6c3ae90a521f204fc00882649db73a5c07d807f1db63a642c78ed39da61d6a76dc0210f4d3ac600d80c501a642547504e5b80c603e40704e4d86c2392e0d181989c93074c17387809c8f021c176918084c738d41318e4582aa3a4a71ac15d1d252576881826685d70b941758e9121ca3a3a4abcbb10f4d098e74a8e890292019474e8263018a032c08080fb1d2236d40be8399068e0d641ae8e8d04f225844ac84d309aa2574244895684c7052403280b908b63a745f98bf1113636d40be834706960d1474682631d323bd45d8857d1476106474b8ea1249209f435f91212199098e05c80c108b6101c22e84651d363a8c04880e105fe0bec7478e91044209e41318e31a20601e2717c3bf0f4d38b613a8e2b9d260d1c7464e2380e2388601f8e969c3f0d1c7424e1d85c20b8c17282e91d1e3a348328ea29c37055c74e493b9d1e3a2c74882d5055a0a0449d4e11874a3a4a703ce851bfb0d1c7494dfb8afe3a5c1aa840118e6381c2e246b190da3a1a191c0871cb5000613386b1224200041914df782d63a4a6dec27b04e609e47508e8b0e2e36d202cc58508ca45f48e783e7002a0162686ce9d19db05c47494c7988063a5a62ad0b51d3530ee82f89a097171ccc74d4b73816a07747428153158701e46da4a0da20e3a124c8c381039526061dc8e9692ef3a4c4bac15902ba36d42038e9c91370564749458f8b0a0ee423283ec8b13163c2c440a1870e02840e5489581d607da447c37f06e522261cc8bd4910f338c62a8cdd107a308a440c3b918e521fe23c887e889318e4224487f9ee6168c01a83aa90ef0744260814289df021c277483d898212aa389c0e50e2520a60298138904f12ac3fec6370c76209c3fe84cb09a628223fec8270c6e1ff44ba48278c7218dc4138975099e2e2c1238990904f18e431b863b0996134c4bd482592ee26542678980903b130425e8c78903731bc6c38c3b21e212aa404c47907551ff62678a228fef46ec7b087f580260f923f9c7f31f4e3f1413a8e688fe71fcc13e82771c411fce7c382831c651fbe27986668fd708142a8453f8a7e28323f0c1eb221d1f6613b827d1c591f3e71587e10fb21f3c71587e10fb2387a3f1c56715851f867158281050609dc71847cf84f6386a3ccc4f30a59034e0698d0d10d2141441e87991d5e1f3a3eec6090f891f3e06987eb0b76221a3ccc83901a6170c3f5425789ca12ea10cc5a720dd034e44d825701a600bc10c83aa89df0bb47b1421981a600bc12b90a90b623b6c10c85b109d2193463242198f32193427780d1019e0314045802b0036023c01685b109ea199c336867d0cfe0c9416d82530ffa1f74505821919da1f3a3eec08b0056006c046813902c2071a3ccc2570b620ddc069802f0cfe13d43cc44ef84ae034c017889b215213bc1d547db8bda41ca35cc6270c62169212bc25701a2031444d87db0fc21ae41928d148d731fac3ed80c501a20c74141828500b6024404580810036023c016808d04a61f747ca8f9d1e8a3e6c7588f9104e20d1c22e83bd081203942be8f0b1f2e0f9c0eb82ed0d711f8632785b10cfe37da3eec0d1018a006c016831d04a61f623edc5b11a4d1f6613e828505063e1212bc2571136347c3a287d78bd23c823a2c0d3018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2414386bd03a60d847438e4b03ed0a4e17b8292907709e441d479788f2001c17d8e5b0036034c3cb8ea0926b1094080800700c63ac44738ea300fe008483c8e8d126a28ec74c49359bee3a241fd8e9f03aa226c74284c31db5239e17d91e88f530ee423283ff0afa0f9c3af86c9007e1fd474487a91d1a09a46de8e908f5300fc1dc846507fe15f41f3875f0d921ea474888a781da01ca3d4c3ff007e1fd43d48e888feb03ac03942698afa37dc6da8e8d05e61fd413a8e931d16328415e8e8f044205547428e97098209a48bd858e8feb3a34749908905ee3a3c83b8e968f2b1fd41c7429585de0a52238c2fb0c0d10166648e8c87f7343407d846d04623a646fb8e8900c6001c1fd8ea101a6101407084711d2203bc3ca830105fe3a547468e8f03a60e640e685830f121c343818aaf03f51e567488ea101f63a6475188231d160a046fd447180c611b407d80071d42034c0708e99228a0bec7468efd0b5207344b243fb81f611b41188e991bee3a24031800707f63a4475880e1228a0bec7468e951d46074c44d8e8509823b6a1fdc71701f611b41188e9900c6001c74b83b907fe11c474d809101c23a4c70e8df71d1203bc1828e8b02b23a140e884c10f2a1194751830105fe3a3474782d504e60fea3cacf6107c911c61188e991d2e0ffc70e8df71d1203bc044845d1d26056474281d109821fda1fdc2ad126908c652580fb2155081600382e105d2396c74841cd84ee09ec745872b1d21003e87c87de800f001c74680c9001e36d46fb8e89039a3a8410282771d263a2c0b8882302b23a7420d82311d0a3a643ad90a510ed08160078db51bee3a242388e9d07f61bc43ca8e8510ee3a6420d82048f2b003c2fbc89b1b6911c600790f087f71d7c1028231839a3a840078db5000e3a341fe842308363a7474c8e970b06210425e84c108e23a7a102c00f1b6a032441181cd1d420d5482390e1132507360078db51bee3a240038e8d17e62fc41028e9105ca03bc0e64205884a037406480db064229ec249843f208d07360078db5084a0fec74f8143039a02140058e8703d23a14102823087f70fec238c1ed1d090fee0f58e871d2a001c74683fb040b4424102414388c6050c74c42059d2a001c746800f1b6a1c5c745821d084a036c3ca826904e615f47498e9121fa29ec6b585d8839b003c6da80071d1a017c0e683df214a226c74282051d3e07ac74a83fb1d0d08160078db51bee3a240038e8d1d2a08147b24231801e36d40e6813f040b12fc686400f801e3a520a1c46708be3a8c2fb8e9a801f08c475080071d1a073406e80c901b60bc40078e8503d207b40f28e871d3e3a2404280eb02863a4423888a70dfa0812453c0071d1a017c0e68cb10f023a6c23384631d463a6420c85f7877e186a238c39714f5050e0078e8503ca3a2407581ed1d3e08c475080071d1a073406e80c904f20e640a1820583f614e429e849308423a720a1c00f1d0a079474480eb03d23a1c04281ed1d3e001c74682f100be073437e87030f023d6c231857d040a3a62007c0071d1a0bc40e680dd0192036c5f98bf108e20fec00781431d0e3a240f580eb0f223a7c4ad8e91097e130c7498e8b176a43f474e8e990596105c2a74471800e3a3417881cd01ba036c37790a5034243e4238827504f23a2c7488e93176a29ec84482bd072e3a24747839301d6021c11087df0d1217dc2be90851d4511c60038e8d039a036c85e8795111603b47458e8f1d220a4e15e8bb48463001c746827d046203ac74481e503c63a147438e95001e2eac85280050d8a01ba118c231000e3a3413e81cd05263a642c1840914620bc474a4293a16a3a6c0038e8d04fa0a4c74f823108e21ac69248e9688e302240038e8d238a2fe474a4235846a0aa2118c0071d1a09f483280b905263a7c2318e99046210d635f80788527001c74681cd03da3a1485e8e948463448406080071d1a08c42be8266846302e40038e8d039a3a541028e9f03da42f4742420588be11c474d40d581de03b47448df71b69033e174831680df419403b400f83ca078c3588e84800f37f40378e85001e073406d8db5000e03ac4738e9d0526050c85286c500f201c42088407007a3a8474c8d711d1501be676806e800f3a2474a81e71d3e078c743800f019e001c751886d08ce0bd43778435034203b47b440cf9d123a540f18e87001e037406d80d5019e08c41178e8f06f60d941028987129e143445348e791ce3a8c662913491cf36d48a488e7007a34bc74548e7801e03ac0e688e700e2002c46848e780b6003c0e680eb220e44ca149cdb5001e036c74e84bf09823a7c74c81eb03ce454c7438e891d4203ac6b888e7007a3a2a037cdf71d12003c0bb83591d2a41e4748839912bd003e0378e851136003a037c00f00de299c2c985971d463a646fb8e8901b63a5489680ef1d260a4c7484a6784da3a8483c8e9105023a2c218c05104b2156c81d406f8192036c66182711d16007c03f84251d420a0474984311d21003e06d8db5001e330c745827f1c5a3a44742908714f5003e7b98ea11b6a016c0e6857d0b26165c7518e9908ca003c74281e903da079474a8e871d3e3a2417a868b010a03ac533400f9ee63a842c98ea30b2e3a642328db5001e3a7c0f3806ea10f36d4749827f1d220e94037d13b1d11003e74c84c31d46) (ReplayFast.packedGroup 6 0xbac08c91bb1c8e449a08cc1d91d0e04745f98bf101aa3a4417c82330afa0cd2006c3df1d22045c74c85271d46161408c80591d0a077c26182eb02060cd400691ba8233045c74c80591d0a040c17b8e8f02320e3a293c3df1d22016474281df022e3a6426182eb02060bec29391bb0b1300cc2c443df80b23a140ef81171d32130c175810301aa0f7c6da8df71d12168475191bb0062021c747858b2185168606a80591d0a077c08b8e9909860bac2ccc5851b7a0a622c5c1171d320164742810306c23a541c782a517f90f7e06a80591d0a077c08b8e9909860bac01982790532161475183df0b13022474d8475233d0f7e02c8e8505d6077c08b882f1d310c8e08191ba8533306c3bb83ec83b307641918ea3004a00ac00382fb19be0c8c2378ea283b33a441ef80d503b23a3414c80591d0a0094015800708b6038407d80ff1b6a1e4474443df81aa045c74c803301be202414c432387be3a4406a832287bf0f7c06f81171d320764746858500b23a1400382f71d1e088481f8a3109823a7c219c0291d39001600291328647045c1918e9887bf045c74c846503b23a342c280591d0a075c04282eb02063d8c19ac1171d3201647428103004a00ac00380e301c211b42348e9f17c23a6a0ecc03103b20cd406a82251d210cd619a8298867311b40144335822e3a6402c8e85004a00ac003845b08ca118c7518e9f06023d3435a80e101f636d412e843283b301640bf8edd03b23a8419c80d51d220be449a8a7b066a0d446da83a501d63a2219cc1d91d42164c08b8e991d460c8e232829980b23a1404281d702060bac7b141d99d2a05fc08b8e9900b23a14012802b000e16c40ec83010a4e0a6422d80e111ca0ce214cc059022e05fc2d881d90602149c74281d7010a3a6402e82eb0206001c90b83df034242941c78e9f08f60a64344853685332f6c1ca8e8f06c2320a0eccedd0d721694317811e822f11ac01990a903b24294362841b1b6a045c74880d508321ac4750426988323a820ecce9500b23a140818bc083231fa40c0411780b23a140818033022e0bec17c82f71d463a3474a8e8f2152106475085810fbe43e43778bc0823344243ef411780560456003870e80b300cc02c8ea3022a1da40c880591d460bec74883011d1a045c74a80d505d63a4c0ac8db512ea055403c86911d11045e13c85f6822b064402c8ea306023a3417f8e8f05f63a4406a8e9501be04547438119022e2fcc5f8857d0b32162474c8ea104f60c8a02cc1d90322045474380850232045c1758bf317e2016474882f705f23a3c74682990e1216842be8789113636d413e8ea104d2162c74c42699d1a017c23289f101d63a241348e1a8b430a640c880591d220be4746805f022a3a1c0ec808505d61af44f8889b1d2636d4075896485330454743819100b23a4474a82f71d1e0d9417c8e8d0442037c1758033232e0a642ef879c80b338ac6de80588a471e8474a43ab9c42060202cc0d505d600cc00e803100b2119423086bd1d323a6c2be8a3b1c5e2abc1fe8e971b6a3a845fb90110d8e1c9c3bc83130dba171202cc05f01aa076408a8e87010a0bac90b87271d2a01646da8df70f423a2202cc1d900be0454743808505d646040c880df00660eac74c897700b10eae1d590a90afa0ff491c41d9822a3a1c0ec8e9483e7162c1d541919d2a04547438117020600c40f985a10df2148c23d847503223a7a291c1f30a4e04547438dfd1d1a046408b802b00622fcc5f8860d0afa16642c48e991d421dc4291832383b20bac0198323101311743ced19f1d351dc6003827b04fa3a4472d8db48c1b07cc08a8e87022e16848fa80310b361834747868917b5064674d819106ca148a3b4c8091d3116860198117023207cc36281151d0e076404282eb1bfa3a3402f852707be00ac012800708b603842d08e9f0e1a00c435a80fb1d2236d413c86070afa1e2429145a197e62fc42318e99020216646ba8f451d21149e012802b000e038c8f441f3822a3a1c0ec8dfd1d1a045c0818025005600c40038ea30b42038c070846b08da11a474c8e9f1d361a2c27e8527097a3a740f987690f3a148e2cd8e8e83e711b474f84691d3613f405c86f90ee2063429181f302ae3a22293ccb52296149a2d0cea31bfa3a3401985a10b0a160474c8aaf1d411af623284611f09168608a8e8703b237f4746805f022e0bac018859b1d1e08841b285a10d7a0a6474982ab0bbe056474d8db517f20c8c13a8c0f1d152fe601980250056001c22d846508863a6423e8a3a8b430214175919713e211942308c551d31166e1548d9105450ce608080fb1d2236d4204906c85d70bac8838ea285d70b8401882eb05523a3c1768e9485d700ac170802505d600cc00e803117e62fc419c8bf904e2166c2d04bf985c200c408e8d951c2d0bae746802505e63a8c003846f05d52f5e7228e889757078474a4aaf883228ea533c5d320de3a82518c2f3098616147fb439388ca118474c8e9b01221c3a12ec6891d12074407180c51d220c040038e95212a0e6412e83931d421cec2c991c51373330c4dc46bb83a2040c0018c851c961aea4b2c1551d11253e35f87550d820ff420c8e951d323a5c17883b905263a3c1108bd70206253c17d8ea308ca16141f3494f85263a3c74a86c50e061afc38a800714f62ed484483970556)) (q (ReplayFast.packedGroup 6 0x73202fc25d1d42034c003805f1d1a081474880f922890816102821b1d3d081612e8ea101a608146fb8e891d2a119c34587a10bf61d8c391405f84ba3a8406982051bee3a2410d8e9f03aa3a541188e9101aa017c3d0423184363a7c74a868b04ba3a84069820500c6001c07c92451d1e1e2438887410bfa177c7178e9a8437106c118405f80be097475080d300c600343928723239e304c1328d891d36086c74583bf00a200da0ccc2eb03310c1620f859718e20fe212ec25d126a3a4212ec25d084a03ec856425d9c3a03542d880231d46109444d8e851bee3a241fd8e9f08ce074474c84c31ec23a5c2c791291d190676003814382024512014ce9302863a4417c82ed010e3e340758067000e0d1c742802918da13bc642808d033a1c3c704402982020be4003845b072645140148ea282870bb40438f8d01d6016c003830504660a147498ea11f2e0974710807302863a5a12ec3990d7e097439b82eb86c22ff20a1c3fd0806050c74c8e9f0b2e296212ec00d000e1afc36287370e06223444a8e4b1d0d08ce7c68e9101aa001c74a839904663a4c1a38e851c461aec468423381aa0d845fe873b238a388a0f7c34702f901e613c80d5238a01e20c4ce8503ba2832015c4651d3a0ba406a840700563a3c04381891d1a36f448941899d3a101c74a83471d0a13040ee87f680570ba406a802b19920baa08cce8f03a6391a015c40712261012011c1ef01f636d408c8e911d4211bc749802304663a3413c82e501aa09742be85911d32062474e802b053331e4355402b80563a7c00783de83133a842be81ef01f636d408c8e9108de3a4c01182331d1a09e417280d50312257403c425d83de03ec6da81191d223a842378e93004608cc74682791d12035419a83fd031217643328e9c8467032c2c9860b068e097474241ef88de3a84003823302323a441728ea103de3a4c0118e8901aa11bc1918e9d0842199424985d90a8215f42c88e9f1d3200ac0ea829909860f7e0ae8e8486473a8474981191d2207bc1918db500463a2406a8189066b01e436387270a450c8e51e8171084a008474e81591d2e186c7428e9907fe13044b141ef88de001c0f782eb9b7a3a32011c46f000e37dc07f8db5004609e4119ce8d03df0c042c98d40804708cc74e80d508de008c0f78e8f0d7e28747468301226108ce07f846f227d07be6fb8db500f206262068e96804737dc6da80ff08de001c04782ff21ba062403480231d0a3a641198e9d098201e424081ee846710847bf41ef96b23a6c3f6857d229d0466750846f17e62fc408082fb17a6046424781d99d26040453d83a70bda0c8208cc5931d1a24d46da857d07fa3a5c01f8e9314da3a2474a80eb0fea0bc435f894f22423e7474540c19d2a0e5c90640b581d62f5a00ac0d301aa3a44003806b00de1c3c74c80eb1d123a1400a84c11d3a05bc74940159d0a034c06a8e91000e01ac037870f1d32102405c80b5016e030474f86b508da019c74687710b06005478583e681833a1406980d51d22001c035806f0e1e3a6420480b9016a3b4c060914100ce160c74641179c223a22037cdb501d63a247228e8501aa3a4417c8e8d04fa0bec751858105ee3a3c3c491210d7e1c3485280b52382000c03740c1800e038c06980d51d22239c751870f01c23a642348059077a3a6a02cc40918e500c60ea8cb08057118c74c84190285009608088e6801f3a246da8025001e3a4405c80c100ce3a3474980d7018e2fc44ad8e8b06420b2c39e40258052001c01282fb0d6900a6006802d003600bc04880d31d363a8422e8e990b2210646bc400f80ce003a012ce891b6a3a4401280b9017e116c00380e10f223a3474a839904ba00a429c8541151607ec30580030e02168c2c991c51d323bec3fa402988b6001c29a40258602003e3c88e8c801b00cc08b8e99001a116c404400d83b23a1c02c8e8505d6040c012802b000e003474f8029001e00c4751858908f6038407f819d1d121c747484031801a3a7c00781d91d0e0094018819d1d2100c608b8e9902323a342c2800d1d3e003c018802900b23a141758025005636f414c81d1180a3a22007c02902323a3408b8e9900b23a14175800f03de3a8c2c28a191d29003e01481191d1a045c74c80591d0a040c05a80d51d220bec17b813f1d463a3c3778585001d07be01480591d0a0bac08182ff1d2a3a3c0ee8a788053003474f81171d320164742800709823a740f7803101be00a20f7c1171d32016474284c11d3a003474f8025005607bc0e88e89180a150c06f909883df016474282eb02063d8c0068e9f0066022484f8e9a8233003474f811905fa3a3c04382eb05f23a4406a80591d0a017474a81dd0f021bf406f800704663a241cc81dd03de14ba119c11900b23a1406f800d1d3e045c74c823309823a742a190988467046417c8e9101aa01647428e9503ba0bf4747808705d60c8a08dc473213104660068e9f0062045c74c80591d0a00940158007180a11b474480e103a203ec6da8119098210ca08cc1171d320bac63c88a480630094015800701c614c2006c00d1d1a00c408c80d51d220be419a857d04e1046674a8119022e3a6408180591d0a077c26181d91d0e046c17591bb0b123a8c1a886530d16215a08cc1171d32040c02c8e85071e1bc43af914d001a3a340ef84c300ba) (q (ReplayFast.packedGroup 6 0x5bc74e402f80be36d400a80291d1a3a14172827901aa244c232859907fa101c2618e9d1d3e1504847402b802a00a474682e500be36d413c80d500b600ac751858508ca2214002c0050f7100ae00a80291d1a0b9402f8db504f20354011858308121ec474d87ed1d1e38c43c44029805e0c04751801500be36d401480b1050a3a84749841908423a6474e8e970f5200aa058c2e106023a8c17e8e8f1d2a02c41fe80df01aa017c6da80b5086a021c06a805f1b6a016c00387630f0239242fc81e11d121a2474f85470a6502d61808ea31d2a017c6da846508c2119c74c8e9b1d3e10647508e9717ee1b1c39387a11d12151c08d40b180be36d406a83fd010e016c74b803f00ea1afc363872706261e8418b82ab05223a4c744839702aa3a140ee878108ce3a7c2a38a410306254a037c03d04fe01d436387271f2101668e28058805300540148ea100be36d41428e97081e259a02ccbf71d2d00a6014885d1d3100a602f8db500b200bc1808ea305fa3a3c74a801500523a24749816f0055016601783011d46119417e8e8f010e3a54170801501aa017c6da857d1d2e00fc1dc8403181215f423280d500be36d402d8e931d2e100c3d483e71d3a45f40ae918103ba3a12017c067002a035402f8db500b6001c8aa8e9b011200bc74c805908ba0ef4142827f00463a2c7498ea319860d1c174857d1d2a3a140ee918122fa31e41f3402f80ce001c23580e1005e034c750859708320fda02cc067000e01bc74f846d17c6038474780d300460162037c01500be36d40378409080e008c74e8ea3016207540ef8e8902ae3a12058c2e908ba022406a805f1b6a016c8c0917d01621e6c70340b185d2035402f8db500b6304c35f857d137101be22e808900ce005406a805f1b6a01bc0118ea305d22eac4a881810afa00f46618e8a80df005402f8db5000e034c070846f1d4615fc1748bab0f61016675185df0fc900567488007002a3a84058846b016a3a340378069248a3a3c110841900463a8c02c831f05561f7c3849197052a2e2a05ac2f90b2e3502037c0151d4202c423580231d46001c03492451d1e2b9c225805900de114c74d8e9708c2177c1dd843b01821d9a058c059002a2fcc5f88e990162008c7518115016a123c4c081d90896119402f8db505ee3a3c03784531d363a5c2ef84030876495c1f340b59d2e0ee402f8db51d2e00fc1fe846507ce1d7c36480b4822f123c21f8492822b045474c805f1b6a3a5c2018e99002a3a5c1dc80231d46119402c805f1b6a016c1f3811722fa06741928e951d120bdc0758118833b3a6400a80231d46119475080b100b2017c6da8bf317e209d418f8e8b1d263a5416582c72106124c21081551d3a3a5c74284c107720774263411788ca20547e682211d160a4c74741158e363a32060d1cf0fbd02c606f81ac80df2fcc5f883a71d25016602c8e8d0afa0054750806f01623a8c2c28e99018231145738bc9063d01be02c8e8d0afa0054750806f15423a8c2c28e99018217546228ae70bd21162060c01504d102d63fa811680df01647468015063215f4750800700463a8c2c28e9908d61c3c20c802f07e901662be80151d420be411b8cc914f60c841c182dd0bd6175453384212191005602f8db501a600542be821b00b23a340ce8237016a3a2c01e846b1d3215fc2048ea300ea11d423d86bf1d363a7c3aa8b591d26130c70f4059802a034c00385810b063a8c74c82fb05b1005602c805f1b6a019c746827d00ca005474a82f103110166069805f1b6a001c02c827d1d1a3a4c8a2834708b6005474b846b17d23a6202cc1cd1d46034c02f8db5000e0164746825d248a0384747806f0f12448435f826480b3073475180d3000e451422d81151d3211a423690e51d363a7c02f8db5077a01643ad91f50112102417c8bab12a203ac74480c1225d045617c80d302290996832805f1585097617980d300be36d400380df08b602d4118870f1d3108c620486aa816b017c6da80b50029086e02f8db504fa0a0c74682371d15073600380d30049017e07d825d1d4208c402f8ea301a6018c00381cd004a3a420e6ce8d00be3a8c12e8ea101a6018c00391e904ba3a8413d81cd1d32160c02f8ea31bee3a2417f8e8f1d2a086c3c4423180be3a8c12e8ea101a6018c003830101f647a20e6c0fb00be3a8c3cb8e9108f2097475080d31bee3a24031800701c20b8418082ff1d1a3a3c74a827b044207342be82650437473c39287a080bf0974750805f0afa15fc74c81cd81f641ca02fc05f1d32119412e8ea11d2e10041dc83e70eba43e40e68e8d05e603ec12e8ea104ce1f7c13d82771d1e3a4474582f72255073610d888500be3a64232825d1d423a5c20083b907ce1d7c07d80611bee3a246648e8f05de3e341f980d51d220be411b8271039a1924190421b80be097475085ef01a6018c00685a90436014411380370ac219542d2421b8bde097402f85a91d3211947508e9708020ee41f3917d00c237dc7448e8b20f23a4406a82810fd23e34102c2e92301073612e8ea106aa3a2c02f8e9908ca3a5c20083b907ce1d5c8cb80fb01a6001c747893b043e451417c84691d360c84155829480bf11ac12e8ea101a6018c006805f039a3a4413d82811d1a3a2c0288227006e0f0c81d41cd80be097475080d3000e03e48a28e8d0836) (ReplayFast.packedGroup 6 0x324453b489b946a2d044d18b6714fa16ec2678658912b2a9c5d28a73192228aa446ced52075215e2128856911712b415648818bfa12da29bc5370a5d21b6256804907b5217634f8f54835b082c0d64857844e10c2426cf1f1e3211cc78b482f844e3324028880704a514de29b869f0d2d20562dd895e90270e6479548098f8e144c57b480786fe17d23fbca7b01be1da22f1c6850cfa17d42f186968fd3015412c47e58a1622b23ecd05f172a2d942658b3e8f871a4c29a419983320dea35ac6b511fe143458447b988ea110a3d8c08f119d1ea625f8d648f43032c06f8c5a8f3b03b4142907117ed1e6e06480dd09251e5e28c851715a1196640386588f270df41b9478983aa077c78447799c0a252c1228247135d1dde2328be88ee313045ac4071807603ac038476788061d9a3b4c10109250eae1d58bac8ecf298401f90f28ec716d492b8b588ebb02a42f68de48e8308ec8ff473d85b216ba39dd0d10c5e39f2391cdf324251c6e32085bb0cb51c361c586f88e13156c06046f9873a48b45a946e38066008409c46dd9c32056478346d381ca290a35ec3fd00e91aee85192091c751ae6524850d11a91ad62858513123d026e073809a8d630cac1238f04813b03a404e46ab87323ca2348ca5111be048c4f742f185e20bb47d7461b834a2da2306c643159917f60968135006d148e0e785228bf7073c7614277807e09da2fcc463228117de10a90448b8b09e465645b588ba42822d9c101074d07361ae81cc831314e40c445a182022a8a2ccc08b2355165e07290488b1f11a4626458b897a37822c4c1a5114115be1ac900c8a87195c2a142f78d3e0bda119c1bd046509760d9825c8adb07a487a456b98d2176a2b0c6431c05150e31f856c8a670df45b8453195922b6c28d8ad281e703cc369452780ae431a291c0e7102513be13882e11ec5131e157906a89030bfc61444738802220221fc625109910d62028182886713b478844058bda35a21fdc35d077d0afe1c282be87eb33241b9423984da08e21f9c1211e490f7e2f6820c878718e484643bf8b9a3a921d5cba30be22ea21d3c46f09250e4e13990b2871b2a4409188ea86ab090c1228a248697303c3e543459f5e0d947dc42eb85d6340219ac2490f06432c88a856a8647051c1ab402b8056169a18bc1d103f10c4e195856e85ef194429485ff0d290bce2d98641235d0bae35083af075a327434b400f88c2003a16ccbb121510b1e3538d3c857f0d6466c42ad88c614f425e83e5140a137a14cc6510d310a463ab86c107ca02e4039427d8506159c03b909307b509de2068871238e1fd2134c1070dc5099e22f8c8e84cb071c02981c484c7043c0cd425d821e078c0cd423381e608c602980ac84432ec41fb4007800e08842de85b9173108862da8b9e84371864310843e831b011407381a719120632102cc2f0aed07660ec8fd71f5a09d474141d98fb2390c1418f8e839b13d4327866c835b0e1c0e2418983122d320ced0131fc20d947a941999bb60dca0c4c85316dd005600a8ec51d660ab475e41818cfa1a141d6417d968e146c5b5412b96de32ac5c2411b83d63bfa08cc33119010456312863306a103563538385186d033e2f6848e818317ac2bc40b58c4a42e2058c12b18b901e633e805f922a116202cc3810ce600be31d8686805718c4311834e8053043c7e9402381de081200ac0151fba0ac47d0401585660abc7c9400f8776322a003c7c3174e2bb2001c0f5057e3262000c0151d2200041738e948003001c0078e8d00023a14001805f1b6a03fc0808e890f223a42007c00300be36d40078e8b01fe04047448e9104fe08ca007c0030196003c74c82270002017c13885a31d46452407f8174801f0004742800300be119423180ff1d46003c74f4007800e3a52006c5430235001e001802300520214743800b00023a140ee800300be36d4006800701fe3a241cc91c115321bbc0d181a1033100a60008e8503ba000c071805f1b6a016c3c091810dfa45340008e8503ba000c071805f1b6a016c006800701fe04047448e9110da0e645fa8e871c9a2252011c1011d21000671580011d3200ac00a8e9105ca017c6da827900023a64131800301c625dc35540158202000a000ce3504c6000c07180cd00be36d45f98bf101fe0404744817d1d220d1c1a583451d1a3a5477a827905ca074c2be8000800b134c26c8a88800700bc0018e9900d200540148e8d05ca017c6da80d500b6001c23580050046034c07082ff1d1e021c03c8059230101e600280031d3201a423580070046034c0708e9505fe3a3c02f8db5002a00a47468279016a074c1fe8e891116440c5b9400580f202d40588e9b011200140018e9900f215f48604005805e00540148e8d05ca017c6da827901aa016c00240b59d2a07840e98e9f0eca3a2203cc0b11d36022475180031d3200bc00a80291d1a0b9402f8db504f203541fe841900f20eac75087250f26160406785fb071a3a52058c003216a3a62017c01500523a34172805f1b6a09e406a826303123a52001c02f017e098c001402f80523a34015805f1b6a005413c82e501aa0a62015c5850b06008c7514003802a00a474682e500be36d413c80d51d0a3a4c015857d005e3a8c01184090462118c74f800f01623a5413c90cd0e1a448485286bf1ab6000c41d40b18982)))) (q (q (ReplayFast.packedGroup 6 0x27de09784b893df034c2d8884f0ae527ae0b48165129927a633f83f482930d640a4834c937f034c76a8147109d26f62d8857a9373194c2958698936b0074057426584ca02bc83441ff83fe0eba4d7c5090a1e25b20c3c187069d261e868849f0bfa12ea4c0c6551d6e25de24f90d08b5316a42d384771ead25d616b87e905b525962e185bd132d149e29384b892a311ac16c493b8cae24ec0bf85bf12a222ce45985071315258e42e848892a316fc4a885bf12bf140c4c5495b9a6611ec3024933866224ca1e4c359079125464328978927724ec4a7c9250a0e2dd2015c65505f600aa4a5d1ff18c226d249dc65702fe2dd4281886516691fae1ac80d489131a7c27887eb091124d630085ff01c124ce6df8904922719542d38e7907e2182228dc51b09a60f82476cf131711226e4058634912f226c44b88f091d72bac2ab810b12cd239e29885190a3a2b2a0e3c0a9038d239616d822b0fd122966dd83568fd714ac3f5430986122292468c60506b200940c248cf8ca60d6417548ada18a1a5a452c8f31143141c56b489d93f62bb45728a5d12cd226e2838513156d225e28288ec912b19443b086348bc7194c2f147239e2a3c3413f8dea8b83435483444ef82421c8a184c30909de1704448c43103051706277830907021704441cadd0a022b5a2e0c1330c761a7c10586cd09ce15440508529019d128609085c0861313bc18483358d3a10ca184c17f061239bc2774309910613bc264813315ca225c18484a111220cd456f850115b10cd632f87a5112a0cd44df850113790c2618484ee912f2b742858aba8b8331746fc85c0912b27e428089f691230e1c0548a0a84b30e1c12c488d86021a6a18ac31505ad220e21884ee8e7b18bc319873c886304cc5bb4019803210c23d8c0190f610a2600c82889103006444045278032149a2fec0190bf90bae00c82ea840b0064102476180321d8243cc01922a9009600c802490af006459e484f803230ba426c01916650c6e00c831a906b00647fe482f8032327240ac019130d202e00c8a168f7b00643de447d803211f23fcc0192489080600c82008fcf006460240e180320382244c019091100de00c80368edb006482d471b9576141456b46bb8a122b7214fc019053d0ade1ef82b68ccf194468045f98bda378a2b7c0db01920c842b744ef958a140c56b42598bda02a416e42239576143c56240d989fa2b2206bc26d0ed9031e1dc83d680d3408c7e085852061019e3538385232900667d9801880cb18ec36640638bd643b2013c1c514aa070a00cc7e7004e00646cc806504b2199c1ae80d7018e019c03183250ba61f3a032c667106a036406b85f90ca6088c278860b0d761f9c441889d109e16ec03285f1112101960348065095213bc25e84bf1e751aee6cc835d112d17e66cc835d112e199c441880b0fce1c6c3d290cb00ce01942fc833b0cc608ec3fc83570bd618c42bc4667906a195433385cb1d51199e6cc835d0fce202c43c8a5d112d17e6033806506520d5a2e0c387015217b416f4549870e17ac6ee45438d3e3bb229bd1051ac913be034806520aa130c79f44e984fe38f225bc5e90a91126e2e784e90cce19f462744338c9e10ca1f5c62509d242e21a4c55f044e15d21a1c04f00fd0a260468c9484bf05fc6ab42259d9206bc7b8417f82fe126c57285c3132505fe57685c113410016028800501f601fa0a0c1df09863b4c2fc4005884a00140b283490276089c446411f93d60c34559410388ca0faa002c3490276089c42b8271019600145de8171111900161138857143e001413886530d36037c06d8536800b215c028822704b2040c2e785b1000a01ac08f4103800a0d2440a822710ae0144138825901a204ec11d80630205047e1d585430476097c144865a820720bc0e6888d068640ec3178c2f096e047c0bf8894800b10942778815044e215c50f805104e209642b280df01a208941a4813b07fa1124031882f039a22340b58343207618bc3148c2f096e3f3c081811f02fe00147728f6d1ff6400c25683b90982293c5dc82ad14062c9c35d8a88800b050477b904120963e04256839901de001454741418982050437486f10d661d7c5ac884d207a3df41cc80ef153a00160028a8a909b0ee44368dd51df113be40a822710ae287c664805104e2096406f80db01a208941a4813b089208ec0318425105e0734446816b068640ec3178629185e12dc7e78103023e05fc44a900920863fa482a8f8303ba021c077839909de2a2c23185390a6a4162144c7ab244a0a248c14815844e0d2409d8359084a2232409cb751013141458746dd861a27a2355c0870106022475d459d9012241a218d05b09710f6e48f8cab12610d261138425069210c4113805100c609c40a3825901a230bc81d4349884a089c1a4816511190d262128857039a089c112888d02d60d640b8903b0c5e12dc40a83db06923b3c76883991d990f6e7848f2d07323c721a4c06b084a215c1138225039a014412c888d06b205c481d862f096e287c0b58815068609c431483490aca037c22483db0b3a1b7425686ab1e051b7640986dc8b3b2ce46e48b3e87b70ff478d8f17095a01242ce8f19109a0ee43ab86b307b5205640a8f3511363b5a40acaa7102a2ac244dcaa712be2ac42dd89331e7922561d58543112a226c2f88a2d1556) (ReplayFast.packedGroup 6 0x3ef42bf8fc691cf3a044738fd4938714c481644e989d2422c71482791f3d13a67da84e91f1516568608595155d0ac67c38eb505623eba3cbc7971c79239e13c90068f2f3f2c2018fd08e4b03b417283110e4a47148e78f588b2b16545d8453191ce14c43cb8ae0937f03ac0fd48f78faa396246ac4c9081a101c5ef827f1f5104ae46a812a91af045c190451d9b0a2bba095cb55172e147409548d599563cc4095472f965a141c483422384461cba2ddc7d70b7522e657d850711ed00662a287d70bd239dc6f280550032448c48a48b7916e144c28288b8916f22dc28389c290af215c289850511ad215e523850711a91d8663f876110ad26f613f88748c3738ec30d9212825b1f5c2a28e7d025a04d4427496f92de3dd24dcc08f011633aa4d7c98905bd26062a2912312df094400c496d811e022c16e493b931238ca38cc5570d1e34222f0cc250bc23084177871892472c8c26a8ac4923703bc4d848d391a6144c500470791a6141c50d433786fe1c1c19b85fc92271f5c8918986866f0cdc488c29d111d240e2f490df21c123fe18689d0826f10842ed412f826e04bc427468f84761a3a290c0e50a4100ae17c802a898f039426348fd8d3e26e247ac55d18f50e4e172839290eb016c899427d807a09f23f7c6a30fdd1486022887483b7076c29048b181de3922292c4630a4922a6076905c914709e4451484d86ee2132347c2590d1e3dba2bac5e90ae92056312873c901739b45834201840207123f2c91b0a02141c49147dd9206141c58e47d19c820a623e3c20f1572043c834479f8ca21e7a3d0c67d0cfe0b5a111c503044510fe4498c2510f50c9e1648326864710fc28983228f3f18042d3472d82421852348ca2109b2281a318ce1315ea141459545c3969e2c822ddc62f13ee213a0bec17d0a3233c22dcc7e512da1434454459d92de144c458458d8cae2af2293c52711fe141448b45278a26141c581443f9222141447e43238a0e2c0205ac6390bd21b3203dc24312cd014603d8051127616c429384eb1d7217ac30a90db016a27ac21f894c816b014449d852709d602d475c80d30bd2258c1914527927616c42dc855b207216c449d80510b72156c63d807b016a194c60790db1d6e09b4396849504a615cc02a8685097617d450584e70d69139608c835687870e1c1e14271999209c2191c6530cfa1a6434b85ff197a14ba0f7c6910681014603d80b50ca619c449d86390b6207bc02884e50d3e1a5c29385eb0c92352c4f78a1f0645149e60790db04a6128c11544e583de28721a7c653069d01462dc80b50ca616c40108051129a2874259c5410fa1085e18d821707060ec21f7c7c70b390d3e1ac834e83df24ec0f78eaf0ab601ec05a86530ce218e406985b10ae619f434285eb0d321a5c7aa89631852436c2ff85f511ea20541b4825310ae202c136858d069e0d5c0a781c486d3015402b81ca842720540e541ef9276156c03d80b50ca6034c2d885730cfa17ac34c86971eaa436c2ff8eb7000a0da44dc80e1042615040f74369935e24ea03dca170b7224ec05a85b10ca615dc2bd86310cfa0d24456869700f60c0452143498ca622b434b830106ad081609781370409095e35390ba830f0cc427c40d78bd634da05ac93b0b6212cc0c380d70b72095c2728d1314ce02d4319849f129a00140a6816506a5035e49d81870966139c2ad80d30b620d2433e85e90bd60da430a8d13026a2bfc1f786330eda1cb421480d713f2244c21b816121a61e821b4c5eb0ab616c473f89810e5a12ea1a4c0d30b62204476c85270fba0d243b689bc8447143c5814187830e16ec1118b390b76140c5bc4223927628142f48223140e143c5004223927628142f585e90cee061c2598a170476303c86d8a77063e088c5468b41167627241b48a510662293a111c5c3044613c449d83ef04761e7c4df84cf0a1e2bf24dfcde9095e3fe41428e72830f29b452485b9096624ec2d884f1137e280c311855d129a00140c34a03927628c4501893a937f24ec2d890e1137d29de342867d14e70d6462b4a6d949216e4259893b0b6218c41998d4b0bd615dc81d90db09e22532527c4a31581292649d8a05146317a44df49f98caa09b41a749bf92e2143c4bc44b39462293c4fc85b90966059430a44b3949e292451889f90b7224ec21fc0050c7213ac4df80b5096641d430a814d087d01ee06985b100f6051c1024a678aee18bc8684a4f93f216e449d8a311492293c2d884eb1d7217ac30a90db13d5293e524893b13f216e451885b109d626fc86d894c949324ec2d889f90b7228c42bb862f09d643424dfc5b10bd609444df8572948715dc31886230aba2db44a6427184e20be416b4a3193f2287650e85bb167214245c74a2b85f22ed250ec98f0a1225e250cc0cb01be12422dcc5b912ce16ec57445b98b8616e44cc43ef8b62156c2bb865501a601ec0028db307de202c0c349af8b6231ec55a85c3135e25e250bce7f1275283613786088fbb156c32a8eb7215209bc3ee43498ab619541a480d708f236ca502ca05127527e649d855b0b6240e42d8893b141a156c4fc8eaf0922032c7a080ff01f6244c3e284170aee07be39681ef02e92836235846f0f8928162ad8a038b6215ca4fcc5b11b82122a4dec5fd1e95149e00e89bd0b623b6431c80d30ae618bc31486230a4d)) (q (ReplayFast.packedGroup 6 0x2b7438487430739270e68f850d15b91c263848a4510920cc4327883906ba347c45a8add152219ac33f8373045e270c4c38ac493872b7456684cb138529ce62e89c090fb193c352835b10fa4322384c84915de0e2c53f8d1f0e122b724f4cd1f15ba2a0468f8add10922bbc539864f06ba0e2c5228331116a27a4548c4ed14bd27a63358ec113d129ce68f8add14e62a0653f87098e12297a539cd1f15ba297c4248aef1a3e2b7456692010f7e1d2441c8967073a2c7c0fa89c10c9223ca334c64d0cd11d0e3a1906324022b32538ca2308e1297e2848ac490930d744248ac51a3e1aea475c30915de18fc57288eb13f5295611d810a8db7014436d45758aea08124ccc9d9061a262a42ec2f711fa217407047d184a2093c01b458180c2022422e9180886f1f4421b4393843a0e4c139910084f7160413d8998946b2a9449281f5171117de33983770bed28be7318e6709fa37fa228c7830e3e347422882ba945b1a9c4c1c6390d850b4e02a8a5521c60b4c84048d78b22326a06ec0dd0192036c53d842111ad1e5689c87550986118c3ca422b965208aa4a8c9c9061a2a32165c2cb063d1f564a887d491ff260c47f8a9a930b23544c283ff1ca5288e06f8da8942b42c424647478e8e066c1ba4a13819629c24c2c9851f351a8e32786a29403119c23290248d2b296464d86948c1711bc30549db9f7a118c7e1497380a2419a334c5c90cd125be53d8d2c8abf157c3178d1284730a7411c46498abe04cc4b740b191ea02c4324803704a243822afc5eb0abe093c2bc462f8c5e329c3b649718c6e19c434e87da92d7139c3b690d092831b8c4a645fd8bfa157c63d45fd91ea17f425b493d825a08120e6c5cf039924ce2f48a2e91a323f410a88d0923f0c7c0bf85db1f4115de2bb8655126523164e581231189234e1c18a7c919b0c344d548b7916e44dc49e48b7848a09244a348ad92b614bc69941ff870a07fa44bc92f0a0e2e0a43ec33122363d1a053c3850412029a409c33106fe11fc456480f80aa24523e3c73308b11d865118a1514111c2627690c88bef0cc43b045e19a4628b2259c5ed0a4d0fce32984b285270a4c80243d187a60f44540413181ce297a053c131014d00d601a8cbe86d7484c1f9836a84cb09943e390d48b730954085459d8b3a1404283891e8b3b2dbc28689168ac7190c509449b865e178211cc56304710fae1f5849a857f19dc22c4217818a085a109cee7042509f6207827c831b073c0c6406f81da01ba085c10b0d42014415f880f0b720814407810b1a6618144ad85f70d4223f4191870911a6204c32d859d07dd204e32181890a0e22aa407c81314ba042c2fb8383101e233a409c10b0bee0e0c102887d119d1d161c18379119d1c261bc8d45042e1ec22cec7a50f46215c2ce85571ef518c6875893c8bef1d1446990eb116d042e028810a89bb155c26e410b8bee042c5008a5d134517de08582051741042e2fb8b530f4a1e0c50082051026225c31f86310aae042c4b546318a162e4a2fbc5f7086218c45a987a50f062804384889792e2091c6848b148e1318c4500850f14ba14144b945f78bee1c2410288cc8bef1a9c2fb838314e5202e1ac8f468bef17dc405889700a243ac52e8940912f28d4405c5f710162802384c7090b71202e02886db14ba24f22fbc2050c621d142fb880a8e8b08141914631840a18c2384ca5d119117de09980d50bee03c40b28ab8840b0814384820514ee088c3a284c91cde225a3a2c22300a2197c3d290cb1522276c27384310976215c3a288d29523088c545ca8b151f060c35a4a8b89ce12ec09985268e8b048468c473d819a3d0439e4271870217d2102c2050a4e219411142058cae176411182710a4e1d1410249db9cea27f44ed8a5312d527d634f8bcf0d2909c62938431044509ae135827091e329342828a62912f225c289850511e1263632983311ade0d24456814705fe066229ac98d0a690e361c689f487970f2c4c28e26825f18bc09784b889cb15b42724a678d4234cc4ad8a670a5d15de6a28905199215da4dac95b1a6649d429747c7936a1702132c20f070a09922bbcdbb069908e61998238840b15dc31782050971170610787c70b812a2610a8359030929f632982ea9403286c2828a0094f303040978f7493b7276c28589c494ef172c57f488189d6220244bc8b909aa225a478c8f109aa242a536c1eb01c10c5659c8b2307c62b12135ccc904d60c52452c8a51b21268634381cb04161aa22bbc5d90aed0f561ea89ce8d73449435c46dd8dba2682502d18b14090346047808b018a03446e34a678ca6036c4564a4f943229ea4c2c3cb1c7209cc72a48958ce2225236ec6dd15610c9e02a832692d725ac4c24a498d423d52523cdd9166d25ae280850b12d5290e88781eb0d31248e6e189228e5f1cbc2888503122d28c6526850f14a1287e5ab8f328e8f036c3a34909899a242250ec5030a22242a50bc84f0af1281634284590f3603ec43c4a039e5e2e5a4fbcb411aa62cea0bec17d13ed27e64fc8b37079e0f4c58849f987a20f4c57c46a38d4619aa0bec17d16f6145c5b049f782fa2e4247bccfd0ed11f565a487d51dde23da4f7c1051a2e2dfa4f5c46b092511e623c8dd293a3156c56086770ae5147628e8aea938714b44e145839c720ffc71b457f8afe16042c190288aff) (q (ReplayFast.packedGroup 6 0xff420b80731f7a1b0435980c68583057c7af42b58bf63d22071c109029a3c3a062c15b1e1d025e07180f701f63ad47198039012e01cc69480c51f8e04047d880fb1c6603dc75a80970da6171401c80e300e60ff446b409781fe3d7c10380968543113c7dd40978d8a1c0c07f8f5f01ee3ad40808fb101c6025c76f81af03ee0e647dc40978d8246840628fc701f638cc07b8eb5007203fc7af81011f62038c06482b5012e04f415042b58346069c1318f4885532ab47a4422d8e26010c15582af045a3e1a150c4c71f0e0aac116c4811f5d081e0e98fb883fb1e540ecc1511e1d03160628fc103b23f0c064833883b303fc7af81d501ee3ad407d8e3308ce038c0808fb105d203147e08fbb00b62ffc8e28bf71f8a10840fe8d2903b22abc3998fbf17de0aac86d41fd8b2e38ca062cfbb02023ec417480fb1c66016c07b8eb50072020c07f8f5f01c610343fa86bf018a3f0c23381d50f01031607d80f71d6a03fc7af8fbb1c6600e420687f50d7e04047d880fb1c66016c07b8eb5010603fc7af80c511623ee2062c0c90196031423284611f7a3efc220829f216107660418e330072269c43a41c99892311c34341c7a1b6303c25140b1861a090c3d287af0e3e432c05882ba83270ad46878720829307241468c2a822f0cac32f8d191b5e12843d740db8c9e2512059c1ed20f502c63318341065e1d2458f89e703a6295c28483a0813b076453887ce812b18a42f585730ce6029c22582ab012a320c058824f057a0b048618bc9137610ac85a87170e6a45e437986d70dda1b643858465008a45dc04e40b18c5a18a4310862b0df102563148f6b0cf2029c2f5809501660b7204ac6790c52188405385eb1e4202c404a82db1792111485a84690e2e1c2c37a81430dae1bac37385af0daa16141b29160816302c404ad0fb012902c606d8679014e112c2f582db1792111421587170e161b6439a86f30dae1bac0308465008a0bbc3da86df2112063a053c639070e02a405380b1038e045c20287db126626cc06d82a912dd045e0588c5d070e071c08780a7022e34b41b185f521a9045e08b8675016231741c381c7021e023431c81490fa23dbc6b183711bbe32020a4c0b118ba0e1c0e3810f011a2c9442780c0822f188c0608117016231741c381c7021e3dbc0a48ddf21a905260588c5d070e071c087808d0fa223d433081170c463dac3138625014e18e414d819306e611f435488950bb1045e31380b118ba0e1c0e3810f014e34b41b1888f21a902c63ae820703fa082c05380a9070e18e401988f50aba3dbc060887908d21c5c08b86c30162052414d82708293082c35480331416052c0b090990ca622341a641178ce6282c0b0818e8163173c6db40a784120e1c0588f6f08d2029c1af85cf0d4a1d8c1d640a7814e1d0c128824f01623dbc23486390bd6045c75790050542052418d41179ede0e1c0e3822d18ba043c23485d90ec634b43b481170bee325a3b4c6731bbe435a3b1c7eb0ed1029e3a183870bd6082462e81c7021e029c50b40b181621d0e0488f6e8163082405844a184761d24250471b81d626c237cc6390af219dc31a46bb8b260c0466144e3897a138a306c5db04bd138e1ff858b0eb61d3c27145e78776113c13389ff013116360438a748b0f213c63d451d89fa076a28dc8c5135911fe12a8ce7032b065484e439d86d2094a0cac195144e24844d642118422202a151c3590aed06564ca8a2713bd02d61c286390ce21a84361407b8e860e7457689fb032a291403d823b23fe1cc43d7860d0cb501ee0ca8a45073a0a8c57789fb061222844798aed1072081423f807b070e29e405a86bb158911fe102832b23fe36bc39884c90f5e1cec32d88530b1901ee4e0807b13f506561518aef06122284479839d15da20e423f8205070223ec0ca86f888ff2284479838105462bbc18486390ca617d419888830d9a1a7c2f5847f18510a8e1ce8aed11d61c6c1518a7f13f60e745768b530f4a432c28d823b23fe291431c88a111e617a41638add0306447452f451b854629fc4fd88a111e60e745768b530f4a432c102851b148a3734090820918ba270452989668a370e7457682050bd22284479844b0c720a8c53f8b530f46418c3d587870f4a1e3431f8689058e2b743db85530ab62ba428e8aeb0306161c85b851b04b21d8c14685e68f6f0e7457685199cfa0812151c39d15da2d4c3d2878d2196228447988390f7614641c58a4506622bcc0ca82a3040a1be659285e9142d0dce14d829e85470e2c52288a111e60cc4579819515ae20e411d82a30fa227ec1a081210a0639dc56242a3914223cc1c58a4507020cc41b982290ce618e457582a3092a13e406f82ff15d2205456045199142146429c839d15da2d4c3d78749106e20cc83387b70df20e6c174846703aa246a28cc39d15da2d4c3d7874915ba1eec4b38639073a0e5c34486a90f46418c45088f315da1efc4e085eb15ae14648518a4500b2140c56247bf873a0e5c34486a9114223cc72b8a45086a1c6a3ddc39d11391d0e1ce805115d91c2611d8902873b27ec68f8add0e1227a4572884915de259c123839d10fa2b345228b6324010e764f48ae5138623cc4fd8967048e21245778d1f15ba1c2453f839d03e22b3490087bb0f7e432c285874906822aec58f812114e50e764248aef1a3e) (ReplayFast.packedGroup 6 0x25c6798cf51f6203bc0fc870122fa1c142c58fc305a611b48408f87091e0b1402584251f5e3f1485f821f049900a67dd802901ca039c1608e328053003c0148fc101723c3c0b38045034614e404b8e330a9a3d7c18b87010dfe47148d08597249202646948fc5089611ac90d40b9827e00a60148f0f0172076406acf49001e14e420685970d8a1c0c291814b1ebd02e60148f0f034602e47de83ff01aa112c2278eeb1f7d0356022818b03b102e60d98f5f008a068c007853901aa112c05c40d583663d7c02281a3001e14e40a880b981321b44381820703f100a62648029098212fc7de8fc3001e01140d18539017202643688703062e082c7af40b98276113c7df8e2f0a8e05ea014c00f01aa01140d180b90eb61b4401480991f7a112c0a8c44f08823efa05cc1a3001e14e485287031aca0c5c7a481b31ebd00a61dc83ff008a14e42c583e907ca2d647e1857d017e11947df85471f8e3d7c52d82ab0b423ec415787ed1f5d003e6798cf5061a0ff47dd800f0052068c0a8844b08aa3ad4022818b1c66059c212841b029a3f047e28fbd1e1e0ee426080b901321b3c365917d229a1e546398d651f863f1c7a481b90c061a4c42240b9861a0ff401481a302a2112c00784551d6a3eec022818b1c66106c7de81671f82053478784c10172039c6c68f5f0eb606cc85283708317165c0728ad482a30dcc00741338d221d82014c00f012e00a422a8230805300a471980970266057c7af830d08363ef40b38fc1029a3c3c26084251f8a003c234849102a2417c5b283bf0cde19b43118c7b031607445a881f5121d07462db8a3483172a5c2db8a9482a322ac61d897f0cde07d44ac4029861a3ad4007846900520c341fe800f08d204cc04b849108961c4c155834a80530ff475a85970d82468404b8f870922112c389804305560ac47d892750ff1003e014800f027f05447e0400f9f7600a40a68e33007e0c341fe813f001e3ad40c587f50a1206f47af418b801e3ad404b8029029a38cc7dd8fbf07761afc362874b0e06062c0f681e503d23f0c7af8f4910e2099c0d1844b0461062e35f800f1d6a04cc0148163027e3f14069809700520534264830d085211ac07082e1001e3ad45d78e3300b63efc7dd8cf319ea068c0de81c1036e3d7c3438f4901d609dc0e78c131f861f0c7e34163821a20a2007c13f1f8a034c014814d09920c342148e331f763efc1dd83fd0a42165c072844f0d7e1c4c84d874b055615942b38f8700ae052c3bd8f5f1f5e069c157800f1e923ec47e381e905f61c3a09fc029029a38cc7df830d07fa10647de813f1d6a0d3425e832e827f3efc18684191f7a11747dd809700520534719803f00b602241fe808b027e068c0de81b71ebe3d2407587f504ee073c35f8fc30f0211b40f682e101c104fe0298133181600a67df8fbb061a0ff4787813f084210642128fc11f7a38cc260803f069a2d6475a875b0ebe42943648d650fea3d247af81e3005104fe7878fbf1f760c341fe8fc5027e3f0414b8053009e015c75a8e331f0e1fcc2b39096827f3eec18683fd02ce105c7198fbd08ba058c1a68b590ece3ad43ad853f0fe6429409f919882c70c3420b8fbd08ba059c7198fc500ba02247dd83fd09863f0c0b181a30902030e236803f01a6017404b80eb03a23eac92486bf01861e041708fb901c20e240f5818b1e91058e18684171f7a11747dd81671c6600fc7e2808907fa142435f8755209a15f42bf8fb902c63d7c4588bd31f610a5e7e280d31e1e0c3409984c9080a12fc2608fc31f7a11b420d84c702f61f9c520829714922502263ce3309923efc7dd81a30a423ad40de817a880b3c3c7df8405061a0ff420d8fbd16b21d6c852815f10ee3d7a202cf0f1f7e3eec18683fd026638cc01f84c70a121afc89c8d650809142671980770b2e14fc3f991991d69131e7dd803f061a0ff40d185211d6a06f40db8f5f1e9214dc3fa413f836e0dc2009c75522720f94009813e8943057c719444584623ad2186c445061a12060b18f5e861b0c3404b844502ce38cc0758fbb007e120409986e302a23c3c51d8fbd1a520ee40398acd0d82130c3598fc3091a112c1ec856506121e62186c445012e059c71980eb098e3d24250830d0d7e1d2c847848b0926163c7e1846b1f7e3ef42258ef2861b3eec22281671c6600fc186807289433eec22281671c6600fc0d184a0898f3eec22281671c6600fc0d181b709433ad425080990d9e471418685968943025c225844f1c02284c43c8fbe8903111409984f6861b025c18644459f8204cc55e88e30a5a11147e14343868638ca222c8e30cae3f047dd8481088a3d7a240c15f029638cc787840d097e2b32222cfbb0a7a138c7de876b1c6610342984405982e3d2216ec4bf14963f0a0ecc14d1c6504ce04b82dd1f7604cc4e6848d1f7a3f0c20281671a522b3426181d8880b3f0c7de8fc107fe12f456641339f7610147df83bb05ba129404b83fd09d63f0409982311d6a011422783d70e9a1d4c3aa86c90b2e38cc20d814d1f7a1dc4787440585ba0dce04b846909210b7616e89d521a10dc66b28f48869b44342cb42dd8896058c16e8f5e865f3f0c0f68f3885df130456642dd894a025c0b38e331f7603ac16e82ef061b27ac69442ef81d60b7401f80730d821acc06383d71f7a0edc51d42dd807e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0b68e331f7601240c5844b029900360418017001e3b7c0ab8f0f020a00347e181df106a0b8405c8fbd13b6130c8dd80e5005102e68a1801681270e3c26186f10ebe2982022c5470921005e00b90fb1d69005e7e0800f1dbe024c02080171ebe039c0d780b91f8601147a48fbb095a03147878ec70a72046a062c11310d5011600b8f5f01723f0c0078edf035e3f0406281ed008a1b9406e40458e02011200bc0170856058c0dec3b31f85005e85a8fbb1f7a3f0400b81531e1e003c76f81a703731d947e140179f820ff42128fbb1f8a005c0d9c1531e1d005e7de83b9001e3b7c25680610082020c04b81050982069c7e181e70366363442080bf0afe2dfc4f780170f621ba4378832d1f5e1acc3b9821f10da0bcc27041b3895a01043ab875b0d661d3c1eb850b09bd069e75690a70b1502e62158163001e3b7c7e080e703aa06bc29e81f90e023eec8be858b0171058e71980e502c63efa0c6c00f1dbe07940f482b51ebd058e7e08e33012e11a40b1849108d2003c76f803b012e33cc67a844b08aa114c75a8fbb081a01cc0c586bf0d82068c0d781ab0e6e44e48d08f5f1e923ab41448b871e1e0b841cb83a317963ec47dc8361045a07841c8868b1f8d058e7e08e3302c6120c7dd817b881a01ea0b1ce331f82003c76f803b1f76103403986bf0eaa162c2208fbc82a34434039414d801e3b7c7a481ab1c66039404b8fbb04d23f04234813f8a9a1242089c9910ad9044604b89cd091a3e62084c00f1dbe3d7437491a105422a4a06cc44b08aa03647dd8eb50d9e1b448d0808301ce453438181111e9238bc0844111801e3b7c08385230a020632084c10903d60ce2086cf5d1e1d04267de8061001e3b7c04b8fc313b6075401c89f116fe0b8478781e910f1038e234809701c638cc211848e81c7003c76f80eb01c61b143818109034606bc42a8eb4821311a404b84910a7215040fc81d51f85038e075800f1dbe00ec234809700e60ff424740dd801e3b7c0d281071f8226747dd40d9801e3b7c225845515263ad2022c09708d2003c76f86f70d6e01147d887f9068901160e7809710f203547e38045039e021403084650045035617d8fb101363ee2063c2691f7503160f8800f099205da05cce2f1f79026e077899a80a704141c74039897a130c0628fc0805305b4719400f81363ef47dd8039005233cc67a846b001e014c86886250c66127c4ab82d9155e38cc1fe803f0a11014e0298f0f021a3eec01c8fc1029a38cc20680c6801f026c7de846b001e42a404d8fbd007200a41e090d10dc5003e04b8029001e120c1188eb50d8a1c0c0298f0f0a72052c7af85231b763d22029c09b1f7a3eec01c8fc10052003c29c809719e633d405c80330222044c0878f4900a60354719803f01b2142435f86c522721c0c6b287a905ba3f0c241854704623d7c2918eb481b311ac0f940d5817200cc04d87a71f79014e08981110066026c7de8fbb00723f046798cf507fa102c02940b99f7600e47e0809701720ff42068342817304ec04d8fbd007200a46798cf501720354719804f02724344312863312ad035601c806b02f502e600780b90a8e3f0a05cc0b91e9200e47e0800f0a7212fc3d486f1214a1dcc36284df094a1284063c0290b2e20a475a40b984ba00e409d809b1f7a025c0bd804f203d02be01f87f481373eec01c8fc10052003c29c83ff013612948688113015e3c3c26090510ede44e43ca8d6505523f0a057c00f013600e42528fbb1f820ffc0148539012e052c6dd8f5f1e920534719803f01d601cc36086c50d661c0c06385230896111204dc02901363ad405781631e1d02be057800f00723f047dd83ff0982120c566409b815e00e47e08fbb07fe003c241809b00723f047dd83ff0052053471985970d7e1d542c58fc310d60352057c0290a4d026e1778f0e80a73f1423587b280733eec06c800f02ce38cc05c8eb50072039405785390a9a15042358f5f1f8607540298fbf01c63d2404d89bf072e00a41318fb90732375c7d8409b81ca00e40718f49011a113c0ea805b012e33cc67a87010dfe1bf48e291a119624924369809b05c20c1c7e280e101ba3ec2071c1a70bcd014e05780530e6503661558097001e00a40b38e3301723ad401c80af0a7233cc2a685410a9611ac20b8f5f1f86033c0ea8a5b041a069c7a4810f033d02e604b800f0052059c7198cf319ea39c411885ed01723e1c01e854d0a8211541b78f5f1f863efc16682c301d6075422f80891f623ebc17189bc8173003c04b8029046239c42f68cf319ea0b441b740af9f76003c2a68f5f0a823f0c0b38e3301d63ef4201803f00e607f435f405389e2003a022d0b51f7900a67dd80291d6a06f47af81b71e92073c0e0800f034614e404b8cf319ea0114719803f01d607e438091c500e60ff42068d291f8211ac247845706dd01160148eb5036e3d240e081a3001e025c0b38fc1008a11ac20d814d1e1e123c084853919e633d422a84571f7e42047e184fd097e117c0ed404582ce3f047dd80291d6a06dc7a481c1001e33cc67a8fbd07fe011422a848308ae3efc8408fc3097a0362022cfbb0772059c7e0806100523ad40de8f5f036e3d240e780850382014c0d1800f012e33cc67a80af008a24b41648ca321023e1c7d78fc30096087c2c5875701c61ab2022c2ab0a72) (ReplayFast.packedGroup 6 0x75406e8eb5018e3ef40148581016e45f48e2925308720f3c05fc07316b202fc71940c7812e33cc67a80c681bb0eec2278a9313fe10e2063ca3b004200cc23580c50a9e19fc0dd819f041a02aa062c457019e30fa05bc017001a3efc004845f03aa0224030802913e102b6038809b001a3efc7dd83bb0012003c76f8f4909fa162437b86fb229a0514133844b089e0f3c75a85fb1c66056c3c580f11e1e06b40888d6480e3003c76f8fbb009200240068fbf015a3d2408381a509fa01c409340ad81363eec00481d5001a3efc0078edf19e633d4062853901b23ad405680eb01de38cc7d8804d125a0dbc16680b6815b031404d80ad1e1e056c06340d9889e0e82063c539002e00347df800908be07540448e3300b61c6c0d18dba815b026c062854b0a72005c0078edf1f7601240068fbf0012117c0ea8089012e33cc0828ec701c646ec0d18eb509863ef451d80330042067c05683df0155031604d8017001a3efc7dd83bb001e3b7c024800908be075404480970916124c225846b1f7a01840149181229a1d441eb80399a52056c01c810c816f06ec8c5409b9f823eec0068fbf001e3b7c00480b71e920364044845f03aa005c0628e330136031c6dd856d159a102c7e2838103e21f040e540d9801a3efc0448fbb0012117c0ea8017018a38cc0078edf095a0eec1fe841b055a3ef206ac46b13d9031e0f48cf319ea12f47de846b14760fe41e0811918fd02de08381a509fa2674038cdad0b11005e004809700e2005c71980b7017e42b47de40bf8072002205bc41b08463ef425e8fc0802f01c405b82e1001e3b7c7dd8049001a3efc004845f002e03541fe80730d7e03647de8be9097a1e547e08f0f084202fc0638fc51f62034c012857e81b30ff40078edf012e105c23584191f823f1475680d31e1e031c07040d580d63eec03d840f1a523f1423580d507f1031e0068fbf03d23ffc0c64071816e003c76f8fbb009200347df80711c66031c06c8fbd1a52054206cc46b07f22b342078fc501ab3ee42c882f51f8d031e0078edf1f7601240068fbf0012117c1fe80730d7e1b143aa874f14c23ef420b8fc10a7a321a038c00d1f7e3eec1dd8009001e3b7c03883fd0836108c7de888b1f8101c60388f0f017e3ec41708fbb001e3b7c06381071e9202340f4870f1f7a2b341ff80d4818f031c1788fb8818f01c478780bf1f62023c0638fc705ea3ee206ac15b1f81031e0068fbf0012117c0078edf004a16cc0f485391e92069428e40bf85ce3ee2038c00d1f7e3eec0078edf00123d7400b8e3302123ad44c4800f1dbe04140068fbf08be0ff420d80931f79005e85286c5229a1c0405b82e1001e3b7c7dd80490012075404b806b00e601c469483fd08d6124c29c81fb072e0c2c53d8fb08023056c71940099f763f0c00b800d1f7e002422e8fbd08c23f1c0088fc1001e3b7c0638e3300761fd436287030d821acc35f8715017e116c04b84ad07760f5c225844f085e10b475a85fb01163d240f587b101c200947d780d51f62068c63b8df51f0d031e7e18017001a3efc004845d1f7a11847e380111f82003c76f841b1f7612b452c8a3b11ae205c6be8fc500a22b1a04dc00f03e205da008cfc107fa3eec205809a80133eec0048fc7002e3f0400883fd07fe102c7de809b91ae3f12008c0091f8e3ee40e980171f823f0c0068fbf0112003c76f8097013638cc01d80eb00220bc43d881eb1e920694063409b80123f1c7dc80171f8607c4007809701ba039404d82f101b21ec2072c01700c23ef47e0800f1dbe106c51d8fbb1afa12b441840dd9f86005c0f8800f01ce03bc75a8fb10116009406cc1ed02ed026e7e180091f8e11ec7dc81d3002e3f040068fbf0112003c76f8097230227c43c0875123421bf406e8eb50116013404d81a3034a02b47a4844b03d6038417d8fb1073207ec29c876b1f7a217c7dd409b83a600347df808913e246843c086fd01ba3ad48c0875101363ec43e08fc501b23eea06ec1d3001e3b7c0d78ae3013607dc1558fb1072e1682004c0091f75004602d90e90fe900267dc82f503a6005c7e0800d1f7e02240078edf095a03147198011001201847de80e31d6a037425d841b1061038e2278a56802300347df8089002e3f047dc81d305ea0314719800f1dbe004406e8eb501ce113c87b89f081bb0ff44c44011801a3efc04480171f823ee40e982f5018a38cc0078edf095a004407380ef1d6a3ec402687c1125a3f1406c874d0eaa11cc7de841b0e563e1c2bd84bb0fc503660068fbf0776003c76f84ad009221b41eb856708960c9c7c34011801a3efc04481d305ea031471983bb001e3b7c2568049230227c460986e50ea2465c37e83d70896113c75a804d0f1603c40d182ab013626747d8801119460a547d740c580b6103407590e9015d030e0838f488173262475a4017802e3f0a014c0e701d624ec75a4017812e11b44d483fd001a3efc00b8fbd08ba0184044800f1dbe025c7dd846d084610847198fc501d6492406986bf040e1e0417080e103d607b47a48f0f034a030a00bc09708ee1504928400d802e450c0148eb5001a3d7c0078edf035e3eec024801701c6112c06c8e331a52062a014c455001a3d7c0718016801b005c04b800d1d6a11a422a813e801b005c0b6800d07fa1ccc694400d801e005c76f800d1e92)) (q (ReplayFast.packedGroup 6 0x58e5ce82de82af22dc4ee4151887a31f2089c113144105366188c330d0d047e11387e88053047c0148a0e823f091c08f4149899a01ea0a2c383075a0af43c9413f8f2e160c20684071f9104a66668a88808f25dc00c85e9026a011a08fc243139d017609083410099012602e8e7b0091017608f805d126e120c111405d8a0a140c02e8af6824f178c366405d9246120c08f4049823e012426a805d0a4d012602485071695012602488cb14ba22aa024c11f024e04a409f890b121a141402488b8827f04a4289850715f601245a24129943a1f72093c11f099e049c2838b2d0a0e149c0248b74824f241c29380491249047e08f859c824b484c534411f9cf6287a08dc363004904661398e24822747fc53441119abe2e32086c35b031d042612380d681e71cec10240d781ae263c280898a81e313d486440ef9d5e3baa072c63b1a6d032635380c8815f103405740e38fae260206ec7d70bf9036613c87248193032410b40d79166257c218897881ab120c29340c7a3fe3e2411d85530a3103160288b5281871a743258812817f18e484840b986fa0ddc32886970cce14cc0f58211126902de08f89a2815b2fac054cd8f080635fa04fc47708f1026e1bf8186813300b400d8d1504a5025e19888a481271de44cb89e1048628a2046c19519a901ce63d87d7025d01c6028865a809b01343bf8a0680bf18e406b405d890601ea026ca1b009a1404510404d88621c1a024c0190bd2139c09a89771226011e6f280ab1bda017a022c3870152052412c40419cd609e47fa40399ef239aa018c38b12e500a64a182451349004e014801300622a944c98a2513ba2d6c5ba86430cb6141405840318052004c45b8031061e26aa018c013005200c445b8255007227cc466891f07fa01042b1865a80831e943d587af0f061c7c22892250e92347415d828b13ce00fc0d8818a8073004c01490ea806318c44a3402980a2004e36e8255032a247c44b88650a3d00461ae8842801f1a1433e83ae801b032c17d911880133eec0188fc100520ff40078edf002638cc01d801100123d7c0068fbf19e633d41dd84ad08d610647e2827d1f0e00e4360859700ee142475a853f037e0ea4193853b175d00e60078edf00623f0425680131c6600347df83bb002200a401d83fd08323f1413e8f8700123d7c04b86b321fe0f5c225844f1d6a37d40d181b501862672018c029082e0042014c0091ebe00a401881b8805300a47dd80131c6600247af8097081a2e047e04031802200a48548021001e3b7c0098e3300123d7c04b8cf319ea00c455f859701da3ad47d880c507521ce47064031801a3efc0188011005242a40198fbb0776003c76f80131c6600ec0048f5f0d7e1b043a586b307b2099c2b28f490612078c0cd820b0a6100c6008809701a900a62358010802700247af816d00123d7c0d98fc11f76004420d809710463e1c05c800f1dbe041402e800d1f7e0eec02480091ebe022401486ad0dd2004a014c00d1f7e0eec227800f1dbe12b4024803107ba04140048f5f048204a401486e08063003c76f80091ebe1d34014d13900273ab40dc401180123d7c008815300123d7c0088fbd1c66004c20381571f81004e0078edf007600a40d18013001a3efc7de83bd00c200247af808919e633d41a68b5905223ad43af90ff036a1b247a48077157e041c07686ad024a3ec411e83a91f0e01544964029802600247af8011001a3efc7de83bd001e3b7c0a98e3302ae00ec7e0840705221acc7dd885f002f112c293401380123d7c7de80131f8212f40de401380123d7c0ab80119f7a00247af8f0f00260044260816d1f8100460098f0f1f7a00447e180091ebe003c76f816d1f82069c7dd40119f7a00347df83bd08ba3c3c008801707da00a437486ef0342468488f80091ebe025c0f380310f623ebc02080391f7201147a4819b0fc20074019837d1099011617683970afa075c1b283910d12104a020c1a3008201147a44041834600247af800f1dbe02340da882f1d6a3ec402080e9013101160048f5f03ce025c3d88faf001e3b7c0828a6b1f7100c67de800d1f7e0ef422e8f0f0022005c1f680290dd2494c21d85b50dde06845ac83fd0026025c7e385f30be2208c7c3803109f63d2201cc00914823d7a018c061001a3efc044800f1dbe04141de80470d5a00247af81e71f7207740188a41001e3b7c02390ff234200247af81a3036a049475a823f013d00c61cb839106c2082488740299e1e003c8898ede802f003c76f875b214a444a009c00f1dbe3c3c082800d1f7e3ef422e80091ebe3eec6948093037900460078edf1e1e04140068fbf1f7a11740048f5f012e112c7dd844f1d6a004469480931f8611b40224011801e3b7c082800d1f7e11740048f5f009a1e2c079816d03463d247e081d707fe13044ce80130dc1002600481d5001a3efc0078edf1f76012400b809b00220ff421184171c663ef40758073238a1602008c09b002e3eec00481d5001a3efc0078edf00e200a475a80e7089e2a4c06c86cf0d96145c8a680311eba016c0088f0e8053026c00b800903aa00347df800f1dbe02b47de80290b0202dc8a68038815b02b4063809a816f005c0078edf1f76012400481d5001a3efc014858122fa471405f4071815a01c404d8017001a3efc7dd83bb001e3b7c024800908be) (q (ReplayFast.packedGroup 6 0x9631e802b0ab614640128eaf009a066c0cfc6730662071c560419b83661e94865823b06b247fc51c850f146d00ae2e5855b2072066c0268049072e156c28c85cb1d5e00ac0d987a5219608ec1a08051063e287c2789057200e413c257844d12a225a20cdc1b30f4a432c2ad85190476013439683408333284422c419384a23dac1024131873e0e6c15d81d3026101c650f91ff06820484287820b00e231745184071a3fe254c19d861100e247fc51f91ff016226da0c0c20f070a095c0e289b30739002e00588b08047002c01140fd8016334a077c00b0e39026600586ae803b00746aa402b88821f1423a90db088500962ad85650caa15f41fe85cb004a034c0288a77207215cc33e86850cd20264153802b14fa03bc0048db30dba0b2c7ec87df0e221df42e3841b0a7d03be2ad85cb0ae61a1401280d3005629f453b90390cfa19a40288eaf04da1b7416582531fd6015475f80fd01de3fba07ec44f163100ae53b855b0b9640e404c82a70ae619f4334802500a2034c757802b04da06641f884410b4644f40c986850cfa06041d7927501fa45120ccc26f0b9647b43e241938dba0b2c7f58fd91fde3fd475f844f0bbe2c5a015c5cb0ab6009404c85730cfa19a433b903914ee08ec02886390caa36cc2d383f10c1227540159075030214fc36e899f129224fc0c989548133156c2e585730d0a40e432a8f36804b29dc2e58025033e066c237855b1cf240e42b9819914561a144158ff3013229f436e40258b96066c0cf8eaf088240ac2d185cb1d5e0ff42ad8565082e106c40b8e6915fe40e480e90e31d92425c227853f107e49d4012419f8336172c757855b0caa169c3e28441082e205c57f90391456438c24a8d210f9227920cdc19b0ab614642e58eaf1cf240e480e8a2b21c612546908ec921b6111c867902a8337172c20b8049205d066632a8e79141a16920c4cdb70309031634480c481cf2e1434e80e7094a051e68f8a1e818b2e1434e864b0c6e00440628a1b165a0f4c111872f143e25c415b89d914c6092418985b10fdd041e4cc8a9e818b0cd45c24011970a03145c1801100f5039e2198b2c818b039c43480c481cf039c0838a1b14c603340c4814702f32dd408b8a1a828f081411d91ff0e621ebc038411794ba035a083c0e7020e0c2450d8a63153e062c0288147165a144448b897d022d051e50d8a6309062d2c5b784d30e5a1972083c0e71436298c03d832b1d5e2de402886411de2196c09087a5219647fc11d854516fa2cb424c8d9e81cf05e408380e7014e0dfc03d8eaf0ca60cc41fa809681cf05e41bf8107061221a419881470bea0a6c073859c82f305e40c5c05102e505e608386390bd201ec0bc83810d9a060a0bcc9170a1a120c5b74107820e062c102823b066227645818a9f02f2062447e80710f4a1c7c60789991e8606620bcc50b16dd05ce50d89d921d62dd2083c0cd020e051e34f837f00a217d46b7828d009217bc32f87a50f1a2dd47918b7c820f0dfc31c85eb0d9a033670a8b6e8197032c06687bc81cf131423e40c592b634cc1ac88d111a615bc29740bb86b23514149857680a7081459285bb0a3100762558c30802f03ec00589891d9201fc411804f1f4e40747748017206642b4813846300a61b3c380801d205e056c0b68f270f123dc411281050986039c0b98ae303ee46ec7f982ab072e0b8418e401d877212b41ff81a7055a3c9c0a98f70802f01fc01080171496409a00bc98900fe007402780bb002e40746ab80bd205e05b442d85411cba070c21a81eb21a902f61ff807a81773ba476481a3044a06ac0f3819b1ea5005e03f802108da005c8549026802f01fc00e8017155a3d4a00bc9891d9201fc00f801b203a013c77480bb1ee2041c00b902f02b6216c793844b02f1005e256801714ad02ee0b6902f130e23ba029d17d229a162c817815b00a63c9a044ce7d0ba5021e3278c64810b11b4536404582420112005c00b033e01444498c250f1e48640d8400b833e002c0428089113e03143d28775035a219a005c00b110a06e43d2878d0112021c44985590bc9020e14e862e81030cc42fa827106f619fc493829880cb19c42ad86390ca6037c300826f0f3e372c2e582d88017002c0dd80648017002c032c8470a06219a005c19f03721e9438f86710102002c0a3887b158224f424f87d1101a06f43fd400ba1de09bc32983510c7619c40058d63090a427c34d400b833e01240d283970112021c0058fe70d563f940b783031ece0e647ed400b8d12002c05d80bd0112020c641849506c20dfc0328ecb1d4e0e5415291c080cb067c1628a1100ca24f4437850110b106ee0cf804903721e9460e8051010a021c1948331037e24f411d8daf06da20020d2c1a50376067c062807110a6227a0ddc82d0f4a1e340dd843e837f201447c8818837706ec3d2878d2196203444981bf04760224043833b0c2617920dfc37d0ce6067c1028a2d034b069443941bd8106021c0d082b88377207c3d28c1d11f201320dcc19f036701440d8c0490cbd068612180d6833f067c0d041ad89fe21420cfc50d033d06962808866833f067c3e641a19132347c439419f9132347c0cf411d8ce618d41ba8d63023a128a0cfceab143d063e27990c8831b13b450f418b8cae004a092c1251441061e4808a8703ea2c2a0bbc8e505ad) (ReplayFast.packedGroup 6 0x27e53d82fb0c32187404f86390c6e15aa00ec01d225e0be430c861f1b3900761d2809f003a03a45e8401d82a6107c213815f18c6353c6aa84c1003903a610483a507fa18e430f86830cf618ec34080e919aa445c12a88af028a1f2c60382ab1fbe053439481ab191903a610a83a50c32187c067911b1aa9033e31c86370c7604cc61d87fd048e170c5ae409f8202027a060c5ab20dd027e06780cb013e18e431b906f1c1611bc06780c10119033e06080e8817f0d8c30e86190cf618dc1928a2305f6003434b80be81830ff4341867b0d0201446ab80cf02e205bc060408d8d0619ec1ac808d0636080c1d740cb86b2355a04fc3fd0d0619ec340809f009201446ab8da502de1074060c16902ba331c5f581510391027e08e80cb0c72186431b83f1013e0302065c11d0202032a094c637125d032e065831901c2080c341867b0351032e31c861d0c3218dc93a8cfd0642032c006906e823b0404074ca2306c618e430e86190cf618dc07082fb001a1a5c060d06f0181033e02480511b49023631c863704aa0232065c6390c6e11fa060c637082602fe1d58db081731a2c049408789da021a05ac70d03e20e2c1b54025832618e401386530a32009412785d90eda3b6444d40738bb201ca052c0e905660c42050c31f1f29009e50f86530e5e02d41c38ccf009202844b180270c3e23f434f848909e226346b78301069235542728f00804f1cbc05a8387199e02844b1804911fa014405f86710d3e194c3ed820b091226346a48d6f0602029427280270a06214c02684ef14a1028639780b5070e333c02488fd00a219c434f83c30cae194c184820b0172176c06086cd01963d5417b885d0f7a0284198816902ca1f52065c69f11fa263406580cf01be14a44fa40c1870e333c10586710d3e0f0c18486531b4a05a40b880a117d635fc42e84030d2a363a05fc72f016a19c434f83c302f102e61fe869f017240bc2a08df0817319c434f83c30bb502d60d98055009a088c2258089017202d454f40b98366140c54680b58162035a044c7851391020634f8f5511fa0a7a02ac0b9017e02e408e8055010202242ba40818172156c4ad86050182299a02ac0b9023a02d4329863900aa006404084b1008d015686d80b9023a17a432986390ce208ac02a8252823b02e408e895b0c0a00ac060411d87921ad2064c69908f61a5a05cc3c9019202e453340c9823a02e63508299017214ac2ce40b98ca21a8434b80b9070604a4064893482533384259896c8193194435086970bfe0a64064852e817304a434285b91e4216e4524847d017104a632883590d420eb466682ea8173181405c812908de0a3a094c12901721d942378db70436340205cc0b902520e0c350818912b6181a0c4c2fb076104a6094819912b60d640c44199936a04a605c811d8c0a256c060c471151102e605c811d025203042dc412982521a1479085268253047405c8129119d047605c82f7149223f406480e1096633e205cc605023a02e443f8c928173194435090530172290c08e80511eee320c1ac819d11b102e6350874501710476699895b215d03065248651053e14ac68040bb80561762044c65700560222055d0cb23fe2322051c5c918790256203807a8103015c33883c68057195431c855b005619cc1988635004a0aac04a80810bd2156c2bc802b004a0aac0cf80958056156c28c80a3045209c40d987a5219601342ad851904760d0409080190129028e2ad80950bd2009428c82ab005619cc31c8655066218d424f8d030eda015602a8de4812b00ac01282ab1515009601586730c72156c32a83310c6a028c012837900cb025431740258ab6028c28c823b009a06cc3d290cb004a0d040908b76804b0094547802a804b00ac33986390ab6195419886350a320194012802b0ce618e42ad8655066218d405185190bd2127c33986551bca0154129826d0e7a224405540a3943e028c03886550056156c57880bb0702082c1ce8e7c817701c405d8071139102ee28888c2814701c432a802b0ce618e42ad83310c6a02060e3820480cb0194614808080e319542ad802b0c7217ac03880c106fe0cc408e8199111d0256127823880e301c40158205017601341028a110caa156c0158639066208ec33980250bd618d461e81b30f4a432c04a859301460fbc339837f0cae22f44d040a39ba2150c50a4095840a284432a802b06620dfc1f788b521de05540a781ca80e3201c015c1a50bd2156c02681b30f4a432c0158db923fd00ae0d28095014e26dc01581a1009900ae0268095034a00ac52881b30f4a432c1a08121143e029c2f4863900e20e140c08a2d06b2335a04ac02b009a06cc3d290cb0336081411d80a280bf025402f419b8bd2156c6dc802b009a06cc3d290cb014747fc0f7402b809a156c0d987a52196146411d802b0682048400c81b30f4a432c0cd402b8056156c28c804d03661e94865823b23fe2084324402b834a1f5c012804d03661e94865855b0a3208ec0d290db181e00ac5928037117a17a486d8de50146156c63d8639097218ac2ca891d08de2ddc24941a5809a06cc3d290cb0ab6146411d91ff11e100ae3198329067d0096026855b03661e948658eaf004a00ac4328519033708ec8ff88568057009440886850cfa156c31e85cb0caa0cc458689d106ea169c43284370e7d)))) (q (q (ReplayFast.packedGroup 6 0x151c65b407783c202b2021c03d07fa15f400383b9013e010c13a8d2b19de164c6a3846507ce1d7c36487f5195e058461688270956151c25e8d3e808700f41fe857d000e01dc35f875522420f9c021846519de164c6a3407787fa01da04fc27f01ad01ae1fe857d000e36945f28d3b1b0e00f413f80ed1aee01d41dc86bf0eaa44841f384651b4e164c6828043843a360a01dc0330c7218dc01d85db1b4900ee03d8dc500f610342038d728067006c01986390c6e10642ed403397d6339c6d2803b1096033c673803d000e350c076827f07fa01d436287030d8246846b686830cf61a0424180430066072429381a3178a04f41348cc7182a06d464f40338066151c0a58dab097e31f2019c03d000e350c13f8d6d0d0619ec019404399ce00f40038d4304fe35b4341867b0d0212ac0e48043046600ce1d88033198d010e67380071a8618e4341863b0d020b7c60a82b300860f544e3403b82be01ea01ac09f006a2fac6b6806b090601ec01d815f1b4900ee241854d2182331c5f5801b19ce00f401d406b803619ec04f803517d6339c01e8d6d000e350c341806b0a9a0ec46638399007618ec5468639082e35fc03d83cf07a22a0a035c06b003619ec30c8699006a2fac6d2815f082602a2056c40708c6064204fc01b000e18e434186370d02027c16f80f7017201ec24985d108d602b205cc67b0c3201ac34c8413003618e431b83fd0ba602a60038beb1a86339c6b68dab1b6203b413f803d05ce02960f084670321027e33d861900d61a6400d86390c6e104c2e9867b0c321a6431c8ce71ada36c405c8daa81331a0c3408f21199e149a035c63b00d6151c50f406b800e00d46a18beb0036339c13f80ed1ada008431c86830cf618dc66383b1007601ac3638727011b12d4155801280d701d41fe8a588097001c6a18d6d07320b9c30f86830fe212d40528d250556305417e875901ee02141ba403b83a6001c6a182e704fe03b46c7806b00ea0644363846508ba1c9c6d88d9b0fe21fb469240358c7218dc2e9403381da18dc31d81d307322f140fd8a8d034614e426c850f030d00860a88bd900962f0a00dc08d006a00cc2d8802107fa006c31c861d0c3218dc83785ab082e18dc31c906f0afa186430f863b00a20d5c59f803b17b212b45f2408d806a048401985b10042006c00386390d0618dc31d8681044e112412a811f146625d417e8051167e048c0948369042605bc2358428806b00cc31c863720de006c01083fd006600d40468099029e02ba04cc57d000e2ecc6168c39184e00fc00e408d800e18e42d190e7189609545d98c2d18720ba4155879c806b16c40038637085205a40b7805106b230b460f8c3507322ac2019c02100361a0c33d8681006610645f580350392001c6a1814f18fa18e48738d0b02c21e446634035804200cc20c8417003618e404680351299023620c84171b4a12ac42584ad02422fac01f83fd0afa023463e8175097e0ecc6d5408d800e02346a1403380420ff400d86830cf61a040198099085205a40e4809f02ba31f204fc43d02de331a04cc02107fa18e431b84210ba6026409d857d0c72095467080070d061a0404f8175017e089c4ba82fd0fce206c0a080a8817f04ec057c6190c3e0d5a054cda1107a310a04fc6390c32187c8738356813318dc31c801b0ba615f412a82ab000e0264873814f02c2316462f8c5101b20e6463340998c6e18e400d85d30afa00841fe80991872306401f8007185a0d1c00e8c26813318dc31c801b0ba615f4010842107fa18ec01d8c7518de05d4255881d0a8e1f6201dc03b000e0d1c04c8cfb003a34c204cc03b000e0d1c04c8d05003a34ea04cc34702aa00ec31c82550556001c256808d195e33bc05786bf0d8244848d087df15c634445088c02811b055431d8359068e00745468cf7073232a2019c02107fa006c00386390c6e18ec5e68bdd17b22fac1dc84210ba62f942be8033176e053c5d984ad02aa0d645df8889151900ce31c88af04aa001c341863b0d02130425583e917661d6c60687cb214a058c6b281b71775008603d9111028a18e423580352151006e6a680070c72187430c86370c7600d46958bd10036355c2ed85d3083210841fe857d1a9e355401080090b5e09e4451845d1aa230ec24187b88043001c69580ed0d761ddc6ac401d84f20b944ae883a8037001c695800d850a035a003c09f003a18e431b85db000e006c065811a800f003400e807b0c7218dc01985d7000e2fac07c807f1afe00841fb8d8f07fe36940b88d5680670474006801d0c7218dc705803302fe2faa019c0f921590036054801d020211ac247801d0152444423590c10202006c30e861900660c8493a800c806718e4054801d147600d488886370e6618ec03d815f02a613dc0bf8ce70d021f1c0018d25043e153466380eb0a8236ac0ea8d9b08be05441db8021006611ac080805b00361a0c33d8f6f0272072404c808d017d0266692863b004e355c0ae8c7d020a026407e858d05c218246d840a9803a01ec888806b80d604cc054415f882210346bf41539aee103c6d24151807e00f466d4145815a04ce09982cf17b904ce200840917b1047600e9110813f007431c863702fd007600e801b8036023c016808b1802333200ec01d0d06027c33d83af06b2027a074c5c3148d027e04f82f914f5) (ReplayFast.packedGroup 6 0x1672011c9170046144459640238b3a008c2738869130d008e01a8033066600b42b2859d09ce008c0c5403594c600cc0d987a51436432c08491fe80672dd4293859d0cae037424180ba804724444c3402180a203cc6f38544803b00041ef86b4803708a46078746801b276436d8b74801700042f489d901ae0b1c5298a62800f04b4293400580020dfc19886730ca617d404186348003002c0118165001a001c0028001001618e4341867b0c6e1a04212841b1c1641bc6c78c7d107a0722006c007001610940008007001618e430e86190c6e05646ab914720dd001e31c8637222205fc00e800b02ca01ec00286390d0619ec31b863b0d0235fc0e483ff0086363c4fc89890f8d001631c8637000a176c002800d0016109c0ac8d54800b003400380211a76369400d800d00423694000800b0c72187430c8637000a0862010c15b0015003631c8637001a0084019817f1b4900ce88880218016109400686371b4a18e48378001000e34ec6d2800b0c3a18642d380050037338c14080d6801b008400680011c16002c31c863702e241bc6ab400d801a002c30c861f083a29640b8816700360c141a9401b801a000400586190b5200144c48034801b003400080070cf6002c0b8816b02ca00ec6d38d3b18ea36846608551020a0ba4233876b01de130c40d400d800200cc00586390c6e006c211841b001a369200dc01b0067002c07d84250e2e002c00386390d061a044c4807f05be013c01a817102d600ec6718c110066330201ac681000e1a0c16f800b0c7219ec6aa8cd5029a301c0b68cb30067072c20a400d9c1641ba000c00b004600040ac8005015d0006011800b02e200d4000800d001618e431b863b007a012c019841f19ce35fc256897b141100ce01a804b095600343e981210002008c00580070c721a0c33d86370d0205ac0ac807d110e06543fe82df05ae120c2a882ff00661e2a025c03d0002002c2128da4807b0034011800b000e18dc01e8d3b19c60a040b5835900b6258201ec04b006a0034011800b02b212ac0908887007a35cc2608c6a8097000420d800a807b18e431b863b095a159c59b403b801605c401d40358002002c212800d0046002c00386390d0619ec31b868102ca308c61681c9050226542b38c388003002c00386830d0200d44d78000806b2cbc005400180162624005802302ca05c401a807b001a1a0c31b863b039600f4000804b194a2fec67181af121212aa025c00d0c7218dc0ca4001800e308c61682b3000100f603d86370c76272c28d8c41099a274a01ac02302d6002a006c023001605ac01a847b0c76009c00680991005003601a803d0242012c0d987a52196008c1ac800b00fa05640b885ef0a2a0144254847b0c76009c30c861f0d060d5c18080e11c8207ac86c8527071a120c02d800d104e275a02dc0071ace34ec1cc8cc0809700f401a85150c76009c2f7863900f6010c02583e112c9012e01e807b0086008c00580070c7218dc0b88d3b1b4a175c4c48b2f0afa164c6088ce307263412021c4d5095500f6011800b0c721a0c33d86370d0200f403d817102ca310426d80430bb60722021c6390c7616f459a403d80a2008c01e800b0d0619ec3408425039100ee0b28c40806b00ec011800b006a00f421284230836010c0288dab1b4a363c25e84aa808718e4341867b0c6e18ec3408c41039203a42df8c3a807b05940054035806a00ee011800b0cf605c42a84035801603ec1d34023801618e430e86190c6e0074212841b1aae0304005801d084a355c6a684231aaa001c695800519aa0a0401d401d8c7218dc306401b8c6e18e412f400d899e12aa005c0070036002c00e800d179a2f945e18023050200d2006c01d0016006c003800d1a76334469882830077159c01ac6390c6e18ec412400d801a002a019c46d010a0804248401d801618e431b801d02fd008e5e1856717b1007620b801d00660c0423786090046186433d86988067105c00585b10c72187430c86370065008e20b800b0b6218e430e86190c6e008c019c5a520dd008e20b801d0016034c00d80070c72187c341867b0c6e1a0418087e70762004c16f82d701ee08bc042859a803b002c2d886390c3a186431b80c08017002c00e8beb00431084888401d801600d42be80070c3a186400e802107fa105c21085ab1b1e382c6bf8d4306020ee413f80ed0b3e1afc36387550e4e0f9c82684631b3636ac04887e70096331a010c01d001644446ab80071a8635b417386390d0619ec31b816f0762331c0098399055622a200ec00b003618e431b813719cd002e01a857d0036001c019803b07fa002c6688bc319ce33740108cdb0772008c35f875507ce11946748593003a332a011c007114e3342005c03b07fa00cc01a857d000e186433d806b00162f345f58bd517ba01845ec83b901ae09cc5e385930d2e2fb423283e722fa008c5f381e10d16033c29c85248047001c5e6803d00462efc2a380ce807b074c83e8bbe801700ec1fe8033006a15f400386390d0619ec31b803d001634d46c78d6104fe03b417380750d7e1b1c8908727221633fc2c98d9300de029468d8d8b011e0bf43f383b1011a32ea005c03d00b600d4019803b00d60ff42be80070852010c6ae8d3105ce09fc07680750d7e1d5489080771af6442c67d85931b021194081800b0ffa)) (q (ReplayFast.packedGroup 6 0x1445a987a50f1a01ac021801d0a2224ac04d8928805b004c035802d005e015400e804300a22d4c3d2878d0a1e2c5404d8b1280ab004c102823b00a2013449c88f080870194038402f805e00b62418013009a002c02285e9089601445a980d700aa010c01680630a0602c45464063814e0114044405580a2004c32b87091271010e2818a50805f004c026805101ae081411d8939001600bc28289c4805f002c0288b530a0a02c4478849d1509009e037801380d6253c0358027002601540054013804e004c017805100d601345378b530f4a3074865893900862952013c0d7002600bc3f5805116a61e94865806b0306009c5128a5313b900be002806b1741004e32b8013005e002c0d987a5183a432c0358a250086009c02ac503007500be005806b1011009e0358a6e800b009c017800500ce10c40358b88805f0014033806b1712009c002865700aa004c02480630ca619c402880d70d3e01cc00785ed005e176c0648487010223f434f80e11ade0bec18085ef05fe01d416a882307e6239a03ac2d113120272039c06b06450016039852700ce009c002807500a5001612d812f000a224203ac23b004e06cc3d290cb0862044a039c06f004d00868ff823b0041011632b800f008901be00786570056176406e402180420812035c1170099018e67080d08097140c005404780a212a201dc01d166a23b400585070862249200ec06b06fe0cc400e803b0c7a2ce40e68b3f0366009c3d28b410f1a13e201dc06b003a01ec01d80471672156468f8b3f004e27dc025404780e2011c59f403b80d600742f583310ce6018c01d80a3158100ee061841313ee193c198867306ba0c5401d902880c72cc459f81b300e2009c3d18b4113ee418c85b800a80971584591401d8bd60de433980650096018c00e887d120a03942ec8ed90fa2043c0cb88ad096e01ca00ec25100ca01bc1bc896b066201941bf83f500ee019403783790c5e007471f8571010d0076339801c80c70cc4032837f07ea0de433983eb0abe01d403b801d8d52018c00e407786f2194c002812f012d01d61bc855f07d6003c198806506fe0fd41a78073801601cc2828b1880e706cc3d19063001604ac50185010789012e1bc806500de18bc2f58d390096220403285eb0ce6039443e85d921c2122a025c5eb1a720de4032806f0c5e0dfc19880d707ea01cc16f804b00ea22044c440758f9e22042ec404b866219cc32783eb00f600ec4c489a70f9e19940254073900e0a6c53d406f8bd60dfc198806e80d70dfc1988b9b167617ac032806b00df093c14e8ee11a8a09aa035c3790c5e01cc071800f00d604845d4804d0e1201ba039c5eb06fe19cc03983eb1bba122a039c37917520814128896b00ce2e4a037c5ad036501ae27690d080cb0de4198867300ca2b02033c50100150186282800a80b7406c80b84fd1e9d013e13c80d6809704fc27483cb130a23541ff8118808f17ac6cb4045805601ca021d1ff242608ec02240018002060201ec00102ed00ee0008220806b000412b4033800208d2016c001058d0096000820c8047238434688da801f13ac8688615026a25dc4328023004a24546f78de500f210cc0098359001e052c08a4025805a009427589770bda379443290d10046120c48c80f1086619fc019811f04d500ce31980da805b0094432848307f62462012c4eb12ee18548688633066e048400581b30f4a432c24185010249008e489804680231f1c2358ee28017002c011801114ca008c005801100661a94012887d06b607fc01a83850d4a260c03385c10a9200b201ace0f16dd009601a857d0016009400885d51a4d00d600580111a4e16c443e803516fa2dd450d8a630d62035a01ac00b0b922de2019c35b0d4a43241c2810d02da0eba016c0f504c900460088a9e804b004400580f1153d004650d800b1a3e008c0088865143d00460058d1f06ba004403d800b018a2dbc2968b4b025613440c6902c8023002c68f8b75004600444ec80a7019900460128011170a0aac1cb8023020e035c121894b0306298a012cd1f0015004634480e7001500360c18e7480172df4005802d1706008c00680a7040a08ec1c381b30f4a1e348658a1b23fe0cec531832909f200ac5bc400b805a2e0c011800d00160e1c2f589b905562e140088671004e0ff40978024805b01340168b83001a008c0248689002206cc3d2878d0f0601445be8b750f5a13742ab868f160500b6011800d070e0aac5c1800b03661e943c68c1d21961e0c3d18051170a18fc54f886316fa2dd418785570ad2092c38c8b0304460cf405a83cd089a126c30b400d94362e0c0d987a5219601440118173001a060c50f8a630e82014a006c9d9034200045c18b7d03661e943c690cb00460cec8ff86130652298c1c0800d16f213e40938b84801b2e0c028802b02e5002e5c1800b03661e943c18051001a042c11d8d0916f900360068b83001606cc3d2878d0f060144011871916f900365c1800b0aca01545c2800d1435002e5ba802d170601545c2802300a22d4c3d290cb0066286c49c823b0216014c0058a1e80672dd40168023093a298a016cb8300aa2e14011805116fa029c102823b143624e45318b530f4a1e3404d8b79000217ac0118b83014e081411d8a1b00aa2e14028893914c619cc12b88110915008e0118b831a3e) (q (ReplayFast.packedGroup 6 0xc0048fa3098212f439180b31f4900261aa8156800f000401f40038002095401f8029000e3e52000c047006a000402d80df006e004401d867f0cea19f400188b513aa00cc01e40018022005c0238005002a00dc0018009009a007c00c8419001a32e4007800120c2006c81a4001808e003402c8003009600dc0088419003e006400280d70026393c17081010ff2005c010801500120aac03284bd0b1600040178b5f0eae14f42c28261232e15541438fe2801b011c01b8011004610640018009001a3fb40278e60801b000c0048005002a004400b8047006e008c20c8019003e003425e8b5f003a035a006d025206a399c80d8ff107722804076800c804700440238425006d00660088017009a014400c401f800a000c02685348033011c01b80110076005c01a867f0cea19f4001804d10c2275401e4011800a015c00840038032000c02c805b0b31000e00c8003008e00d433f867d006e001400f80228007011c01b80051992000c02180108033011c0028035006e19f433f8055004a332402180190021009602a82db0033016402d81428027004c0268005004a2e5c5b384cb1682003c00c4013802600960028014802700140268b97002601345b3401f8076004200ec009004a010200cc04d01ae014c2458a19002e182c00f801d0032002402f8419084a01045d28025807216146d1401f8076017a00ec04d04aa024c015401b96be044426589f6801b09ec2c29033003a10943af8e6720361b2413c800c8033332466180470f4200d200bc043009100462458011002a01343b5801720fe262405e901b1fd603ec25e8493000e11a45e4401780222b3c00a90150032005c51e801f130e006a008c011002a4304031401b80c201745914011802a011401a867d0022018a00ac015008a012401a80430cfa40dc0088024802b013400a852d20590056026817d002a013420940158a2a01ac81180691686019c817804d002a006c33e802c8037013400d802d808e00d200ac03b0029006e33f8cc9003600b411b802280d7019c817846b08320fe2033c5b100bd0196814868b201d018e0318e6102f64052031c0bd012a397a030c14900262cc202fc047006d017626b8b54800f001c47f405b800e288a02cc00706c5015e00387f6800b1a8c0024055800e26e2029c007149d0146003860e809b238c002404b800e29ea024c8170009011e3278004808b193400240438b9a001201fc007063d00ee2e78004806f19b400240358cd60012018c35d000900be0038a9a805b001c135402b800e02dc050402789da001200dc00704aa024c05b831f1f3d005600a8b668017051c0024007800a0d7c00280f110fa0014864800b02da0014864800b0a9a03fc00d876509261e6c2358469000d002e002818f000a122c00d86a5001603ec24980df00560ed40138d2680570e0c5024027800a03ec249846909161f0415f85f911ed002e002848b030a23dc1c185ed021a314a003d10f000e002a010c6450c8e2d7a00dc209000a1a941c283ae801b00fc35e400780b628bc00d8020800b002c2808007000a10c400640259cca406400d9022804725d411387a0804340947a884fd20410046008848a800b012c002401d87fa0f9a00dc40300f50066205807a802b0f8c03d401389a201ea006c00b0a0e0032000c00109c50036000892e800f00045ca4005967e0006009802b0016004c00e800500a608ec000800703661e948658018800f007400284a5000201ac01d8182800b001c00280010fc9001e00682a3002a06cc3d290cb003a00040098007047614340894015801606cc3d190630002001406b8021002a006c0d987a52196140408982431441006e0068013066235141be8905161a36ec1ab862300361462010c63f03661e8c831801d094a0004009800500a201ac003804907b608ec02385e10cb200ec01188dc803b000450f40159182231c45d8e51117d003632b80050002004c354800d003a00542f58205047606cc3d280ab004a1ae200ec5eb0cae1aa40d987a52196029c00582050476287c02c80198a02044a006c0130032000400e81b30f461e94865863f0042287c25c84970d6a003406389fc8043004c00e8205047606cc3d290cb00b900760008027143d0066000800500262c1400ac06f143d000601084830042004c00c8b25003200bc00e8013000a014432b802b0bb200b4000808f0116340c6838ce5002a1ffa016c02f002600842f486570056176400284130032011400e8051181e15d43148035063e02dc805804b13ed000632b80d700a20014009801d005e00ac0d987ab009a00842ec88f50f5e1d2491287a521961c7c2f490c1082601ec00c81a3089614e487080370476089c1a0812100020c7c05b90011f6e0a2c805858500da278c0988aa8803300bc01080130cae00b4003800f00321f5c0158057181e17642c3402d800a0074016402f804200740098005014e01bc016cb410a2224c2010c01d000a018458d401d805a149c01080130bd2007401690db101e3792010c0130cae240c01680d4803b004c00e805f005a149a00ec013009a00b400e805116a61ebc3a487a5183a432c01780310a260084526806f14a10086010861b151900c646f8021120d00be31f805116a61e9460e8511125623a446f8dcd1c7600c46e784a70bba0d9a00ec013005a) (ReplayFast.packedGroup 1 0x620004013800a80030014008804d000e000400a805f00761064212825501ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37412 : (runProg 6 (evenMask 217) (s37412,get4 s37412 0) p37412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h64 h76 h84 h90 h91 h95 h98 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s37412 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4259 u90 90),Z7716,(R u1 Z4 1)⟩,⟨Z788,(R (R (R Z5370 u56 56) u90 90) u120 120),Z788,Z788⟩,⟨Z1821,Z6056,Z1821,Z1821⟩,⟨Z2869,Z6772,Z2869,Z2869⟩⟩,⟨⟨Z194,Z4692,Z194,Z194⟩,⟨Z983,Z5598,Z983,Z983⟩,⟨(R u104 Z2061 104),Z6232,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3204 126),Z6879,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5010,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5726 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6424,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3471,Z7181,Z3471,Z3471⟩⟩,⟨⟨Z605,(R (R Z5159 u84 84) u107 107),Z605,Z605⟩,⟨(R u126 Z1536 126),(R (R Z5834 u109 109) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2620,(R Z6626 u98 98),Z2620,Z2620⟩,⟨Z3763,Z7473,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4412 u56 56) u120 120),(R Z7748 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1861 104),Z6112,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2954 121),(R Z6796 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,Z4730,Z287,Z287⟩,⟨Z1070,(R Z5631 u109 109),Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z6288,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3294 126),Z6899,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z440,Z5040,Z440,Z440⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5755 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2423,Z6480,Z2423,Z2423⟩,⟨Z3530,(R (R Z7249 u28 28) u98 98),Z3530,Z3530⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1643,(R (R Z5861 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2657,Z6690,Z2657,Z2657⟩,⟨Z3854,Z7520,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4554 u107 107),(R Z7781 u95 95),(R u1 Z40 1)⟩,⟨Z873,Z5520,Z873,Z873⟩,⟨(R Z1919 u109 109),Z6154,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3020 57),Z6816,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4933 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5665,Z1108,Z1108⟩,⟨Z2198,Z6334,Z2198,Z2198⟩,⟨Z3352,(R Z6984 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5072 u84 84),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5787 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2485 104),Z6524,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3613,Z7295,Z3613,Z3613⟩⟩,⟨⟨Z695,(R (R Z5255 u56 56) u120 120),Z695,Z695⟩,⟨(R u65 Z1700 65),Z5972,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2682,Z6720,Z2682,Z2682⟩,⟨Z3899,(R Z7593 u28 28),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,(R (R Z5562 u109 109) u117 117),Z921,Z921⟩,⟨(R u7 Z1993 7),Z6192,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3102,(R Z6841 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z333 71),Z4978,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5692,Z1129,Z1129⟩,⟨(R Z2266 u12 12),Z6380,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z584 76),(R Z5125 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,(R Z5810 u107 107),Z1447,Z1447⟩,⟨(R u121 Z2547 121),(R Z6574 u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R Z7415 u98 98),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z725 7),Z5302,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),Z6748,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4168 u84 84),(R Z7650 u28 28),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4296 u90 90),Z7729,(R u1 Z9 1)⟩,⟨(R u76 Z796 76),(R Z5380 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1828,(R Z6068 u95 95),Z1828,Z1828⟩,⟨(R (R Z2875 u117 117) u120 120),Z6780,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4704,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z994 u28 28),(R Z5608 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u104 Z2074 104),Z6248,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3211,Z6886,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),Z5019,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,(R (R Z5735 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6440,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3500,Z7200,Z3500,Z3500⟩⟩,⟨⟨Z618,(R (R (R Z5168 u84 84) u109 109) u117 117),Z618,Z618⟩,⟨Z1555,(R (R Z5840 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2640,Z6640,Z2640,Z2640⟩,⟨Z3799,Z7494,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4452,(R Z7753 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z5407 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u98 98),Z6120,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u121 Z2958 121),Z6802,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,(R Z4910 u84 84),Z293,Z293⟩,⟨(R Z1075 u117 117),Z5646,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u46 Z2147 46),Z6298,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z3315 u120 120),Z6920,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5048 u56 56) u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,(R Z5761 u109 109),Z1235,Z1235⟩,⟨Z2435,Z6492,Z2435,Z2435⟩,⟨Z3563,(R (R Z7257 u95 95) u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z5204 u90 90) u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1652,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1652,Z1652⟩,⟨Z2662,Z6700,Z2662,Z2662⟩,⟨Z3861,(R Z7539 u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4582,(R Z7801 u98 98),(R u1 Z44 1)⟩,⟨Z882,Z5535,Z882,Z882⟩,⟨(R (R Z1923 u109 109) u117 117),Z6164,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z6822,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4941 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R (R Z5672 u107 107) u109 109),Z1114,Z1114⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,⟨Z3359,(R Z6999 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5086 u84 84) u90 90),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1376 91),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2490,Z6532,Z2490,Z2490⟩,⟨Z3619,(R Z7322 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5274 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1713,Z5980,Z1713,Z1713⟩,⟨Z2694,Z6725,Z2694,Z2694⟩,⟨(R Z4086 u107 107),(R Z7605 u98 98),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z943 u27 27),(R (R Z5569 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6200 u95 95),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3119,(R Z6846 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4988 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2282,Z6398,Z2282,Z2282⟩,⟨Z3424,(R Z7135 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z588 76),(R Z5138 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5817 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6588 u95 95),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3666,(R Z7436 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5310 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1789,Z6020,Z1789,Z1789⟩,⟨(R u126 Z2815 126),Z6753,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7684,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4308 u90 90),(R (R Z7737 u28 28) u95 95),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1838,Z6086,Z1838,Z1838⟩,⟨(R u57 Z2941 57),(R Z6784 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5616,Z1032,Z1032⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z6260 u95 95),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6890,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5030 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1203,Z5741,Z1203,Z1203⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6450,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3506,(R Z7219 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z625,(R Z5176 u84 84),Z625,Z625⟩,⟨Z1577,Z5846,Z1577,Z1577⟩,⟨Z2645,Z6648,Z2645,Z2645⟩,⟨Z3818,Z7501,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4473,(R Z7765 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5414 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z6130 u28 28),Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z6807,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,(R (R Z4917 u84 84) u117 117),Z297,Z297⟩,⟨Z1082,(R (R Z5650 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2166,Z6308,Z2166,Z2166⟩,⟨Z3322,Z6948,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5055 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5771 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z6502 u98 98),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3570,(R Z7268 u98 98),Z3570,Z3570⟩⟩,⟨⟨(R u46 Z667 46),Z5222,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1656 u95 95),Z5956,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2666,Z6710,Z2666,Z2666⟩,⟨Z3866,(R Z7578 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4611 u56 56) u107 107) u120 120),Z7827,(R u65 Z64 65)⟩,⟨Z909,(R (R Z5548 u56 56) u120 120),Z909,Z909⟩,⟨(R u46 Z1942 46),Z6174,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3055 121),(R Z6830 u95 95),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4948 u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R Z5679 u107 107),Z1119,Z1119⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,⟨Z3376,(R Z7044 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5111 u84 84) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5797 u107 107),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2503 u110 110),(R Z6546 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3635,(R Z7355 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R Z5990 u28 28),Z1724,Z1724⟩,⟨(R Z2713 u120 120),Z6735,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z4114,Z7614,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4662 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z966 u84 84),(R Z5577 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z6208,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6857 u98 98),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4994 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5709 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2286 76),Z6408,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3430,(R Z7149 u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1490,(R Z5821 u109 109),Z1490,Z1490⟩,⟨Z2590,(R Z6600 u95 95),Z2590,Z2590⟩,⟨Z3729,(R Z7451 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z758,(R (R Z5348 u90 90) u117 117),Z758,Z758⟩,⟨Z1797,Z6030,Z1797,Z1797⟩,⟨Z2836,Z6758,Z2836,Z2836⟩,⟨(R Z4186 u84 84),(R Z7694 u28 28),(R Z4186 u84 84),(R Z4186 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4399,(R (R Z7744 u28 28) u98 98),(R u65 Z19 65)⟩,⟨Z808,(R (R (R Z5393 u90 90) u109 109) u117 117),Z808,Z808⟩,⟨(R u104 Z1850 104),Z6102,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2949 121),Z6789,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,(R (R Z4723 u56 56) u120 120),Z269,Z269⟩,⟨Z1049,(R (R Z5621 u107 107) u117 117),Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z6272,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3260 u95 95),Z6894,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5034 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R (R Z5750 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2404,(R Z6464 u98 98),Z2404,Z2404⟩,⟨Z3521,Z7241,Z3521,Z3521⟩⟩,⟨⟨Z646,(R (R (R Z5184 u56 56) u84 84) u120 120),Z646,Z646⟩,⟨Z1614,(R (R Z5854 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2651,Z6664,Z2651,Z2651⟩,⟨Z3825,(R Z7514 u98 98),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4504 u56 56) u120 120),(R (R Z7769 u95 95) u98 98),(R u1 Z36 1)⟩,⟨Z859,Z5511,Z859,Z859⟩,⟨Z1893,(R Z6138 u98 98),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6811,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4929 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5656,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6320 u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩,⟨⟨(R Z491 u90 90),(R Z5066 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5780 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,⟨Z3608,Z7275,Z3608,Z3608⟩⟩,⟨⟨Z684,(R Z5239 u109 109),Z684,Z684⟩,⟨(R u1 Z1663 1),Z5964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6715,Z2674,Z2674⟩,⟨Z3881,(R (R Z7588 u28 28) u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,(R Z4627 u109 109),Z7850,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5555 u107 107) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6182,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6835,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4972,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,(R Z5685 u109 109),Z1125,Z1125⟩,⟨Z2254,(R Z6368 u95 95),Z2254,Z2254⟩,⟨Z3385,Z7056,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5118 u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5801 u107 107),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u57 Z2518 57),(R Z6566 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7379,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z5998 u98 98),Z1735,Z1735⟩,⟨(R (R Z2717 u84 84) u120 120),Z6741,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7633 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4682 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z976,(R Z5582 u117 117),Z976,Z976⟩,⟨(R u71 Z2022 71),Z6222,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3199 126),Z6866,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5004 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5715,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2297 46),(R Z6416 u95 95),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,Z7162,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1498,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1498,Z1498⟩,⟨(R Z2611 u98 98),(R Z6616 u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3754,(R Z7465 u98 98),Z3754,Z3754⟩⟩,⟨⟨(R Z780 u12 12),(R Z5356 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1816 u107 107),Z6044,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2849 u56 56),Z6764,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R (R Z4242 u56 56) u120 120),(R Z7708 u98 98),(R (R Z4242 u56 56) u120 120),(R (R Z4242 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4264 u90 90),Z7717,(R u1 Z5 1)⟩,⟨(R u76 Z790 76),(R (R Z5373 u90 90) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨(R (R Z2872 u117 117) u120 120),Z6773,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4698 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,Z5602,Z986,Z986⟩,⟨(R u104 Z2067 104),Z6236,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3206 126),Z6883,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z5012 u107 107),Z387,Z387⟩,⟨(R Z1177 u95 95),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6428,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3472,(R Z7194 u98 98),Z3472,Z3472⟩⟩,⟨⟨Z606,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z606,Z606⟩,⟨(R u126 Z1541 126),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2623,(R Z6628 u98 98),Z2623,Z2623⟩,⟨Z3776,Z7485,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4418,(R Z7750 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z825 1),(R Z5401 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1862 104),Z6114,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2955 121),(R Z6797 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z288,(R Z4904 u84 84),Z288,Z288⟩,⟨(R Z1072 u117 117),(R Z5639 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6292,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3302 126),Z6900,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z459,Z5041,Z459,Z459⟩,⟨(R Z1232 u120 120),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2425,Z6484,Z2425,Z2425⟩,⟨Z3545,(R Z7250 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z652,(R (R (R Z5191 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨Z1646,(R (R Z5866 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2658,Z6692,Z2658,Z2658⟩,⟨Z3858,(R Z7524 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4562,(R Z7793 u95 95),(R u1 Z41 1)⟩,⟨Z875,(R Z5524 u109 109),Z875,Z875⟩,⟨(R Z1920 u117 117),Z6158,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3021 57),Z6817,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4934 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,Z5666,Z1110,Z1110⟩,⟨Z2207,Z6336,Z2207,Z2207⟩,⟨Z3353,Z6985,Z3353,Z3353⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1369 91),(R (R Z5789 u107 107) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2487,Z6526,Z2487,Z2487⟩,⟨Z3614,Z7300,Z3614,Z3614⟩⟩,⟨⟨(R Z700 u110 110),(R Z5260 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),Z5974,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2686,(R Z6721 u28 28),Z2686,Z2686⟩,⟨Z3931,(R Z7594 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u27 27),(R (R (R Z5563 u56 56) u109 109) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1995 7),(R Z6194 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3114,(R Z6842 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z334,Z4979,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5693,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2267 u12 12),Z6386,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3413,Z7121,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5129 u84 84) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1458,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1458,Z1458⟩,⟨(R u121 Z2548 121),(R Z6576 u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7416,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),Z5306,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z6008,Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),Z6749,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4172 u84 84),(R Z7651 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7732,(R u1 Z12 1)⟩,⟨(R u76 Z797 76),(R Z5381 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1832,(R Z6072 u98 98),Z1832,Z1832⟩,⟨(R Z2876 u120 120),Z6781,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4706,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z996 u28 28),(R Z5613 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6252,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3231,Z6887,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5021 u107 107) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1187,Z5736,Z1187,Z1187⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6442,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3501,Z7204,Z3501,Z3501⟩⟩,⟨⟨Z620,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z620,Z620⟩,⟨Z1557,Z5841,Z1557,Z1557⟩,⟨Z2642,Z6642,Z2642,Z2642⟩,⟨Z3800,Z7497,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4453 u117 117),(R Z7757 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6124,Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6804,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,(R (R Z4912 u84 84) u107 107),Z294,Z294⟩,⟨Z1076,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1076,Z1076⟩,⟨(R u46 Z2149 46),Z6300,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3318,Z6925,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1242 57),(R Z5762 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2437,(R Z6494 u28 28),Z2437,Z2437⟩,⟨Z3564,(R Z7261 u95 95),Z3564,Z3564⟩⟩,⟨⟨Z657,(R (R (R Z5205 u56 56) u90 90) u120 120),Z657,Z657⟩,⟨(R Z1653 u95 95),(R Z5871 u117 117),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2663,Z6702,Z2663,Z2663⟩,⟨Z3862,Z7548,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R Z7802 u98 98),(R u1 Z45 1)⟩,⟨Z884,(R Z5538 u117 117),Z884,Z884⟩,⟨Z1924,Z6166,Z1924,Z1924⟩,⟨(R u121 Z3045 121),Z6826,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4943 u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1115,(R Z5673 u107 107),Z1115,Z1115⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨Z3372,(R Z7003 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5087 u84 84) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1377 91),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u104 Z2497 104),(R (R Z6536 u28 28) u95 95),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3620,Z7325,Z3620,Z3620⟩⟩,⟨⟨(R Z704 u110 110),Z5275,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1714,Z5984,Z1714,Z1714⟩,⟨Z2695,Z6727,Z2695,Z2695⟩,⟨(R (R Z4110 u56 56) u120 120),(R Z7608 u98 98),(R (R Z4110 u56 56) u120 120),(R (R Z4110 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z141,(R Z4646 u109 109),Z141,Z141⟩,⟨(R u91 Z954 91),Z5571,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6202 u98 98),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3120,(R Z6847 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z339 7),Z4990,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2283 76),Z6400,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3425,(R Z7138 u95 95),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5140 u84 84) u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5818 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6592 u95 95),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3670,Z7437,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5311 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z6022,Z1790,Z1790⟩,⟨(R u126 Z2816 126),(R Z6754 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7689 u28 28) u98 98),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4312 u90 90),(R (R Z7739 u28 28) u95 95),(R u1 Z16 1)⟩,⟨(R u76 Z802 76),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1839 u40 40),Z6092,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2946 57),(R Z6785 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R (R (R Z4711 u56 56) u117 117) u120 120),Z247,Z247⟩,⟨Z1044,(R Z5618 u107 107),Z1044,Z1044⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6264 u98 98),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3245,(R Z6891 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z422 65),(R Z5031 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R (R Z5744 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6452,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3512,Z7220,Z3512,Z3512⟩⟩,⟨⟨Z628,(R (R (R Z5180 u56 56) u84 84) u120 120),Z628,Z628⟩,⟨(R Z1578 u27 27),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2646,Z6650,Z2646,Z2646⟩,⟨Z3821,Z7510,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4501 u56 56) u120 120),(R Z7766 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z6132 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6808 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R (R (R Z4918 u56 56) u84 84) u120 120),Z298,Z298⟩,⟨Z1088,(R (R Z5651 u56 56) u120 120),Z1088,Z1088⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6310 u28 28),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3323,Z6957,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z479 76),(R Z5060 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5772,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2451 u109 109),(R Z6504 u98 98),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3589,(R Z7269 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z679,(R Z5227 u109 109),Z679,Z679⟩,⟨(R Z1657 u95 95),Z5958,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2668,Z6712,Z2668,Z2668⟩,⟨Z3868,Z7581,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4612 u56 56) u107 107) u120 120),Z7828,(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5550,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1953 104),Z6176,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6831 u98 98),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R Z5680 u109 109),Z1121,Z1121⟩,⟨Z2248,Z6360,Z2248,Z2248⟩,⟨Z3378,(R Z7045 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1391 91),(R (R Z5798 u107 107) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2507,(R Z6548 u28 28),Z2507,Z2507⟩,⟨Z3641,(R Z7360 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z713 7),(R Z5283 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R Z5992 u28 28),Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6738 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4116,Z7615,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4663 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z971,(R (R Z5578 u56 56) u120 120),Z971,Z971⟩,⟨(R u71 Z2018 71),Z6212,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6859 u98 98),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4999 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5710,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2287 76),(R Z6410 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3441,Z7155,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5149 u84 84) u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1495 u95 95),(R Z5822 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2607 u98 98),(R Z6602 u98 98),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3732,(R Z7454 u95 95),Z3732,Z3732⟩⟩,⟨⟨Z773,(R (R (R Z5349 u56 56) u90 90) u120 120),Z773,Z773⟩,⟨(R Z1813 u107 107),Z6032,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2838,Z6760,Z2838,Z2838⟩,⟨(R Z4188 u84 84),(R Z7695 u28 28),(R Z4188 u84 84),(R Z4188 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4400,(R (R Z7745 u28 28) u98 98),(R u65 Z20 65)⟩,⟨Z811,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z811,Z811⟩,⟨(R u104 Z1851 104),Z6104,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2950 121),Z6793,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z270,(R (R Z4724 u56 56) u120 120),Z270,Z270⟩,⟨Z1051,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1051,Z1051⟩,⟨(R u57 Z2089 57),Z6280,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3263 u95 95),Z6895,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5035 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R (R Z5751 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2407,Z6466,Z2407,Z2407⟩,⟨Z3522,Z7244,Z3522,Z3522⟩⟩,⟨⟨(R Z647 u109 109),(R Z5186 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6666,Z2652,Z2652⟩,⟨Z3830,Z7515,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4506,(R (R Z7773 u95 95) u98 98),(R u1 Z37 1)⟩,⟨Z864,(R Z5513 u109 109),Z864,Z864⟩,⟨Z1894,Z6142,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6812,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4930,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5660 u56 56) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2188 u98 98) u110 110),Z6322,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨Z493,(R Z5067 u84 84),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2458 46),Z6518,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3609,Z7277,Z3609,Z3609⟩⟩,⟨⟨Z686,(R Z5243 u117 117),Z686,Z686⟩,⟨(R u1 Z1666 1),Z5966,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2675,Z6716,Z2675,Z2675⟩,⟨Z3882,(R (R Z7589 u28 28) u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4630 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R Z5558 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6837,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4974,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,(R Z5686 u109 109),Z1126,Z1126⟩,⟨Z2256,(R Z6370 u98 98),Z2256,Z2256⟩,⟨Z3386,Z7070,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5119 u84 84) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1427 91),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2535 121),(R Z6568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7396,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5295 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,(R Z6000 u98 98),Z1736,Z1736⟩,⟨(R (R Z2718 u84 84) u120 120),Z6744,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4136 u84 84),Z7637,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4683 u56 56) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z977,(R Z5583 u117 117),Z977,Z977⟩,⟨(R u71 Z2023 71),Z6224,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),Z6867,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5005,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1165 71),(R (R Z5717 u107 107) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2304 46),(R Z6418 u98 98),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3449,Z7168,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z597 76),(R Z5155 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1499 u95 95),(R Z5831 u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2612 u98 98),(R Z6618 u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3756,(R Z7466 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u107 107),Z6046,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2850 u56 56),Z6765,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4243 u56 56) u120 120),(R Z7711 u98 98),(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4291 u90 90),Z7727,(R u1 Z6 1)⟩,⟨(R u76 Z791 76),(R Z5375 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1826,Z6060,Z1826,Z1826⟩,⟨(R (R Z2873 u117 117) u120 120),Z6775,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4699 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R (R Z5605 u56 56) u120 120),Z989,Z989⟩,⟨(R u104 Z2069 104),Z6240,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3208 126),Z6884,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),Z5014,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5731 u109 109),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6434,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3491,Z7195,Z3491,Z3491⟩⟩,⟨⟨Z609,(R (R Z5165 u84 84) u109 109),Z609,Z609⟩,⟨(R u126 Z1542 126),(R (R (R Z5836 u56 56) u109 109) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,Z6632,Z2632,Z2632⟩,⟨Z3780,Z7490,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4420,(R Z7751 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1863 104),Z6116,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2956 121),(R Z6798 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R (R Z4905 u84 84) u90 90),Z290,Z290⟩,⟨(R Z1073 u117 117),(R (R Z5640 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2136,Z6294,Z2136,Z2136⟩,⟨(R u126 Z3303 126),(R Z6909 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5044 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5759 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2426,Z6486,Z2426,Z2426⟩,⟨Z3547,(R Z7254 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z653,(R (R Z5199 u90 90) u107 107),Z653,Z653⟩,⟨Z1649,(R (R Z5867 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2660,Z6694,Z2660,Z2660⟩,⟨Z3859,(R Z7528 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4578 u56 56) u120 120),(R Z7799 u98 98),(R u1 Z42 1)⟩,⟨Z877,(R (R Z5529 u56 56) u120 120),Z877,Z877⟩,⟨(R (R Z1921 u109 109) u117 117),Z6160,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3029 57),Z6818,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,(R (R Z5669 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2210,Z6340,Z2210,Z2210⟩,⟨Z3355,Z6990,Z3355,Z3355⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5081 u84 84) u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1370 91),(R (R Z5790 u107 107) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u104 Z2488 104),Z6528,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3615,Z7309,Z3615,Z3615⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5265 u56 56) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1703 65),Z5976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2689 u56 56),(R Z6723 u98 98),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3935,(R Z7595 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4638 u56 56) u109 109) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5565 u109 109),Z940,Z940⟩,⟨(R u7 Z1996 7),(R Z6196 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3117,(R Z6844 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R Z4983 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2279,Z6392,Z2279,Z2279⟩,⟨Z3415,Z7127,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z586 76),(R Z5133 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1461,Z1461⟩,⟨Z2560,(R Z6580 u95 95),Z2560,Z2560⟩,⟨Z3663,Z7427,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),(R Z5308 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,Z6014,Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),Z6750,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7654 u95 95),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z7733 u28 28) u95 95) u98 98),(R u1 Z13 1)⟩,⟨Z799,(R (R Z5383 u90 90) u107 107),Z799,Z799⟩,⟨Z1833,Z6076,Z1833,Z1833⟩,⟨(R Z2877 u117 117),Z6782,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4707,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R Z5614 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u104 Z2078 104),(R Z6254 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6888,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5023 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1193,Z5737,Z1193,Z1193⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6444,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3503,(R Z7205 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R Z5171 u84 84) u109 109),Z621,Z621⟩,⟨Z1563,(R Z5843 u117 117),Z1563,Z1563⟩,⟨Z2643,Z6644,Z2643,Z2643⟩,⟨Z3803,Z7499,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4459 u56 56) u120 120),(R Z7763 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,Z6126,Z1873,Z1873⟩,⟨(R u121 Z2960 121),Z6805,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z295,(R Z4914 u84 84),Z295,Z295⟩,⟨Z1077,(R Z5648 u117 117),Z1077,Z1077⟩,⟨Z2151,Z6304,Z2151,Z2151⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z470 76),(R Z5053 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1244 57),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6496 u28 28),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3566,(R Z7263 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z661 46),(R Z5206 u90 90),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1654 u95 95),(R (R Z5872 u56 56) u120 120),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2664,Z6704,Z2664,Z2664⟩,⟨Z3863,Z7566,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4594 u107 107),(R Z7812 u98 98),(R u65 Z62 65)⟩,⟨Z887,(R (R Z5539 u56 56) u120 120),Z887,Z887⟩,⟨(R u46 Z1929 46),Z6168,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3046 121),Z6828,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4945 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1116,Z1116⟩,⟨Z2244,Z6352,Z2244,Z2244⟩,⟨Z3373,Z7038,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5107 u84 84) u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5795 u107 107) u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u104 Z2498 104),(R (R Z6538 u28 28) u98 98),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3632,Z7336,Z3632,Z3632⟩⟩,⟨⟨Z705,(R (R Z5277 u107 107) u109 109),Z705,Z705⟩,⟨Z1718,Z5986,Z1718,Z1718⟩,⟨Z2700,Z6731,Z2700,Z2700⟩,⟨(R (R Z4111 u56 56) u120 120),(R Z7609 u98 98),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z157,(R Z4648 u109 109),Z157,Z157⟩,⟨(R u91 Z958 91),(R Z5573 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6204 u98 98),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3121,(R Z6850 u95 95),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z340 7),Z4991,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),Z6404,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3427,(R Z7145 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z590 76),(R Z5141 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5819 u109 109) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6594 u95 95),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,Z7443,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5336 u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z6026,Z1791,Z1791⟩,⟨(R u126 Z2818 126),(R Z6756 u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4182 u84 84),(R Z7690 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4390 u109 109),(R (R Z7741 u28 28) u98 98),(R u1 Z17 1)⟩,⟨(R u76 Z803 76),(R (R Z5388 u90 90) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1843 u40 40),Z6094,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,(R (R (R Z4712 u56 56) u117 117) u120 120),Z267,Z267⟩,⟨Z1046,(R Z5619 u107 107),Z1046,Z1046⟩,⟨(R (R u104 Z2082 104) u120 120),Z6266,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3258,(R Z6892 u95 95),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5032 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1206 u56 56),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2401,(R Z6456 u28 28),Z2401,Z2401⟩,⟨Z3517,(R Z7238 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z631,(R Z5181 u84 84),Z631,Z631⟩,⟨(R Z1579 u27 27),(R (R Z5850 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2647,Z6652,Z2647,Z2647⟩,⟨Z3823,(R Z7512 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4502 u56 56) u120 120),(R Z7767 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z6134 u95 95),Z1885,Z1885⟩,⟨(R u121 Z2964 121),(R Z6809 u95 95),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4921 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5653,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2185 u110 110),(R Z6316 u95 95),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3324,(R Z6961 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z481 76),(R Z5061 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5776 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2452 u107 107),Z6506,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3591,(R Z7270 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z680,(R Z5231 u117 117),Z680,Z680⟩,⟨Z1658,Z5960,Z1658,Z1658⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,⟨Z3875,Z7584,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4614 u107 107),Z7829,(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5551 u107 107) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z6178,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6832,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4968,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,(R (R Z5683 u109 109) u117 117),Z1123,Z1123⟩,⟨Z2250,(R Z6362 u28 28),Z2250,Z2250⟩,⟨Z3382,Z7046,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z578 76),(R Z5113 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u57 Z2509 57),(R Z6554 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7370 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z714 7),(R Z5287 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5994 u95 95),Z1729,Z1729⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6739 u95 95),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z4122 u84 84),Z7628,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4666,Z164,Z164⟩,⟨Z973,Z5580,Z973,Z973⟩,⟨(R u71 Z2019 71),Z6218,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),(R Z6861 u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5002,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5711,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2288 76),(R Z6412 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3443,Z7156,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z594 76),(R Z5150 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1496 u95 95),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2608,(R Z6604 u98 98),Z2608,Z2608⟩,⟨Z3735,(R Z7461 u98 98),Z3735,Z3735⟩⟩,⟨⟨Z774,(R Z5351 u90 90),Z774,Z774⟩,⟨Z1814,Z6036,Z1814,Z1814⟩,⟨Z2839,Z6761,Z2839,Z2839⟩,⟨Z4232,(R Z7696 u28 28),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4404,(R (R Z7746 u28 28) u98 98),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z5396 u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,Z6108,Z1853,Z1853⟩,⟨(R u121 Z2951 121),Z6794,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z271,(R (R Z4726 u56 56) u120 120),Z271,Z271⟩,⟨Z1054,(R Z5623 u107 107),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3291 126),Z6897,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5036,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R Z5753 u107 107) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2413,Z6468,Z2413,Z2413⟩,⟨Z3524,Z7246,Z3524,Z3524⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5859 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6668,Z2655,Z2655⟩,⟨Z3833,Z7516,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4544 u56 56) u120 120),(R (R Z7775 u95 95) u98 98),(R u1 Z38 1)⟩,⟨Z866,(R Z5517 u117 117),Z866,Z866⟩,⟨Z1895,Z6144,Z1895,Z1895⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),Z4931,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,(R Z5663 u107 107),Z1103,Z1103⟩,⟨Z2194,Z6324,Z2194,Z2194⟩,⟨Z3341,Z6980,Z3341,Z3341⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5784 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2461,Z6520,Z2461,Z2461⟩,⟨Z3610,Z7288,Z3610,Z3610⟩⟩,⟨⟨Z689,(R Z5250 u109 109),Z689,Z689⟩,⟨(R u1 Z1672 1),Z5968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z6718,Z2680,Z2680⟩,⟨Z3883,(R Z7590 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4633 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5559 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6839 u28 28) u95 95),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4975 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R (R Z5690 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,⟨Z3388,Z7075,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z582 76),(R Z5120 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5805 u107 107),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u121 Z2541 121),(R (R Z6570 u95 95) u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7404,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5300 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1737,Z6002,Z1737,Z1737⟩,⟨Z2732,Z6745,Z2732,Z2732⟩,⟨(R Z4140 u84 84),Z7641,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4684 u56 56) u120 120),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z980,(R (R Z5585 u56 56) u120 120),Z980,Z980⟩,⟨(R u104 Z2057 104),Z6226,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3201 126),Z6870,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z368 71),Z5006,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R Z6420 u98 98),Z2310,Z2310⟩,⟨Z3469,Z7172,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2613,(R Z6620 u98 98),Z2613,Z2613⟩,⟨Z3757,(R Z7467 u98 98),Z3757,Z3757⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5365 u90 90) u109 109),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1818,Z6048,Z1818,Z1818⟩,⟨Z2851,Z6766,Z2851,Z2851⟩,⟨(R (R Z4244 u56 56) u120 120),Z7714,(R (R Z4244 u56 56) u120 120),(R (R Z4244 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4292 u90 90),Z7728,(R u1 Z7 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1827,(R Z6062 u28 28),Z1827,Z1827⟩,⟨(R (R Z2874 u117 117) u120 120),Z6779,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4700 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),Z5606,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 Z2071 104),Z6244,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6885,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5018 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1183,Z5732,Z1183,Z1183⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6436,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3498,Z7198,Z3498,Z3498⟩⟩,⟨⟨Z615,(R (R Z5167 u84 84) u109 109),Z615,Z615⟩,⟨(R u126 Z1546 126),(R Z5837 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2634,Z6638,Z2634,Z2634⟩,⟨Z3789,(R Z7491 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4448,(R Z7752 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z5406 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1864,Z6118,Z1864,Z1864⟩,⟨(R u121 Z2957 121),Z6799,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R Z4907 u84 84),Z291,Z291⟩,⟨(R Z1074 u117 117),(R (R Z5644 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u46 Z2143 46),Z6296,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3306 126),Z6911,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5047 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5760 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2427,Z6488,Z2427,Z2427⟩,⟨Z3550,(R Z7255 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z654,(R Z5201 u90 90),Z654,Z654⟩,⟨Z1650,Z5868,Z1650,Z1650⟩,⟨Z2661,Z6698,Z2661,Z2661⟩,⟨Z3860,(R Z7529 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4579 u56 56) u120 120),(R Z7800 u98 98),(R u1 Z43 1)⟩,⟨Z879,(R Z5534 u109 109),Z879,Z879⟩,⟨(R (R Z1922 u109 109) u117 117),Z6162,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3030 57),(R Z6820 u95 95),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4936,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1113,Z5670,Z1113,Z1113⟩,⟨Z2213,Z6342,Z2213,Z2213⟩,⟨Z3357,(R Z6994 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1375 91),(R (R Z5791 u107 107) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u104 Z2489 104),Z6530,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3616,Z7313,Z3616,Z3616⟩⟩,⟨⟨(R Z702 u110 110),(R Z5268 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1704 65),Z5978,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2690,Z6724,Z2690,Z2690⟩,⟨Z4082,(R Z7596 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u27 27),(R Z5568 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1997 7),(R Z6198 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3118,(R Z6845 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z336 7),(R Z4987 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5696,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2281 76),Z6394,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3422,(R Z7130 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1464,Z1464⟩,⟨Z2576,(R Z6586 u95 95),Z2576,Z2576⟩,⟨Z3665,Z7428,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z740 71),(R Z5309 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z6018,Z1788,Z1788⟩,⟨(R Z2745 u61 61),Z6751,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),Z7674,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7734 u28 28) u95 95),(R u1 Z14 1)⟩,⟨Z800,(R (R Z5384 u90 90) u107 107),Z800,Z800⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R Z6783 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4708,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,Z5615,Z1027,Z1027⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z6256 u28 28),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6889,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5024 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,(R (R Z5740 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6448,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3505,(R Z7217 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z623,(R (R (R Z5175 u56 56) u84 84) u120 120),Z623,Z623⟩,⟨(R Z1574 u27 27),(R (R Z5844 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2644,Z6646,Z2644,Z2644⟩,⟨Z3805,Z7500,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4467,(R Z7764 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z5413 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z6128,Z1874,Z1874⟩,⟨(R u121 Z2961 121),Z6806,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R Z4915 u84 84),Z296,Z296⟩,⟨Z1079,(R Z5649 u117 117),Z1079,Z1079⟩,⟨(R u46 Z2154 46),Z6306,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨Z473,(R (R Z5054 u56 56) u120 120),Z473,Z473⟩,⟨(R u57 Z1245 57),Z5768,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6500 u95 95),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3568,(R Z7265 u98 98),Z3568,Z3568⟩⟩,⟨⟨Z663,(R Z5207 u90 90),Z663,Z663⟩,⟨(R Z1655 u95 95),Z5954,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2665,Z6708,Z2665,Z2665⟩,⟨Z3864,(R Z7568 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7813 u98 98),(R u65 Z63 65)⟩,⟨Z897,(R Z5542 u107 107),Z897,Z897⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6829 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4946 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,(R Z5678 u107 107),Z1118,Z1118⟩,⟨Z2245,Z6356,Z2245,Z2245⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z575 76),(R Z5108 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5796 u107 107),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u104 Z2500 104),(R Z6542 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3633,(R (R Z7354 u28 28) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),(R Z5279 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5988,Z1723,Z1723⟩,⟨Z2706,Z6733,Z2706,Z2706⟩,⟨(R (R Z4112 u56 56) u120 120),(R Z7610 u98 98),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z160,Z4651,Z160,Z160⟩,⟨(R u91 Z961 91),(R (R Z5574 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6206,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3123,(R Z6856 u98 98),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z342 7),Z4992,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5706 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2285,Z6406,Z2285,Z2285⟩,⟨Z3428,(R Z7148 u98 98),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5144 u84 84) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1481,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1481,Z1481⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6596 u95 95),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3725,(R Z7446 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1794,Z6028,Z1794,Z1794⟩,⟨Z2825,Z6757,Z2825,Z2825⟩,⟨(R Z4184 u84 84),(R Z7691 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4392 u109 109),(R (R Z7742 u28 28) u98 98),(R u1 Z18 1)⟩,⟨Z804,(R (R Z5390 u90 90) u109 109),Z804,Z804⟩,⟨(R u104 Z1849 104),Z6100,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6787,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z268,(R (R Z4722 u56 56) u120 120),Z268,Z268⟩,⟨Z1047,(R Z5620 u107 107),Z1047,Z1047⟩,⟨Z2083,Z6268,Z2083,Z2083⟩,⟨(R Z3259 u95 95),(R Z6893 u98 98),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u56 56),(R Z5748 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2402,(R Z6460 u95 95),Z2402,Z2402⟩,⟨Z3519,(R Z7240 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z637,(R Z5182 u84 84),Z637,Z637⟩,⟨Z1606,(R (R Z5851 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2649,Z6660,Z2649,Z2649⟩,⟨Z3824,(R Z7513 u95 95),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4503 u56 56) u120 120),(R Z7768 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z5510,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z6136 u95 95),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6810 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4926,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5655 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2186 u98 98),(R Z6318 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3325,(R Z6963 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z484,(R (R Z5065 u84 84) u109 109),Z484,Z484⟩,⟨(R u121 Z1279 121),Z5777,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6508,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3606,Z7274,Z3606,Z3606⟩⟩,⟨⟨Z683,(R (R Z5232 u56 56) u120 120),Z683,Z683⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨Z2670,Z6714,Z2670,Z2670⟩,⟨Z3880,Z7586,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4619 u107 107),Z7838,(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R Z5552 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1966 104),Z6180,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3071,Z6833,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4971 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1124,Z1124⟩,⟨Z2253,(R Z6364 u28 28),Z2253,Z2253⟩,⟨Z3384,Z7051,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z579 76),(R Z5115 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5800 u107 107),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u57 Z2512 57),(R Z6562 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7377,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5288 u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R Z5996 u95 95),Z1734,Z1734⟩,⟨(R Z2716 u84 84),(R Z6740 u98 98),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z4124 u84 84),Z7632,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4676,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z974,(R (R (R Z5581 u56 56) u117 117) u120 120),Z974,Z974⟩,⟨(R u71 Z2021 71),Z6220,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),Z6865,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5003 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1158 71),(R (R Z5714 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2289 u107 107),(R Z6414 u95 95),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3445,Z7157,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z595 76),(R Z5151 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1497 u95 95),(R (R Z5828 u109 109) u117 117),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2610 u98 98),(R Z6614 u98 98),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3752,(R Z7464 u98 98),Z3752,Z3752⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5355 u90 90) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u107 107),Z6040,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2842,Z6762,Z2842,Z2842⟩,⟨Z4236,(R Z7705 u98 98),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4411 u56 56) u120 120),(R (R Z7747 u28 28) u98 98),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z5399 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,Z6110,Z1854,Z1854⟩,⟨(R u121 Z2953 121),Z6795,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z272,(R (R Z4727 u56 56) u120 120),Z272,Z272⟩,⟨Z1060,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1060,Z1060⟩,⟨(R u121 Z2117 121),Z6286,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3293 126),Z6898,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z436,(R (R Z5039 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5754 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2415,Z6472,Z2415,Z2415⟩,⟨Z3528,Z7247,Z3528,Z3528⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5188 u84 84) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5860 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z6672,Z2656,Z2656⟩,⟨Z3835,Z7518,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4548,(R Z7778 u95 95),(R u1 Z39 1)⟩,⟨Z869,(R (R Z5518 u56 56) u120 120),Z869,Z869⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨(R u57 Z3019 57),Z6815,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4932,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R Z5664 u109 109),Z1105,Z1105⟩,⟨Z2196,Z6328,Z2196,Z2196⟩,⟨Z3351,(R Z6982 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z515 u12 12),(R Z5071 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5786 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6522,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3611,Z7289,Z3611,Z3611⟩⟩,⟨⟨Z692,Z5251,Z692,Z692⟩,⟨(R u65 Z1698 65),Z5970,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,Z6719,Z2681,Z2681⟩,⟨Z3886,(R Z7591 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4634 u109 109) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z5561 u109 109),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6190,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6840 u28 28) u98 98),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4976 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,Z5691,Z1128,Z1128⟩,⟨(R Z2264 u12 12),Z6376,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3390,(R Z7097 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),(R (R Z6572 u95 95) u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7413 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),Z5301,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z6004,Z1765,Z1765⟩,⟨Z2735,Z6746,Z2735,Z2735⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7645 u28 28),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4688,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z982,(R (R Z5595 u56 56) u120 120),Z982,Z982⟩,⟨(R u104 Z2058 104),Z6228,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3203 126),Z6878,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5009 u56 56) u120 120),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5725 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2321 u61 61),Z6422,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z7180 u98 98),Z3470,Z3470⟩⟩,⟨⟨Z599,(R (R Z5158 u84 84) u107 107),Z599,Z599⟩,⟨(R u126 Z1535 126),(R (R Z5833 u109 109) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2619,(R Z6622 u98 98),Z2619,Z2619⟩,⟨Z3762,Z7470,Z3762,Z3762⟩⟩,⟨⟨Z787,(R Z5366 u90 90),Z787,Z787⟩,⟨Z1820,Z6052,Z1820,Z1820⟩,⟨Z2868,(R Z6769 u28 28),Z2868,Z2868⟩,⟨Z4252,Z7715,Z4252,Z4252⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37412 ok37412)
