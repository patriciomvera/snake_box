import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32354 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1277980) (lf 155653) (lf 155653)) (node (lf 3288653861) (lf 1103478675661520916) (lf 3288653861) (lf 3288653861)) (node (lf 130305886822541) (lf 6272568601973985820684) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 7231979452087373643814) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 123157785346106) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 138001058660388) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 693635712381304852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211529) (lf 1044939574134636606) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 8265123232001670463546) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 134704133767248) (lf 516155) (lf 516155)) (node (lf 123710025195679) (lf 6494019608349008805910) (lf 123710025195679) (lf 123710025195679)) (lf 3260747)) (node (node (lf 1302559) (lf 123159932829786) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 7674584199774221926408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1044931877552914464) (lf 16040911015) (lf 16040911015)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 9150503880653881835548) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 1130500273559961622) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 7010501415318493364236) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 101166478983210) (lf 2023655) (lf 2023655))) (node (node (lf 2214731785) (lf 119860189937736) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 1130514568285077542) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332377) (lf 6272640663966070390804) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 8781695128555888640080) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233353) (lf 8043735284817523802176) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421873) (lf 6124949611188743929864) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600452128) (lf 8560289131788860375062) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277145)) (node (node (lf 14966841503) (lf 1130480481410842632) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 7010555456314998652936) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 130849266401312) (lf 136904835915977) (lf 136904835915977)) (lf 7822194189957278826520))) (node (node (node (lf 13221798021) (lf 119858310889516) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 138001058578458) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573325) (lf 8560081960708442816524) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056429) (lf 909823887658270768) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (node (lf 16644513944) (lf 1130514568956166192) (lf 16644513944) (lf 16644513944)) (node (lf 52232909905995) (lf 855765298966937620) (lf 52232909905995) (lf 52232909905995)) (lf 3211553)) (node (node (lf 10404368998033204142098) (lf 116561655005256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1663171) (lf 5682272789415183171592) (lf 1663171) (lf 1663171)) (node (lf 15504007331) (lf 6494019610548032061466) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 2885984291) (lf 134699301928968) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249731208) (lf 7453367386077380771848) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 7010555471708161441828) (lf 1941613) (lf 1941613)) (lf 7822257240352062128152))) (node (node (node (lf 9887797112474236461060) (lf 9150503889449974857772) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288719403) (lf 104461456883744) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8191291194421656813580) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 999913478834339920) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182728842672787832836) (lf 8043645209526441345082) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 138004682702958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 828747003898052630) (lf 6241869901) (lf 6241869901)) (lf 3440955)) (node (node (lf 18143888236565) (lf 9150566957436944203852) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 7010456377123196321800) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074085041039229124) (lf 855774093314916384) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3252619)) (node (node (lf 94569074278532) (lf 1130496974353940492) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 666609712812425228) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 8560226089090658467876) (lf 16040902862) (lf 16040902862)) (lf 94568469331996)))) (node (node (node (node (lf 1161964990027153412) (lf 8043618171436002656284) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7046832167) (lf 1130514567077117972) (lf 7046832167) (lf 7046832167)) (node (lf 1062962225558880396) (lf 6051225687487578062860) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 882796792335859750) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 136351925076026) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 1130517866685792292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098995421161226388) (lf 101165002129428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 936856480538820676) (lf 3178765) (lf 3178765))) (node (node (lf 10671546515) (lf 123157785346106) (lf 10671546515) (lf 10671546515)) (node (lf 864796144299262110) (lf 1130534362313244752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 101165136805910) (lf 14967070879) (lf 14967070879)) (lf 3211601)) (node (node (lf 6375612447) (lf 136354072559706) (lf 6375612447) (lf 6375612447)) (node (lf 1646787) (lf 6494001586253917896712) (lf 1646787) (lf 1646787)) (node (lf 66527500755045) (lf 882809985133166624) (lf 66527500755045) (lf 66527500755045)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 9150539909450900865052) (lf 2483200005) (lf 2483200005)) (node (lf 102266259734699) (lf 1130514567211335702) (lf 102266259734699) (lf 102266259734699)) (node (lf 1827023) (lf 6272640659568023879692) (lf 1827023) (lf 1827023)) (node (lf 206716307144792) (lf 936842186887659562) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436088337) (lf 136352864600136) (lf 5436088337) (lf 5436088337)) (node (lf 483379) (lf 1103509463195516966) (lf 483379) (lf 483379)) (node (lf 66526963769417) (lf 7674593213570546450452) (lf 66526963769417) (lf 66526963769417)) (lf 3211543)) (node (node (lf 101715094462601) (lf 8265123235300205346880) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197695665) (lf 8559919828922833928200) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101313232) (lf 882790193923620890) (lf 15101313232) (lf 15101313232)) (lf 3440987)) (node (node (lf 35736342732825) (lf 137997836353544) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874249) (lf 855785093397463048) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 828753601907441700) (lf 136355080093896) (lf 136355080093896)) (lf 9150359763266782461976))) (node (node (node (lf 4899151881) (lf 136350985551916) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577765) (lf 1130517866014703642) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 1071957875780075532) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 1071953475720118320) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115739) (lf 1103509463866605616) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765570287955625000986) (lf 882786896731209748) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3457321)) (node (node (lf 120407194837147) (lf 125357748158536) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 6272568599774962565128) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280644) (lf 855768597501820954) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424615)) (node (node (lf 12013838499) (lf 1130531058946473992) (lf 12013838499) (lf 12013838499)) (node (lf 5167996995) (lf 8560172030501967134728) (lf 5167996995) (lf 5167996995)) (node (lf 7315693645) (lf 8560081973902582349860) (lf 7315693645) (lf 7315693645)) (lf 8043645190834743672856))) (node (node (node (lf 112710479126669) (lf 116559775957036) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 138002668584992) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 8781695091172493295628) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 130854232637528) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235091) (lf 105565599039546) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559227) (lf 138001460691006) (lf 12953559227) (lf 12953559227)) (node (lf 6510321693) (lf 8559982887014198624278) (lf 6510321693) (lf 6510321693)) (lf 3375425)) (node (node (lf 18143888187405) (lf 9150611993433217990732) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 8559982879317617229832) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041038983332) (lf 999889283538255904) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 1130517865075179532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 6493920523659648335884) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407076245678) (lf 828759099599880230) (lf 131407076245678) (lf 131407076245678)) (lf 8264916049926136627228)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 7046733833) (lf 1130531059751780372) (lf 7046733833) (lf 7046733833)) (node (lf 6376005711) (lf 693631314334793740) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 1071947978161979430) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 119859653066816) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 1130534359360454692) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728663) (lf 1071938082556870676) (lf 1728663) (lf 1728663)) (node (lf 3326221) (lf 8560289157077627813956) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 7822320312737077985344) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935485086) (lf 138004682096728) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690051105) (lf 8191210135125922136086) (lf 53332690051105) (lf 53332690051105)) (lf 3375445)) (node (node (lf 4228112407) (lf 136354475212896) (lf 4228112407) (lf 4228112407)) (node (lf 1892547) (lf 7674593206973476683784) (lf 1892547) (lf 1892547)) (node (lf 8121032807) (lf 999903577189629984) (lf 8121032807) (lf 8121032807)) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 9150566931048665137180) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1103509462121775126) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 747674509863337996) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284712) (lf 101166881636400) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14026940557) (lf 125358016593996) (lf 14026940557) (lf 14026940557)) (node (lf 4228177943) (lf 1130507971483648042) (lf 4228177943) (lf 4228177943)) (node (lf 12691792317210304249880) (lf 7674638249566820237332) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3490073)) (node (node (lf 828746454143238280) (lf 125357211287616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231119024) (lf 6051198663690790535176) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 1071941381091754010) (lf 1859683) (lf 1859683)) (lf 3211615)) (node (node (lf 53328528744465) (lf 1130494775062216712) (lf 53328528744465) (lf 53328528744465)) (node (lf 13490495625) (lf 101164197281800) (lf 13490495625) (lf 13490495625)) (node (lf 7315677227) (lf 8781397866791225835556) (lf 7315677227) (lf 7315677227)) (lf 116558433779736))) (node (node (node (lf 83572548509828) (lf 8043645201829859950636) (lf 83572548509828) (lf 83572548509828)) (node (lf 130303739076749) (lf 1130534358689366042) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 855760900920426508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058959936815292) (lf 1071961177267748926) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 138001461477438) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 8191291198819703324692) (lf 122610245001371) (lf 122610245001371)) (lf 3260715)) (node (node (lf 120409073901723) (lf 8043735291414593568844) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505183301) (lf 7674521149379438624776) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 8560172040397571784730) (lf 128108474425541) (lf 128108474425541)) (lf 3391851)) (node (node (lf 15235080355) (lf 1130485979237498892) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500821782594) (lf 936823495189987336) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15906676909) (lf 101166076330020) (lf 15906676909) (lf 15906676909)) (lf 8265042148516679974936))) (node (node (node (lf 112711552966797) (lf 8412724198492798189612) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 138003608223776) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 7674521155976508391444) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 882809986475393086) (lf 3285391) (lf 3285391))) (node (node (lf 117108257235077) (lf 8265042167208377647162) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559197) (lf 134703328460868) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 999881586956828694) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 86322065875085) (lf 119860995244116) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 101164196823048) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257891) (lf 936839987327189024) (lf 15638257891) (lf 15638257891)) (lf 3187075)) (node (node (lf 385063) (lf 1130534357749841932) (lf 385063) (lf 385063)) (node (lf 100344827939109294114897932) (lf 7453151215494289850380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023669) (lf 855785095410728998) (lf 2023669) (lf 2023669)) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 7822338307344378200092) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 1103472078725873686) (lf 3959791659) (lf 3959791659)) (node (lf 7449862223) (lf 882782497342226444) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 7231916403891613597738) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 1572928) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 134702523793446) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023575) (lf 7010501419716539875348) (lf 2023575) (lf 2023575)) (node (lf 3260687) (lf 1044949469739286608) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 7822338327135587500096) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 1103512766159634536) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332555800609) (lf 936831191771381782) (lf 53332555800609) (lf 53332555800609)) (lf 3490133)) (node (node (lf 12819095707) (lf 137997837049864) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 6494019600652427411464) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258185) (lf 999913472794427424) (lf 7047258185) (lf 7047258185)) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1130493676758532122) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 765688908372852748) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056411) (lf 7674701315354766327856) (lf 2056411) (lf 2056411))) (node (node (lf 936845489248239752) (lf 123159530176596) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136902151184537) (lf 1130525563669954602) (lf 136902151184537) (lf 136902151184537)) (node (lf 103972048137830297449857048) (lf 101165002588180) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3277083)) (node (node (lf 50029725442067) (lf 112163608428616) (lf 50029725442067) (lf 50029725442067)) (node (lf 1614019) (lf 7010429355525432049672) (lf 1614019) (lf 1614019)) (node (lf 15504023779) (lf 828753601236353050) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 87046201075363972919820304) (lf 138001058430984) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107132035269) (lf 7231979435594699227144) (lf 128107132035269) (lf 128107132035269)) (node (lf 6644391979) (lf 7674611236765148987428) (lf 6644391979) (lf 6644391979)) (lf 126454038577176))) (node (node (node (lf 109961364504713) (lf 7822338316140471222316) (lf 109961364504713) (lf 109961364504713)) (node (lf 8707709976289488486540) (lf 138000118136864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 7674755338759085572108) (lf 1728595) (lf 1728595)) (node (lf 25636356158) (lf 936859785516154954) (lf 25636356158) (lf 25636356158))) (node (node (lf 7748434236364146507923) (lf 2031736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 138002669437008) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020317460381850) (lf 8781695095570539806740) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3424567)) (node (node (lf 981886983952629915) (lf 9150539935839179931724) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 97926681079912863791333380) (lf 6125012661583527231496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 8560226083593100328986) (lf 130307766132933) (lf 130307766132933)) (lf 3482023)) (node (node (lf 1351717) (lf 137998104789004) (lf 1351717) (lf 1351717)) (node (lf 113263389532354) (lf 8560289124092278980616) (lf 113263389532354) (lf 113263389532354)) (node (lf 909415) (lf 855774095059959844) (lf 909415) (lf 909415)) (lf 116558433779736))) (node (node (node (lf 918828892453732493) (lf 136350985551916) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819243183) (lf 1130496975964553252) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 6051225691885624573972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 936853182003937342) (lf 3514795) (lf 3514795))) (node (node (lf 954848893111279762) (lf 8486421110491804434490) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4362592315) (lf 138002265997386) (lf 4362592315) (lf 4362592315)) (node (lf 6376087631) (lf 7674584207470803320854) (lf 6376087631) (lf 6376087631)) (lf 3342661)) (node (node (lf 103364630364308) (lf 9150593983432754987092) (lf 103364630364308) (lf 103364630364308)) (node (lf 125907840311429) (lf 1044909887320227848) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257831) (lf 93464394285088) (lf 15638257831) (lf 15638257831)) (lf 3416479)) (node (node (lf 126455515504802) (lf 1103472078591655956) (lf 126455515504802) (lf 126455515504802)) (node (lf 130305886871693) (lf 8559955859918876213260) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 101166210547750) (lf 2007219) (lf 2007219)) (lf 119857237147676))))) (node (node (node (node (node (lf 548869) (lf 136349911810076) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 1130507970007253012) (lf 2617548809) (lf 2617548809)) (node (lf 1062963875027697860) (lf 6493929530858903093260) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056419) (lf 7674701309857208188966) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 125356808634426) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1130507971080994852) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 8781343814799604269076) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 7674755369545411149892) (lf 3227913) (lf 3227913))) (node (node (lf 1252017190694215698) (lf 119859250413626) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 516143) (lf 1103503968455868496) (lf 516143) (lf 516143)) (node (lf 15101321423) (lf 765694405930991638) (lf 15101321423) (lf 15101321423)) (lf 3457357)) (node (node (lf 2214846491) (lf 125358956118106) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 738665111585325064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 114361557975072) (lf 16577781927) (lf 16577781927)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 8043735265026314502172) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 138001058545686) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695947) (lf 738667310608580620) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 1044936280029069354) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 123158724870216) (lf 3288473609) (lf 3288473609)) (node (lf 105564995960976) (lf 1130517866820010022) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426865737) (lf 6494001592850987663380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 1044957166320730200) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421438472) (lf 8265096213702441074752) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389105) (lf 6493884492663606050824) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944727638820388896) (lf 738675003700281370) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342681)) (node (node (lf 999903581552459926) (lf 1130484879457419272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259970569) (lf 792708307113869320) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1044957166320730144) (lf 136904835899593) (lf 136904835899593)) (lf 8264916047727113371672))) (node (node (node (lf 7231862348606289805445) (lf 123156845821996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 1130507970409906202) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 936849886958714892) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056381) (lf 936845485422542896) (lf 2056381) (lf 2056381))) (node (node (lf 5570224147) (lf 125358956118106) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261784) (lf 1130517867491098672) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 8781505944386189901844) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 10404369013426501156891) (lf 9150539933640156676168) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1728707) (lf 675614713043927048) (lf 1728707) (lf 1728707)) (node (lf 1035953273856082082) (lf 792718202718519322) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424613)) (node (node (lf 2886000675) (lf 137997836812296) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 7231916400593078714404) (lf 893029) (lf 893029)) (lf 8264979098121896673304))) (node (node (node (lf 9887797121270329483268) (lf 8265096202707324796972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288719399) (lf 138001460477984) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8781587004781436207116) (lf 14295916739) (lf 14295916739)) (node (lf 141303889002688) (lf 1044949475108126800) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 83418980732527781374738436) (lf 8265006138411358617658) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 1130511271360757822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869853) (lf 7010456384819777716246) (lf 6241869853) (lf 6241869853)) (lf 3506491)) (node (node (lf 18143888236557) (lf 8412724216084984234060) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 7231817306008113594376) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229092) (lf 909817289648668704) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375481)) (node (node (lf 125355869642914) (lf 1130500272888872972) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 6051198665889813790732) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902830) (lf 8781587017975575740452) (lf 16040902830) (lf 16040902830)) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 1130517865612050452) (lf 7046750217) (lf 7046750217)) (node (lf 1062963875027648652) (lf 6125012663782550487052) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 936839987864404006) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 134701180977188) (lf 1450033) (lf 1450033)) (node (lf 134154714382484) (lf 855765297221861396) (lf 134154714382484) (lf 134154714382484)) (node (lf 3195149) (lf 8191291225207982391364) (lf 3195149) (lf 3195149))) (node (node (lf 86871620378770) (lf 125356808634426) (lf 86871620378770) (lf 86871620378770)) (node (lf 105565935583406) (lf 134705073340504) (lf 105565935583406) (lf 105565935583406)) (node (lf 1008928926708908190) (lf 7231979443291280621590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (node (lf 1695945) (lf 828753600028393480) (lf 1695945) (lf 1695945)) (node (lf 57731273498697) (lf 909831583300042784) (lf 57731273498697) (lf 57731273498697)) (lf 3473791))) (node (node (node (lf 4630683653) (lf 8265123215508996046876) (lf 4630683653) (lf 4630683653)) (node (lf 102266125508770) (lf 1130517865746268182) (lf 102266125508770) (lf 102266125508770)) (node (lf 1958095) (lf 6494001588452941152268) (lf 1958095) (lf 1958095)) (node (lf 141303956300009) (lf 855785096081817648) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5436219409) (lf 116561923440716) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1130534359494672422) (lf 12550824099) (lf 12550824099)) (node (lf 53332287234073) (lf 747678907909849108) (lf 53332287234073) (lf 53332287234073)) (lf 3227927)) (node (node (lf 101715094446217) (lf 119859653066816) (lf 101715094446217) (lf 101715094446217)) (node (lf 869299194305118384) (lf 5534689829625983565832) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17181712606) (lf 936833390257373210) (lf 17181712606) (lf 17181712606)) (lf 3490139)) (node (node (lf 53328528777241) (lf 1103472077786349576) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745161) (lf 882806691161735176) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080077512) (lf 7674593222366639472676) (lf 136355080077512) (lf 136355080077512)) (lf 102264782405656))) (node (node (node (lf 9740205143287027277828) (lf 7084387488397454164012) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103915728511117) (lf 84670247796762) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 7231979437793722482700) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007277) (lf 8781695110963702595632) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1130531061630828592) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955624935450) (lf 7674755343157132083220) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162411)) (node (node (lf 102814874558611) (lf 9150611991234194735176) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 6493929528659879837704) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 8191210137324945391642) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457383)) (node (node (lf 15235063971) (lf 1130534357481406472) (lf 15235063971) (lf 15235063971)) (node (lf 6107537483) (lf 7674755336560062316552) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 8781442902787499622436) (lf 7315693613) (lf 7315693613)) (lf 8265006119719660945432))) (node (node (node (lf 112711552868493) (lf 9150539918246993887276) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 16442392608) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 675621310113693716) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 1044957171689521246) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 9150449853951027707962) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 1130525565012131902) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 101165136347158) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 51129505521677) (lf 126457528238156) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111747322053) (lf 738665108095631368) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1044925280483049504) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 125355869642884) (lf 134699570364428) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 828743704692031500) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 7010555472807673069606) (lf 811091) (lf 811091)) (lf 94568469331996)))) (node (node (node (node (lf 1597587) (lf 7527172387765978988572) (lf 1597587) (lf 1597587)) (node (lf 7046832137) (lf 1130534358286712852) (lf 7046832137) (lf 7046832137)) (node (lf 7449747535) (lf 738667307118886924) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 8781695105466144456742) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 123158187999296) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 1130496976098770982) (lf 4362477585) (lf 4362477585)) (node (lf 2023647) (lf 6125057704176870785044) (lf 2023647) (lf 2023647)) (node (lf 3162383) (lf 8781695121958818873412) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 8265042170506912530496) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015844126878) (lf 1103509466953613406) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018385) (lf 882787996242837526) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (node (lf 1892559) (lf 747672310840082440) (lf 1892559) (lf 1892559)) (node (lf 7047274569) (lf 107758045659168) (lf 7047274569) (lf 7047274569)) (lf 6862891440528599253016))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1130534358420930582) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 8560036924712169029644) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153058410315284664) (lf 999900284157935664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456905) (lf 1671244) (lf 11879456905) (lf 11879456905)) (node (lf 170428463464486) (lf 1130514568553513002) (lf 170428463464486) (lf 170428463464486)) (node (lf 12691900407449987481624) (lf 792714904183635988) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3162395)) (node (node (lf 101165338640520) (lf 126456722931776) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620096901296) (lf 6124985639985762959368) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 6272631660065350516762) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 53330676293657) (lf 1130496974085505032) (lf 53330676293657) (lf 53330676293657)) (node (lf 15638077641) (lf 999900281473581064) (lf 15638077641) (lf 15638077641)) (node (lf 7315480619) (lf 828755800930730020) (lf 7315480619) (lf 7315480619)) (lf 119856968712216))) (node (node (node (lf 900803498022609028) (lf 7822320301741961707564) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 6936768500368374268044) (lf 134701180551200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 8560145011103226118156) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449862207) (lf 936856486981271620) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161207443) (lf 1867876) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 134703329247300) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 8560226080294565445652) (lf 120410684874907) (lf 120410684874907)) (lf 3309873)) (node (node (lf 120409073868947) (lf 8265096220299510841420) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 675614716802023432) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 909811793030365210) (lf 128108474425509) (lf 128108474425509)) (lf 3441003)) (node (node (lf 12013887651) (lf 1103466580496564236) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 8191291192222633558024) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 999900283352629284) (lf 15906480301) (lf 15906480301)) (lf 109961363914776))) (node (node (node (lf 774704907479523460) (lf 123156845821996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449600047) (lf 134705744511008) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 675621313871790100) (lf 51132995625029) (lf 51132995625029)) (node (lf 3318163) (lf 8781532989073698357310) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 7822338323837052616762) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 1103509465208782916) (lf 12684992669) (lf 12684992669)) (node (lf 6510338139) (lf 6272631657866327261206) (lf 6510338139) (lf 6510338139)) (lf 3547567)) (node (node (lf 103914386186389) (lf 9150566961834990714964) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571875973) (lf 855758700152094728) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 91265370996768) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 843815) (lf 1130485979774369812) (lf 843815) (lf 843815)) (node (lf 114912724082885) (lf 7674512144379207122956) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 882806693175001126) (lf 2056437) (lf 2056437)) (lf 109961632350236)))) (node (node (node (node (lf 872488965) (lf 8265060165114212745244) (lf 872488965) (lf 872488965)) (node (lf 3959808043) (lf 1130493676490096662) (lf 3959808043) (lf 3959808043)) (node (lf 14027448523) (lf 936825693675978764) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 7674638261661448142890) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 136352327729216) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 138001058676774) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830104726) (lf 7674584206371291693076) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293455) (lf 1071971067906162768) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 8043699256020504772672) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 1130534363923857512) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332287299617) (lf 8191291199919214952470) (lf 53332287299617) (lf 53332287299617)) (lf 3178841)) (node (node (lf 14966579355) (lf 138000118751274) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 828755799051681800) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 1044949469739221024) (lf 8121032777) (lf 8121032777)) (lf 94568200896536))) (node (node (node (lf 13221601413) (lf 109962706092076) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 1130494776270176282) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 8560054939110678544396) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056379) (lf 8560145030894435418160) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 12886417560) (lf 1130531061228175402) (lf 12886417560) (lf 12886417560)) (node (lf 1794139) (lf 1044936278552674324) (lf 1794139) (lf 1794139)) (lf 3375389)) (node (node (lf 50031738724379) (lf 9150503904843137646664) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 7674512142180183867400) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7674593216869081333786) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 87046201075363972919787536) (lf 1130507969201946632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455598217) (lf 7674701293364533772296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545496207434) (lf 765702102512386084) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 1245208))) (node (node (node (lf 1155085) (lf 8265060173910305767468) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 138000520839200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 909804096448970764) (lf 6107603027) (lf 6107603027)) (node (lf 210014103650366) (lf 111063023157322) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1220629) (lf 7379562422871689527354) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 16443179096) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 6051225692985136201750) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522871)) (node (node (lf 981886983818403986) (lf 8265123241897275113548) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 97926681115941660810297348) (lf 6272586614173472079880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132901) (lf 1071941381092212762) (lf 130307766132901) (lf 130307766132901)) (lf 3359091)) (node (node (lf 6778363941) (lf 1103472078054785036) (lf 6778363941) (lf 6778363941)) (node (lf 119860593524939) (lf 8781695088973470040072) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449927727) (lf 8191210142822503530532) (lf 7449927727) (lf 7449927727)) (lf 8412724187497681911832))) (node (node (node (lf 918828892453707908) (lf 105565599039546) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040468655) (lf 1103478676735262756) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 6125012668180596998164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 8191291221909447508030) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 112162668904506) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592315) (lf 1130525565817438282) (lf 4362592315) (lf 4362592315)) (node (lf 12913153249393756454942) (lf 738672808166719510) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162443)) (node (node (lf 103364630364300) (lf 125358553464916) (lf 103364630364300) (lf 103364630364300)) (node (lf 125908377182341) (lf 6125057697579801018376) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 101166881308704) (lf 16040911075) (lf 16040911075)) (lf 3441021)) (node (node (lf 15436406946) (lf 1130494775867523092) (lf 15436406946) (lf 15436406946)) (node (lf 130306155323589) (lf 8781316788803793485836) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 999900283486847014) (lf 2056439) (lf 2056439)) (lf 123155772080156))))) (node (node (node (node (node (lf 286739) (lf 7084387479601361141788) (lf 286739) (lf 286739)) (node (lf 7046750245) (lf 1103489670777962516) (lf 7046750245) (lf 7046750245)) (node (lf 936861435992506508) (lf 675616915825278988) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056403) (lf 8560145025396877279270) (lf 2056403) (lf 2056403))) (node (node (lf 647215) (lf 126456320278586) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1103489671851704356) (lf 16040452263) (lf 16040452263)) (node (lf 134154714497220) (lf 738671705165398036) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260681) (lf 909834882774548548) (lf 3260681) (lf 3260681))) (node (node (lf 10268893331) (lf 9150566947541339553850) (lf 10268893331) (lf 10268893331)) (node (lf 106115691405487) (lf 1130525566220091472) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 792716003695263766) (lf 15101321375) (lf 15101321375)) (lf 3490125)) (node (node (lf 2214846487) (lf 9150612001129799385178) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 8560027915313891016712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 12348751904) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 8265096193911231774748) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654370) (lf 1130507970141470742) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 8560027917512914272268) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988130267224) (lf 1071957877793341482) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (node (lf 105564995944592) (lf 137999850078246) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972287513) (lf 828753600833699860) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326229) (lf 1071984262045827160) (lf 3326229) (lf 3326229))) (node (node (lf 84122774184073) (lf 116561118134336) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197744817) (lf 7010393326728413020168) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 747682203089240090) (lf 141302345490641) (lf 141302345490641)) (lf 3359067)) (node (node (lf 35736342749213) (lf 1130485978969063432) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333810761) (lf 8560081958509419560968) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093924) (lf 1071984262045827104) (lf 136355080093924) (lf 136355080093924)) (lf 8486276976612030644248))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 1130511268944838682) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556937) (lf 101164465717260) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 8191291214212866113584) (lf 2105589) (lf 2105589))) (node (node (lf 5570256915) (lf 1785946) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 134701986283568) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 7453367392674450538516) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 10404369013426501148690) (lf 123158724870216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1859779) (lf 6051207670890045292552) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 936849887898239002) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 11208532131) (lf 1130525561388253192) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 882780299661443080) (lf 5302231115) (lf 5302231115)) (node (lf 893005) (lf 7674638258362913259556) (lf 893005) (lf 893005)) (lf 102264782405656))) (node (node (node (lf 9887797121271134814221) (lf 8412670155297269645356) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 4228259887) (lf 138002265882656) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1044912086343942156) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 1071971072872398928) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 8412580091001303466042) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224218816401005428890) (lf 1130514569895690302) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 693636811892932630) (lf 6510321749) (lf 6510321749)) (lf 3522875)) (node (node (lf 51129505521691) (lf 123158993305676) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111747289283) (lf 7674539163777948139528) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 936838887815544864) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 1130507969470382092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 6124985642184786214924) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040706222) (lf 8781695104366632828964) (lf 16040706222) (lf 16040706222)) (lf 7379472334386467536924)))) (node (node (node (node (lf 1335429) (lf 9150422815860589019164) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 134700107235348) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 7010456379322219577356) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 8191291208715307974694) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 112163071557696) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 1130525563267301412) (lf 4362477615) (lf 4362477615)) (node (lf 1827027) (lf 936830091722489876) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 8560226106682844512324) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 9150611983537613340730) (lf 1253401) (lf 1253401)) (node (lf 105565935583390) (lf 138003608223832) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843297) (lf 7674701301061115166742) (lf 1843297) (lf 1843297)) (lf 3260753)) (node (node (lf 4228112411) (lf 9150612004428334268512) (lf 4228112411) (lf 4228112411)) (node (lf 15503843529) (lf 7010510420318724866056) (lf 15503843529) (lf 15503843529)) (node (lf 7047274597) (lf 936853181466918944) (lf 7047274597) (lf 7047274597)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 8412697168098940895260) (lf 4630814725) (lf 4630814725)) (node (lf 102266259726498) (lf 137998776336406) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040845519) (lf 828753600296828940) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456441) (lf 909828291610361904) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940489) (lf 119860458373196) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 1130500274902138922) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 8560036929110215540756) (lf 66526963769369) (lf 66526963769369)) (lf 3277079)) (node (node (lf 84122707067016) (lf 123158187999296) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151800) (lf 5682263782215928414216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 84668301180954) (lf 140752589668560) (lf 140752589668560)) (lf 3539291)) (node (node (lf 53330676293661) (lf 1130493675550572552) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399365) (lf 909828288926007304) (lf 14027399365) (lf 14027399365)) (node (lf 7449976907) (lf 747687704002871332) (lf 7449976907) (lf 7449976907)) (lf 109961363914776))) (node (node (node (lf 84122371432581) (lf 8043618180232095678508) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 137999044771866) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322191048) (lf 7453340366678639755276) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007229) (lf 104465953390654) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1130534360165761072) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12765561280206010400794) (lf 909808494495481876) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195179)) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (node (lf 42336097181763) (lf 828744803935240200) (lf 42336097181763) (lf 42336097181763)) (node (lf 107598678076771388835266596) (lf 8560145018799807512602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539303)) (node (node (lf 11476983971) (lf 1103463281961631756) (lf 11476983971) (lf 11476983971)) (node (lf 6107553867) (lf 909801897425715208) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 855785095276511268) (lf 7315497005) (lf 7315497005)) (lf 105563317338136))) (node (node (node (lf 112710479093893) (lf 119858310889516) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 16845045792) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 6051207677487115059220) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 1071984267011932264) (lf 3252619) (lf 3252619))) (node (node (lf 86321931657349) (lf 7822320309438543102010) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107357) (lf 1130531062570352702) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 936831191234117654) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 10478164982626875818004) (lf 136353133035596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125907840344261) (lf 747672307484590088) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 792724797103849504) (lf 61029942616103) (lf 61029942616103)) (lf 3506553)) (node (node (lf 1368103) (lf 1130525561656688652) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 7010429357724455305228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 792724799788285990) (lf 811059) (lf 811059)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597603) (lf 8043681221830785957916) (lf 1597603) (lf 1597603)) (node (lf 1333122667527831560) (lf 1130488178931875862) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6375989323) (lf 747674506507845644) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 828759099868315690) (lf 958549) (lf 958549))) (node (node (lf 113261375897744) (lf 125357211287616) (lf 113261375897744) (lf 113261375897744)) (node (lf 11215908654132681342992) (lf 1103478676869480486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826967) (lf 6272631656766815633428) (lf 1826967) (lf 1826967)) (node (lf 3211535) (lf 8191291228506517274698) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 109964048269376) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 1130531064717836382) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 8560172038198548529174) (lf 53332690018337) (lf 53332690018337)) (lf 3424597)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (node (lf 126457663258818) (lf 8560036922513145774088) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500738633) (lf 111056580591648) (lf 66527500738633) (lf 66527500738633)) (lf 8264843990133075312664))) (node (node (node (lf 13221568645) (lf 9150593952646429409308) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 134700509429786) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 828755799320117260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121531563521933496) (lf 1044936280431722544) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14026940553) (lf 136353133035596) (lf 14026940553) (lf 14026940553)) (node (lf 170428463464470) (lf 1130517867088445482) (lf 170428463464470) (lf 170428463464470)) (node (lf 12691900403601361141784) (lf 8560081965106489327636) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195163)) (node (node (lf 101165338624136) (lf 8043699260418551283784) (lf 101165338624136) (lf 101165338624136)) (node (lf 1597507) (lf 6272559592575707807752) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 6493992588950267789338) (lf 827491) (lf 827491)) (lf 3342687)) (node (node (lf 87045020344130017658339344) (lf 1103478674856214536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399305) (lf 1044936277747367944) (lf 14027399305) (lf 14027399305)) (node (lf 7449894987) (lf 7010528450110397169700) (lf 7449894987) (lf 7449894987)) (lf 123155503644696))) (node (node (node (lf 109960827576452) (lf 8265042159511796252716) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486564) (lf 137999715434528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 7674728317161321299980) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25636487262) (lf 107764488273988) (lf 25636487262) (lf 25636487262))) (node (node (lf 12013756563) (lf 136354743648356) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 138002266783818) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868874) (lf 8781587009179482718228) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359031)) (node (node (lf 837756402579759250) (lf 8412670172889455689804) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042086981) (lf 8559964864919107715080) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681093) (lf 936833390794637338) (lf 130307497681093) (lf 130307497681093)) (lf 3457387)) (node (node (lf 15235113123) (lf 1130488178260787212) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 8560226073697495678984) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307430383788) (lf 1044936279626416164) (lf 130307430383788) (lf 130307430383788)) (lf 112160387203096))) (node (node (node (lf 918820095555379332) (lf 9150593961442522431532) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702699) (lf 138004682096672) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 8559964871516177481748) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 7674755366246876266558) (lf 3350935) (lf 3350935))) (node (node (lf 702645114753925252) (lf 8043699252721969889338) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 864795044787617948) (lf 1130534361507938372) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034719) (lf 6493992586751244533782) (lf 53332690034719) (lf 53332690034719)) (lf 3195205)) (node (node (lf 103914386137229) (lf 8412724220483030745172) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377247941) (lf 936823494652723208) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 1044926379994693664) (lf 131407277777063) (lf 131407277777063)) (lf 3375485)) (node (node (lf 6912598055) (lf 1130488178797658132) (lf 6912598055) (lf 6912598055)) (node (lf 114912724082829) (lf 666609716570521612) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 909828290939273254) (lf 2007267) (lf 2007267)) (lf 112160655638556)))) (node (node (node (node (lf 1409359877) (lf 8412634117704157593628) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702001000833058) (lf 1130494776001740822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1712335) (lf 76971719786508) (lf 1712335) (lf 1712335)) (node (lf 16712130791) (lf 792726998811541546) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 112163608428616) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 1130507971215212582) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287332425) (lf 738671708655091732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 8560289163674697580624) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 8265060184905422045248) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187619047604256) (lf 5460866824533992112136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600517712) (lf 8560226081394077073430) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211609)) (node (node (lf 12819095703) (lf 138003608412254) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 765686709349597192) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 1071971067906097184) (lf 136904835916005) (lf 136904835916005)) (lf 7084324427007554584600))) (node (node (node (lf 11074183301) (lf 112161729380396) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1130496975293464602) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632368042000) (lf 7010555458514021908492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 208914994790492) (lf 7674728336952530599984) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1543675923) (lf 1736788) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 1130534359763107882) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189259) (lf 7231979442191768993812) (lf 52233044189259) (lf 52233044189259)) (lf 3391773)) (node (node (lf 50031738707987) (lf 8265096218100487585864) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 666607517547266056) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 747682206444732442) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 87046201075363972785569808) (lf 1130514566271811592) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 128106595131529) (lf 855758701897170952) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545496207402) (lf 8560054952304818077732) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 136349643374616))) (node (node (node (lf 42334217805837) (lf 8412634126500250615852) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 16443179040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 8781559983183671934988) (lf 6107586579) (lf 6107586579)) (node (lf 17249018081) (lf 1044946176573243466) (lf 17249018081) (lf 17249018081))) (node (node (lf 46730922074131) (lf 7527136375461634375738) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816351084699) (lf 138003608961118) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321755) (lf 6272586621870053474326) (lf 6510321755) (lf 6510321755)) (lf 3359035)) (node (node (lf 981886983952621714) (lf 8412697194487219961932) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97926681115943860034904068) (lf 6493947543058389352456) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 747687700647411744) (lf 128108474179749) (lf 128108474179749)) (lf 3391859)) (node (node (lf 125905692565667) (lf 1130493675819008012) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860459299010) (lf 5534689831825006821388) (lf 119860459299010) (lf 119860459299010)) (node (lf 909391) (lf 936838888352776228) (lf 909391) (lf 909391)) (lf 123155503644696))) (node (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1130500274499485732) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 7010456383720266088468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3383707) (lf 8560226103384309628990) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 8265096210403906191418) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592303) (lf 1130531063375659082) (lf 4362592303) (lf 4362592303)) (node (lf 15101321435) (lf 828753600967917590) (lf 15101321435) (lf 15101321435)) (lf 3195211)) (node (node (lf 846763051944411276) (lf 126458065109076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172896167502018) (lf 6493992579054663139336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 936845484885409824) (lf 15504007335) (lf 15504007335)) (lf 3473789)) (node (node (lf 15436464295) (lf 1103475377126588436) (lf 15436464295) (lf 15436464295)) (node (lf 114912724033677) (lf 6051207673089068548108) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 1044936279760633894) (lf 2023651) (lf 2023651)) (lf 125354795368476))))) (node (node (node (node (node (lf 548883) (lf 7527109337371195686940) (lf 548883) (lf 548883)) (node (lf 3288653833) (lf 1103492969312894996) (lf 3288653833) (lf 3288653833)) (node (lf 1062963875027697804) (lf 8559964867118130970636) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056371) (lf 7674728331454972461094) (lf 2056371) (lf 2056371))) (node (node (lf 1216014783430770704) (lf 1523770) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 16040583343) (lf 1130514568150859812) (lf 16040583343) (lf 16040583343)) (node (lf 134154714497172) (lf 747678904554356756) (lf 134154714497172) (lf 134154714497172)) (node (lf 3326217) (lf 8560199085085080240196) (lf 3326217) (lf 3326217))) (node (node (lf 10671562903) (lf 8412724206189379584058) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 1103509466014089296) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 936849887629803542) (lf 14967070927) (lf 14967070927)) (lf 3178833)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 8781388844198808289288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 127555697704992) (lf 1908841) (lf 1908841)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (node (lf 95669055742114) (lf 1130511268676403222) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714443) (lf 8781388846397831544844) (lf 16040714443) (lf 16040714443)) (node (lf 206716307144808) (lf 855777393594843178) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3288604689) (lf 1638472) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1130525563401519142) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 7010510426915794632724) (lf 66526426865689) (lf 66526426865689)) (lf 3162391)) (node (node (lf 101715094462613) (lf 9150539929242110165056) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115557171377) (lf 630578720528236552) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668560) (lf 855768595756744730) (lf 140752589668560) (lf 140752589668560)) (lf 3391835)) (node (node (lf 35736342749209) (lf 1130488177992351752) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852041) (lf 8781442887394336833544) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108541542600) (lf 6494001601647080685604) (lf 128108541542600) (lf 128108541542600)) (lf 94568200896536))) (node (node (node (lf 4899086345) (lf 1409068) (lf 4899086345) (lf 4899086345)) (node (lf 97318390243469) (lf 1130514567479771162) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 1044936278015803404) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105581) (lf 1044931877553242160) (lf 2105581) (lf 2105581))) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 1130525564072607792) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765570287955625001034) (lf 7674728321559367811092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326241)) (node (node (lf 102815008792731) (lf 8486529204579442917448) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 6124994647185017716744) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 101165405241370) (lf 57731139018789) (lf 57731139018789)) (lf 3506533)) (node (node (lf 11476967587) (lf 1103509461182251016) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 8191237149027105013768) (lf 50032947060803) (lf 50032947060803)) (node (lf 892973) (lf 792723700276658212) (lf 892973) (lf 892973)) (lf 7822284261949826400280))) (node (node (node (lf 95118293082253) (lf 8486457131592242069548) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 134704133701664) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 1071933684510818316) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 127555697705048) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657363) (lf 8486367067296275890234) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227823600260169882) (lf 1130517868430622782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 8191048005539336503318) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 15944730714125) (lf 125358016593996) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 693629115311538184) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 90165859352608) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424633)) (node (node (lf 125355399856260) (lf 1130514566540247052) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 6272559594774731063308) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 828755801064947750) (lf 131407076245678) (lf 131407076245678)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1597573) (lf 8043645193033766928412) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 1103509461987557396) (lf 7046832165) (lf 7046832165)) (node (lf 5436465227) (lf 7231817308207136849932) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 1044926379995103270) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433759) (lf 116561118134336) (lf 1433759) (lf 1433759)) (node (lf 4362477613) (lf 1103509463061299236) (lf 4362477613) (lf 4362477613)) (node (lf 14967005335) (lf 81369766297620) (lf 14967005335) (lf 14967005335)) (node (lf 3260685) (lf 1044942872669519940) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299262110) (lf 134705744511064) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690051161) (lf 855766398478565398) (lf 53332690051161) (lf 53332690051161)) (lf 3342673)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (node (lf 1892553) (lf 7231871349203642138632) (lf 1892553) (lf 1892553)) (node (lf 66527500755017) (lf 104459510726688) (lf 66527500755017) (lf 66527500755017)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 119857237147676) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1130525562327777302) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 7010510422517748121612) (lf 1712209) (lf 1712209)) (node (lf 141303956185273) (lf 936849889374634032) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 123158993305676) (lf 11879456909) (lf 11879456909)) (node (lf 102266595197074) (lf 138001058709546) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426767385) (lf 765693306419363860) (lf 66526426767385) (lf 66526426767385)) (lf 3326231)) (node (node (lf 101165338640532) (lf 9150593972437638709312) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620231151792) (lf 666607513789169672) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17181712592) (lf 1044919782924877850) (lf 17181712592) (lf 17181712592)) (lf 3162463)) (node (node (lf 35736342700049) (lf 1103473177297993736) (lf 35736342700049) (lf 35736342700049)) (node (lf 15638012101) (lf 936849886690279432) (lf 15638012101) (lf 15638012101)) (node (lf 7449976875) (lf 8560036937906308562980) (lf 7449976875) (lf 7449976875)) (lf 112160387203096))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 1130525562596212762) (lf 103915460010125) (lf 103915460010125)) (node (lf 8265082710607389065360) (lf 7674701295563557027852) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941693) (lf 1044939579503476798) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 134702926594110) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 936830092259754004) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 7010438362724686807048) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 7674728324857902694426) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359083)) (node (node (lf 12013854883) (lf 1130484879725854732) (lf 12013854883) (lf 12013854883)) (node (lf 6107521091) (lf 8560199052099731406856) (lf 6107521091) (lf 6107521091)) (node (lf 15906676941) (lf 936849888569327652) (lf 15906676941) (lf 15906676941)) (lf 7527172385566955733016))) (node (node (node (lf 112711552835717) (lf 9150566939844758159404) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 134705073340448) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7010438369321756573716) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7674728344649111994430) (lf 3260675) (lf 3260675))) (node (node (lf 117108525703317) (lf 8043681238323460374586) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953559213) (lf 1130534361105285182) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 82469277925398) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 8265123246295321624660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 792708304429383688) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208364209916567371814) (lf 101166210138144) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539321)) (node (node (lf 319523) (lf 1103509461450686476) (lf 319523) (lf 319523)) (node (lf 100344827939107644646129676) (lf 7231790286609372577804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1666395640378834994) (lf 8560081975002093977638) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 102265050841116)))) (node (node (node (node (lf 106663500726404) (lf 109961632350236) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400875) (lf 137998775877654) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 855760899175350284) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7010555475006696325162) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1130500274633703462) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577716375) (lf 6493992585651732906004) (lf 16577716375) (lf 16577716375)) (node (lf 3244303) (lf 8560226109981379395658) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233367) (lf 9150485886046581620800) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356162593) (lf 1130534363252768862) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 8560199059796312801302) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 8781397851398063046664) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 114355115524128) (lf 8121032805) (lf 8121032805)) (lf 8412417942723020161048))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 137999044313114) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 7010528436916257636364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058410180968632) (lf 1071957878195994672) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14027202705) (lf 119860995244116) (lf 14027202705) (lf 14027202705)) (node (lf 170428463366166) (lf 138000118513706) (lf 170428463366166) (lf 170428463366166)) (node (lf 12691900407449987383320) (lf 936849887495585812) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244315)) (node (node (lf 1269787) (lf 8412634141893413404744) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 6493920521460625080328) (lf 5033730115) (lf 5033730115)) (node (lf 843875) (lf 738675007189975066) (lf 843875) (lf 843875)) (lf 3408225)) (node (node (lf 87046200935750735069642768) (lf 1130500272620437512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638012041) (lf 1071957875511640072) (lf 15638012041) (lf 15638012041)) (node (lf 7449698347) (lf 7231889378995314442276) (lf 7449698347) (lf 7449698347)) (lf 125354526933016))) (node (node (node (lf 109961364447364) (lf 9150485875051465343020) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707655931444491223180) (lf 137999849668640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229187940496) (lf 882782498684698636) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25636487230) (lf 1044942878038360132) (lf 25636487230) (lf 25636487230))) (node (node (lf 14161240211) (lf 1884262) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 134704134553680) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868826) (lf 1071938082557329428) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3408183)) (node (node (lf 981871590655615122) (lf 116561923440716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 97926090784102505085681668) (lf 6051225685288554807304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 8191291202118238208026) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 134699569905676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300482) (lf 1044909887320686600) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1957999) (lf 7674701308757696561188) (lf 1957999) (lf 1957999)) (lf 8412670144302153367576))) (node (node (node (lf 918828891648401540) (lf 125355869110316) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702695) (lf 1130494776941264932) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 693635708623208468) (lf 51133264076869) (lf 51133264076869)) (node (lf 3449251) (lf 909831584239665214) (lf 3449251) (lf 3449251))) (node (node (lf 7822122132367603810436) (lf 8265060181606887161914) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 1130517869235929162) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 828752501456273430) (lf 6510338127) (lf 6510338127)) (lf 3227973)) (node (node (lf 86321998758028) (lf 123159530176596) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 74772696530952) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1071947978161569824) (lf 16577798375) (lf 16577798375)) (lf 3391869)) (node (node (lf 11678310562) (lf 137998641659924) (lf 11678310562) (lf 11678310562)) (node (lf 112713566560397) (lf 8191020978444014092300) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 936849888703545382) (lf 2007251) (lf 2007251)) (lf 116558702215196)))) (node (node (node (node (lf 2483101701) (lf 112160655638556) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 1130496975025029142) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 828752500785184780) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 8560081977201117233194) (lf 2040055) (lf 2040055))) (node (node (lf 5435957261) (lf 116561655005256) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 1130511269750145062) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769429) (lf 8781388850795878055956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 8781650092559614853200) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 112163071557696) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421881) (lf 5534653800828964536328) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517664) (lf 1044917583902081046) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227993)) (node (node (lf 14966579351) (lf 138004682154094) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 828759097586614280) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608659657) (lf 127550328864800) (lf 128108608659657) (lf 128108608659657)) (lf 7379472332187444281368))) (node (node (node (lf 13221666949) (lf 116559775957036) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1130500273828397082) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 792710506137124876) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105595) (lf 882802289893998640) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 136353669906516) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 1130507971886301232) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398212635) (lf 7674701299961603538964) (lf 51133398212635) (lf 51133398212635)) (lf 3178785)) (node (node (lf 10404224882845128286226) (lf 8412670170690432434248) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 15235326147) (lf 8559955857719852957704) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8560036932408750424090) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 1335331) (lf 1130517864806744072) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 8560145008904202862600) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630362445313294378) (lf 828759099465662500) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 7084387477402337886232))) (node (node (node (lf 9887652997286160605188) (lf 112161729380396) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 16845832224) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 936825694213242892) (lf 1745107) (lf 1745107)) (node (lf 17249018049) (lf 114361558040656) (lf 17249018049) (lf 17249018049))) (node (node (lf 46731190542357) (lf 7822284280641524072506) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 134705745166440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 6493947550754970746902) (lf 6241869909) (lf 6241869909)) (lf 3391803)) (node (node (lf 1286173) (lf 119860458373196) (lf 1286173) (lf 1286173)) (node (lf 112713432342723) (lf 828747002958528520) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497435301) (lf 792723697592205344) (lf 130307497435301) (lf 130307497435301)) (lf 3424627)) (node (node (lf 125905692565637) (lf 1130494775330652172) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860593516738) (lf 5682263784414951669772) (lf 119860593516738) (lf 119860593516738)) (node (lf 909359) (lf 8191291207615796346916) (lf 909359) (lf 909359)) (lf 126454038577176))) (node (node (node (lf 647185) (lf 116560715481146) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 134702523777060) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 7674539170375017906196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3178761) (lf 999903577189843006) (lf 3178761) (lf 3178761))) (node (node (lf 954848893111279748) (lf 116560715481146) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 532543) (lf 1130534361910591562) (lf 532543) (lf 532543)) (node (lf 123710025195727) (lf 7674593214670058078230) (lf 123710025195727) (lf 123710025195727)) (lf 3244363)) (node (node (lf 103364630315148) (lf 136353669906516) (lf 103364630315148) (lf 103364630315148)) (node (lf 7822338331541218279556) (lf 828752500516749320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 96762929217568) (lf 16577847527) (lf 16577847527)) (lf 3506557)) (node (node (lf 126455515504802) (lf 1130496974890811412) (lf 126455515504802) (lf 126455515504802)) (node (lf 130306155323533) (lf 6124994649384040972300) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635)) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p32354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b867da8f6703d608fc1238039157a2b341308ae1030206840ce8199162e28cc5288a751eba029c0438f611f122aaa7ddc31506153e2610389cb00a204347d14f5585060c4a570cf5502be3e6c5288fb503d6091c56680391ece3d84555820713962b84028812b14ea05845094f559eaa29d27b8c59f03cd3d567de89cb1f7604347da81eb048e2b340538f710c760c2c7c48315025206d451986bf1eaa199633286a702053ef67da81eb1f1e0a0c5558247040e2b327ddcfb500723ee67b380509f6b27c40f58fb314ea026c13c86430c823ed455e825b1f723eec0d0819d03322c5c5198a511f7e043408a810f1f793efe7ae8f711f46021c13481f715553eee0f58fb304f218ec7dd4fbd9426272c01e8f269f7307ac7d982790c763ee47ddcf81061d3ee64f881eb14ea00447c58a5102c63ed455e86430c82096c0e28aab04d2005404d8f710c7202440d0819d07be2c5c5198aff1eba03047d5c4c31f553ede3b986b49f6b27c40f58fb314ea026c7b88279045e18ec31c8239045a2a440088015004a3e2c528816300be1a2433286b31f6a0c3c04881a1033a0f7c58b8a3315fe030426181409f6b07ac7c08fb38c86190431d825904ba09fc7d74fb184ba3ebe0e3822c9f5b1dcc34a4fab828219a635a86691f531a5404341eb83d62b827d3c6651f4b1afc0db4fa381823e4a7d0c1b51f3f021c7cec6710d7d3e6e31d863902b13e26321863f0c760c2c1898279066507ae31d8f8903d62b34191830f01120a6a0f5cf7f157a07ac1188a91046627c47c48a751f1a272c0538f7104c23e3c0d0819d03322c5c5198a511eba3e6608a8f9781823e560438f938d2e3e4633686ab02053e3e31d83129f1b00e432180ad03c201cc0288011025605e47c5c1991ea13e260f58f7f157a190c045808f050609e45558acd046208cc54889f1007201cc10389cb00a2078409580111ea205e27c3c0c702153e1609580509f071a9c3b8867e87bb1b0410dc7730d4107ae0f5863b06260f74141827915562b3410081e3152107ae31c81eb1efe2af404481a1033a066458b8a3314a2030410d899e9f030c8c5704f7f8c763dca7bec3f507b53d5605d80c11ea93dee261899e9ef300bc02847518ef21d427bbc12702153dd631d86390e013dce13f822883d73dc453a41e383c600340f54f71830218ec31c8183030a29445198701819e0572338c7710d25086e5288a751ede3d74321863b0c72130c426821b0fce05040bd81790d6a1ae401b80770cd219c41f086950e020f44043833701522bd41fe8b089edf057c0b08163142627c47b6c03700e53d7631c8415133f3c8457f43dd9ece0bdc7b5828304f22aac5668209040e2c6c4e58f5d00aa267c1ee4f6b8c760c4c0d0819d1dcd3da67af8a909dcf18147734f678c763d960448f6381160c4a7b0c2831ebf07140fb4f5d8c82180c2f98033006a159a7adc6571d6618927acc00f002a07827abc0351db53d567a88a5090df02b402a43dd87ba168c43c48618cae19f63c1867d0eeb1dd431e43dd8c8218fc31c86030bf617cc2b0863106da0d8c437886107ba0f2c57f4f538c0a17cc1b784849ea318ec31c815c933f267c2c38eb4861b0e54214849a86170c34047830a8db7186c1b584848cf719ec36d4f4f8c3618ca0e8c1cf03a2183a7a6c2f11e6919e630b85a10c6118a623e87190c5219e43b64f4380d2102a79ecf3d0db9148631e85211e861dda7a5c73b0cf21bbc18d4f499e0e005a374c67d0dd20c6a7a3c31b056a1ba436ac7850da93d1628e87131e871de439b4f418c36117c07784868ebf1d7c2f747158ed21c52358c6790d611b8e395873d0dc53cfe38887258f0a1c9279ec7850ec519de33b86d905693cee31d82e105c60aac1134f398022004c2a14f3783aa0a041134f3580d205ea39cc27d044d115e28e87670ed21ce2226c44d011a115a799c61909093cc6005801306fd3cbe0e481c71e393cb61708f1d038e3cae13f82269e53125424680d89e4f02cc0284f25819603d2791c3411dd13c86211834107bd25ae4b3896d0b1225aa78fc0f50022079a172c63b05d60b9278ec63b05c93c6e044808d0a153c6630f86349e2f0bbc3284f158c420e52789c7570d593c462118f0f872a3c362b885770c1d3c2e309854f1e1318f43a187690ef53c1e0e481cb0c1d3c16310842307293c0e21283de9e03187c3184eff885a025277ec5fd0c12126a31bc65f0c6d3bee30e86349df313cc290472f8ee21cba77bc3bf00a93bd620f84549de716ac2d3861d0c6618fc3074ef181660152777c3bd00a93bb63b887069dd709ec2f34ee988460f5a773c5fb09353b9631f852e8a4b14943284ee3937a130c4e24ee18936188476f4ed586763b5276fc41d075a3b7619c83949da710747694edb816a0eec02a4ed9883a0ed41ca4ed7816a0eec0294ed587e6106c1eb4ed3876a1152768c63d06321ddc3bc86ea9d9f12b43144ecd85e61942765c6050bee3b2617886509d8f13841e585c5098e3b1631e87251d871e143ba4ec18c22189c2a58ebf8eca1d063bc87409d7b18142fb8ebb8ba6194275cc4e10796133275bc4dd0991110e221844b01293ad631386571d671d8c758c7850f053abe06b81569d5b0a140fb4eab8c2218a2754c46308ca005a753c2a905f20b320ffc1cd04fa07fa312c6110c49) (ReplayFast.packedGroup 6 0xf267ba8a17012218e400980bb01920f7c00489f314520f240b480609f833dd40cd8a2f214a0664512826f142e02840c080870d261dc435f902b13e6046c1018a1b1f823f82852c639082a428e7908a28a143280c84fc0bd0205427620a8086a0631054818503f957e0ac45104fc182be3dd40c08a1b142e3f0481f509b8d361ada53ec63b14fa3ebc5565099a1322942841c1c7210542661658abca12f0f7c56046f78ec21bda84ac1c704b1424e0638fcca12318ec11e8228a11f09ec2f2508d9fba021a845c1c703c13bb60438eed08694226043843b1ddb3bb434950878142295a842caad05962afa841c63b047208aa839c11120e540d630185fb2069420604c805f009641fe341868ca0fb0b2c10e507b84f20c3a829d053010d189e3088626a0f33d44064817ea0d318ec83450779fda299283ac5810bd11b7e3bc86dea0e7046c50b5065815e4192838c70f0dce1a42837c0af048e0a6a836c27705453f8605782471fc141ae3b386ec8ceb19d43875069839a09f411650679eea3b9a832c247053d418e13b81f6a0c3189c82fc63d0eca1de43bb505d836a416e7c886c28d931d643645059801600bc82bc17f02b529b68288a6ca0ab3e7c0dc50538eae1a62828d051142e04844d250518232045c4d44a6d945a29b408a89c2a09f190c31f812b065941360448f84949b1454526502584f64092825c5e5146518a6308845b094e137c314504984ee3d7a823c201150540fe321808f011240fc14d50459f221b3a821c52f0a15410631c863b02ba05643218011001603240f0903f848e05fa81ec66d152d40ee3c387278ef21c9a81cc6270566082418c46e989e2126a36ec6e90db91d9e3b48766a06f290c7ba8a248e271de438950358b0a40ce21585e4a0633fb4572502f95ca105c577502d8c7608ac1148011011e3d427bac1971ee940ae31c863b019205c40ad502985520c041675027850e409621085e48f071e143c186588d431a843b98680a04728f42db8a469dc73b8c4d35021885a17927c6cf8d05161b4a80fc42101294076130826315253fd620a8ff4a03706641895019841a29da80bc2870bc940460648f8a9f1b3e3414590110cd927de0448f6c93eb27dc4fa89cf02c227524fac16902c627d24fbc9f7146e059c4ec50158c760ae41854f8d9f1a40461438f6a9f9b06740854fb9812217927c6cf8d1f9a3ee40c086391eea07ac7bf90110b6e3c84809ca65030a28a27dcc1811f72002c50a8fe98252042a7dcca1502523ee27e6cf8d03023f3450a8f510022002c0f09000942b3fa450a8183142d3f360f58f7f1f1a40442db81811eea3f340c78183092a29c27e6c6391f9940460c08a590306061451e8f75143d3e367c681ea9fff16dc5324f8d8c760c2c18a82011f1a3ffa7d6c0871f5a1b327ffc2630bba0a52365c7710d953e3604e8feb014e27647c68a5493bb3ffc4ee89e0a01f02b4028500d882e104c7f689e715ee402e1da9009805e21ba803c6391e422aca802cf2114c9400e00d8060a003080410389ac9fff08dc1198a789ffb080452a4ffb825201427fcc6c30d071d843414fa18c723c844de466d83d6099c3f3863b1fee3fbc336819d1eea28ec185831314ae0c54049827f03062a4c7fc810b021a049c4fd81611f413fe631c801307be3fe2336c7e71fde2874336818514ad3fbe0538a568cdb1f9c50e81eb1fee099c04386970cda1aac52b8fef022e2a927f7cfef02053fe62db8aa09fef18e420b8ff59e422a827f7c0bb01823fba7f9c0ab010d3fc63c286dc9fdf3e2c51d4fed8c723c827f5c0a7014626a27f4c185031628da4eec23113b93f9e3b9868a9d8717bc31e8ec30eb53f96308867d8cfa19627f1c49513d93f8601c80729fbf1dcc3664fdd8d261dc43444fdb805e01ca7ecc6431fae014c09281789faf190c017803102f93df620d8f7c8ceb021c33a869c9fab1a5c0434f7d8c723df27e9c01104593f4613f822c926718e420b8f2115811f7e2ec87de8fcf07ac49987e69f9b3c845234fcb80663bda7e4c0ab08260a527c2c03100a12b8620d80948fcf3ecc7bf82830c8618ec31c8f67062607dc0488181034206640068015038a05ec1ef8ae11f0a296c51f89e314fa2ab45638ac102c6130c11a87e69f0b3f242db8267150e29945238afb014e10647c28f97021e28227e4c64302f618e44f08a79147a29645598ab9046e058c26187e695c306747bf8fc9143d24ce1418f5f15c11b4e321863f0c760ccc185469b8ec21aaa339c5d912650a56043869b052a19cc3694fab8ee21a9a338c0870ce219fa570cae11f030a0c0fb4ae18c8619041418ae104aa07ac31c800d002200547c58fcd011202440c081a100e60f7c0bc815f1f0206747d54f8180223e2c006826d1f963e047c28fcf8b6e2b0235cc7570d713e1610685b715aa3e144de4f8194fa28e452a8a8d150e03040538f809f9b0a0c7c74fcb850618ec1898fc9802a18e4048819d07be3f1e2db8a289f57287c52c8aad147a2ae455980a704ce03047c0c4191f552b8631d8fc683d7190c320863b03d62b847da82831f0209547e3c1cd04593f161d683809f8707041fe83f515ea2bfc016833700113f0618a81b49f7f18ec191830a9f6b2b845488fb51ece2aac101820513962c6c0178fbd876e01527c4c27f06253e0631d8f810615)) (q (ReplayFast.packedGroup 6 0x287c4e88a1b13ee070452650cb822a040a864c089011e0a7a861c1ef20d20f24837d02314a128f61e481ef20d228f40c0906ea18307bc8348a59079228f40c089e102c6194c55c906f833e287c08a906f05f206d2859c26b216542d604781f6a163045483750a38a2e422284bc6830e152b560f7906915aa2ab4048808f0c723c84560907520ef16dc56643cf8596001c1e7814495ab024404785e515aa29d40f78ad520d229642db907695ab18fc32181ef0122023c2f287e7065e41a431d8ad5051e23a410c830115612b560f790690122023c2f287e7159618fc321832f0792060456a863b052a23a42ee909915dd2b5618b81ef041a2b52822caeb033e28927bdc693010d3d7618b82cb10952b5685a8a829597421c1328ab083df024404785e503dd2a362b98aca94830b2c48041ef83de06745208a7794ee09c41398a9c94ef2aac1378aee94832b540f7819d1482023c31d8a77155629d45778b17151a2af411681c704062a42546c3c914a206047ae80870d2a1dcc36686b5011218e416581c3043a08bc7b78f7b028529de5208a77151a2a9a813c41716292a365468ab90c72400e2db8b14951b023c31d822d14fb071c1018a8c94ef07bc0ce8a77200629f43298a9c94fb023c103820314f9401651d8207147d29de1e48639200a28ec53b83c92033420c1018a38a00b07bc0ce90050ca6298a802c41915aa060404390030d261dc434481ef033a194c047863b156208a4848822f21622792801c1ef033a18e47908fa38ca63b9e2db8ae495ab023c05080a30132029453a8a5b13b229a48488f7d1ffe2962520c19f03df07bc50e82071442431c1018a1b2106287c31c8a330b6e428a336c639082e40120f7c1ef0cda29040d08a628ebb1de43ae85ee8cdb0ac43364a4d845e0872520c1011dcd19b60f78a568ccb18e431d830111c107be801866503de19b47df8a9a8cdb199480181ef0122023c54b86d30bca19b20f7c1a101420f240c080910c72290452686c30d8a1d843ab866b0d561a6456a820703e207bc51f8ac70182021c0048415066a425a56ac115030200040814a4d9482045405081810376293435687570d3206840508181040e07c45638517010e2b0c4999027159929360c080a1022a06ec0d083c915aa29345274ad583022a060608102948306847df8add1482080c5404a418792290408a80a10302420c5578fa304d2021c20a8fed15a929de79090228ccb0f24801811501420604047866514762a7406090c113be430c0af816113f627dc1179019152609ac16590c91fc229dc0e090450439432654e8a9304d608bc0c08a97218e2aac7fb8294a18f0244862c08f0bc94066848823f2031430e86089df079228ec08a8181011e18ec83782cb152608b484881c72033406454b50c1879228ec801811501420604047863b02c606d483786c505961d5c549868f045208bc85ec01b00bd41be06090ba8ccb0f2408a80a103020ac452180c10cca41760af905c8ccb0ac40808664a007040431d8315061642f4158906f0ccb400c332801b003e27945418fe11f8119961e48a430182045405081810096199433f5003872e4304573900315c60e8457450c1874e2ba2801c3c91486030408a80a10302024404481030d4e1dc434486bf218206dc286844f07c20ff480189e4a18302240b081631406279401b83fd00e941be1e4863b06160ac452180c1022a02840c0815f20de42fe82d81b6a0df190c1e4817b0c760c2c1588a43018204540c081030d4e1dc433f906f15d20e5c28680910112146c57383a1089e0ff4571506f8c860f240bd863b061604040d184f1022a0284025801f040e41bc81f50bd862a18ec18582ff153942ee09f8f910d6d42c600d816300bd42ae55e9083152141be047906f151a06841588a82a10f09ac1308abea05b09ac136907515dd3fd63458b159e422bea345c091011e105c83a8b1687931a2c0cd83c9154e42d45469069157202440478639042207dc58a801521560f7c58b8abb8b6e2bea345d0b1079206640c0808f0c7218ec55d9087153a295c08a8ff5217642f4549902d045a08bc00881c702b629dc0af90bf0ee61a2c02f89df2122083454b50bf8d2a1b0404382fd036942f61e48091011e3fb455085b70bca2aaa85dc01b003a277c81589faa17300841d1804a9feb18e47fa50b384e62af255dc08f157642cc7af90b78c723c8454350b395760244047863903ee07f400a83df042215e457e4abba0d2023c85985b7216a29e653c821103fa15e455d50b5811e3d7a7b4c08f1ed142ce04781f703fa07142c08a910af2084458d50b187923dd450e9069143e3fb451485b7146642be048808f20e942b628b843aa157024404785750bd142a620c8f5c94ab29648418a5487930664048808f0c720f24158820704062afc541908315621794853caef214b16dc839cf2115c93e760438f9d0375412e044808f05450f260cc8f7507923f06103903e87933dd40cd8a2f214a0664512826f142e02840c08091011e18e431d80870d261dc43448fc113a2006c1e4907313e603240ad815f00c2017c1f0822f07b640b45148a1f0b6e412a1e4cf751f82274400d819b145e42940cc8a2504de285c0508181011e021c34a87730cce1a4c3b886bf0d12022431c863b03de0f240ad815f036a017c18a822f0535) (ReplayFast.packedGroup 6 0x23e257cc139000a2be404b80a10146296c21490ef21eb295c879c49521e30ac450b50ef84ee0252875ca591f8627624f4c9e91f862ad257cc6391e422be285bc39d08693e6631c83df06760f6c3208277216242dc04a4af9831a04e400286391f321034285850d21d612545148af90182046408186a70ee21afc8768a6503760c5c560827721c143b651482b1154143ae1e68f98a1c73fe40dd4f999f3209ac0c68139010e1a5c3b086ab21c616dc24a8a290182040c08c8af8a1c73e64135818d010e1a5c3b086ab027210a487390db21c5439e87380c10206046458850e984ee1792871c13908523e64135818d010e1a5c3b086ab21ca0ac487390e3151b1784103820b1519438e13d90e2a1cf125451950e3800a438286fc08d01260a7a7e0c42d21b53e6631c8f2102723efc86f8fc11f3212548348fbb21230ac47fb4fc1a1be09cc0c68139010e1a5c3b086ab1f8241a455bc495143e03040818119156d3f0686f81392122438c09c818d04e6021c34b87610d563f04872c495143a0304081811915493f0617b84951f81438e09c800504ea438631c863f0852142c04a80b70a5d424654984952121437e09c8fbf157a41a455590dd892a0ac451950ab957a41a4555820321553efe2168fbf21b70a142f24fbf885a3efc04290d99526081c55650d784ca09bc54b50d3885a125404290cd952642461588a1e9f7f10b484741398c723c847df8139014229c27e1c275212104e67e18fbf162e2bec09c8aeb0cce001431d8f8882733f0c7df8b17027241a433341399f863efc58b81390ccf16dc55c41399f7e2a9c7e18b17082e063413980870272081c56343c78b6a3b0a09cc6950ee6199c34987710d123efc31d8275212208a411689ed045e06fc00d907500be0f1c09c8008a18740f454d50c1867642de057840aa163106c857c0b701292bbe0f58aee9f7f18e47908fbea0eb006c031504581422992816c08d05453efe7e184c3208a40b4572828304f23efa822cfc3000a18ec816831321a140b62618ff58ca62bfa7e1cfc3206609ec1428ac7040e2a9a367c63b20d21b3a7e1d033098618e47908fc29f8f028c04c89e29f870a1413d8fbf95823da61038aa095ab1c1c21b4aaf93ce096453ec2331eb90f1632186410c7608a41168095038e0f1253cc2311f1927de14383128d9f08b453e8aa68bd310ac2f4466b884e17921e2c0b104b907be210808585021792002c005014202644ec80a514d23df453281ef20d2296486385b714e900160f78091011e18e40028f2120ea430a002c08503de0604048808f0c722abc0d0819f1436431c0028f21078a19ac35a87730d2a1b3c043466b8282050c06082cb14490f16047809103de068450d906903023e644fb8086800b431c557819f034202140f781810c7218ec0af8a79000a3c847dd902f01820b2c0a285dd0d6e29d44cf876102c6103c1e2866b13e22c2447a8fc31ed100160af8a79218e023c04881ef155e068450d819f010a06040448639010e1a543b986b50d9a00147908fc7018205141658ee694f3431c047809103de2abc0d08a1b20d23e6453c4aaf83de41a47fa90c7011e024450d81eb04da2b547df8aae9feb431c0f78ad51fea02148348181010e40b47df819d03d618e48228f21215e03047e350af94be060404386970ec21aac85b504583de41a4557502d8d2a1dcc36686b5030218e4816814320060b2c853502d8302022431c9003000a42947b7c6391e422aee3298aba800b29d45778f6f059608bc0a280050439400e5588a3d9572194c55e469d8d3a021a1e4ca2f098628a209ecb170986267a042c1ef030202440478639079206840cf8085143604f451e8f2120ea1b3e81782cb1f7642c43674fbb9466105c5144a3da0d241d47cc4a1ba05a41a45589075216504f604283c9033e07bc0c08091011e18e404386950ee61ad4790907513ee04f409f80c11f8e28ca09ec3c9010a27dc34b87610d5606842788181027a0b2c8228a6293ef1a4c3b886bf034207bc8348ab1147a2962042c3c9033e286c86380850d9f19b453a408583de41a47cc8085027204ec0af8ad5030205840b18fbb082e3fb45148a0913ce3f844fb8a87045e070410e86cf0ec21aac8654fbb879a267a7ccd007082e2af250dc3c9034207bc83490af14362a4685990cc94370f240d090af02be060431c80870d2a1a5c3b987610d9a1aac53c8f2114363ffc53a4a1b827204ec0af819f15aa07bc834818102c2058c86589f313a23f8450d4a7983de41a40c080870d261dc435f8ad5011e2ac455e90c11fc229e21e4c3c903de41a40c0863b219e3fd486981a3215e07ac13680870d261dc435f8a911f3228bc7dd8a709f3307bc83490cf0792434c0d190af03d609b47fa81810c72130c7908a651f3228a2548c3c903de41a486790d3034642bc0f58639200604ec0af83c903de41a456a8ff50302433c86981a3215e07ac13680870d2a1dcc366863909863c84532816102c628244f38fe1152227da857d0af03dd3fd6048808f0c7217948548ff4a1a707bc83490cf033a18e486390d321ab400c58b50d3a1a2130c329899f8c72267a868c63915d63c842618ae4a19f401c2618ab8a19b2ac41368aeea08b432c8224fbb822a3eec0da50b7a196288a548c22f043a070454885b7216d293608881029437))) (q (q (ReplayFast.packedGroup 6 0x11c20e90ee808f27dc00180a30132029436989e9008e27945778f7d1dcd011e4fb8003014218e47908fff13ee0b2c3698aab0272000c0518099014a1b4c4f486390c76011c10588ef07662c6a4fbc0030146028452d80030132028487549e98c722b0c58489e90b6e2b32369c6d30842423c00189338146028452d46d3800602940518097000a2b0c13d866d88560252001c0030da619b44fb81eb0fce24cc1038ff68cdb1b4c00181390c8618e431f863b0cda29044998a8d059617741978a75156f0c5c4704a8d8da6290431c91048ccb0bfc332466d8da6000c09c86430c7218fc55b8933151a105c197866d1e422b9418b8664951b2af48348a8c959b3c8457b493392662b3255bc6d3156e401c20a8fbf15712ade20680849523190c31f8a5f85fe0cbc332498787c211421e2c41d130e09fc1e249878b6e2ab24c0c2b114511b4e00189f70da61f9c4c082072185260600189f70da61f9c7da80050c7626047c48aac930318e47908fce8da727dc09c86390c761b4c8348a9114be063404386970ec21aac4c0865312062aec1658ab6930327dc369906914be04dc4c346d393021b4c571820715392b8e4fb8a77010e1a5c3b086ab0da62b8c329820721ca2a9a571c9f70da62a361038aaa94bf18e452f4987a132261a369c00313ee04e455f8acd0da641a454b8a8d0ca62b1a546c495207d27de002863b13ee29065208a258856436a4c0c18d0316260424a8a24948310ac0018a41151a2a72520cae315ea10ac2f2828114812bd6001842b21b62a3454b4ae38596261a520c2071525261e09c86390c76240a369c6390c76421448146a78c7217644c34003800641a413b86a7081a17948548ae28d4f000c13b80050c760c4c369800304ee41a400286a70bca2be45208af495f342bc57346a7885210ac57c86a70ca62aea57cc42b083a2c22520c653012a02dc58446d38da6000c00282771f1d1b4e52080030da6436c57ac27720d22b8e00290e1157718e486a8ab88da7000c83486391576297c27886530da52aee52090e9000529060018277000a18ec1898a4108522602520c00320d210ac31c8a4114bf429c5584a41800641a42158a91010e04e431c863b15ea194c52082cb120529062148ab8930306340c78aea8007001431d910700051bf628b8980879f001413c863b061e0c8c52f400380060f3c57380b7000a18e437e908f15de3c84572809504ea40f237ec003079e1a9e20e8ae6879f001431c818d079e103437e850b211e143479084951f760bfc848804521ce2c44353905114ea1dc488846fd8c721bf48549027162d1bf6206908e879f06341e78429211e29dc04386970ec21aac87283cf08520634002908f14ee021c34987710d7e18e4285850d008a0ac424a8a1714da0bfc0dd43cf9482423c57c80031482423c53b86391e420f3c55d80050ca62c1455c80b70ccd0f3e0c680870d2a1dcc37e86cd0d6a04e458490ab133e02dc16581c3079e0f440a1821d07c201740af822f00f227c2520c00308561074582865316110cd63b986fc8007000c21780050c7218fc19a90428ccf09d404a43358852000e21781390c72000c520866715d62a740c78f2115ca423c53b8aef010e1a543b986b50dfa0cd45714a418c7210442078b148ccf000c8478a7715f218e4790818d010e199c1d38b0d14822aec5884b0d831a021c34a87730d6a04e4003814505962c3485546678c723c843338f9915761b4a7ccc6391e42290634a87730dfa04e47cc90aa8ccf1a543b986b50d261dc4383867f031a2902001c1390c72024c206866715d6063c790842b15ca29dc57780870d261a543b887730d121bf45718003205e40f62db8ab0a05f18ec7e1822913ca08bc1f2806295c716dc1e88ab107ca3f0c4f243358c723c8457281390c820cd4003833702822b8c105820302be2bb454183af0aba01047f08407070140763298afa9f33194c57d8ab907a23f0c1f289ec8ccf10ac206818d14ee021c57a8667074e2c363298b0c95eb1a543b986b5031a267c85583cf15e92be6553865315552bd634a87730dfa1ad40c6840d011a04e44cf90ab07a20b2c1f083e307ca050c57a89f114ab057c367c03b00e9199e31c8f21027218ec33390ab05960e2c47746678126194c367866715f5290609c8003000e012c0a2814104060b2c52a81ab0875286e5498fc313bd1b4e217863f0a5a04e431c863b162e29d48558517148104e6002813915f21b4c04b80a1014602945318a5b04f229a450ac41f01291b4e09c86d3142a286c14190210fcd286e50a86d320d243e457c8639157e3c8486d8acb205e440250ac6d3000a18ec13b831321f21b4c13b85e5000a3e6457c902f14351b4e31c8139000a43e4285850d026e011431d901d0bae440c88690f71e42125450a86d314da40f4887866d1f76030486586a706161dc418a91118d7e06ea887c0870d2e1d84355820714b6288406090caa21b440c885c005221318ec883c2790625440e80e85d715f218e488191059e4240ba80ed0f915f22bbc80b8af921f218e48478abf1e42021480e8ae5079a440250dca1b2201440e53b91009dcb18e4772850aa20304e457c8495144a2ba4060818b02323e5287fc0af21dd43f631c83dea1f71c1c21d50f9885204e287bc26704e22a5a47cc64100b60f94203863b0bb2) (ReplayFast.packedGroup 6 0x12f44b590d70c8618e431f832f11ea23e4056818d13ca0b2c0e18a3b0d2a1dcc35a86cd043a08bc7ed8a1b02be050c09f80c1079128ee51c8ac314d22c14053909c9473103c04380ab0152296a50dc02f015a19047ed80771fb227a61d8840293cb18fc2968639155a296455c8ab5062e27562618517125123d631f8643097a0cbc31c8641080e05ec47c86430c82096431c863f0c7614b44ea82cb159a130c40488f512022384426805d035a27624eac63f0a5a2ab44f08a5915722ad41f283170a2e24724b5c00313660b2c31c863f148223e62169042897b18ec25e808f030223e45218a47147609bc863906f14a2420c7e18229045a105c51c89d5045e0034012896b0b6a026c51b496b8006269c1f383e5148a3b6c52448f9897a023c001863b11f226ec54e896b1562420c1168a8316220814576496b91f22c3453b48f991f22a844c08b0d11f22bfc25e819f203923e658684bd011e180c2fd863b13d2297c116801511f228f447748f98c7612f40478a5f045a08a411786431f8605ec84182170bf627a458681810be6180c31f864113ca101c58885850ac618c44b58301149e0ac455188f9143525ae58489f116360f944b54a5f93d22c34519ca33219928f658885851db127a658684bd0112023c31d819f13d22c541da8fd914be0034017822d1479297e0448054947b18e431d8a3d059604f455d86531012297c53a413d8b6e04f24f4c4bd033e2c34044808f0c8618fc31d8b1515f208b44f4832d05452be657c8abb13ff130c32989fe962b000c4e5865313892c3686384bc949f18ec50b8a2b149e274257cc63f0a5a18e431d8ab514b2433c55c851706022402566c63b13da29c45828a4f82c60f944034a418c7e14b400186390c763b8c4e289bf1352145c48044bd897a09d45208acd148629448708653149d2b36520863b097a09d4116800d00062b344dd8aef016602548708b0d21a21a9a566ca410c7612f413a8229045e3f0c841818d15ee2b3457c4b11816600347de4b0d81660e3402a4af9800627944de4af7816e2bd620e8094959b12f431d8275045a00340598095071601524f2c0031396105c4f249e9816627a250ac0b71429290625e842b04ea17924f4c00d1ff5279600189b1137e26b44d0826f004a0f9404f85b5a11a018a25ec4bd13ca16d453b90ed13d216dc5204a33946616dc5554a33856216dc5194acb89860f241588aa6951b0bfc40248ef800626c415889a48b6b12f447744bf805e01521e2c2c9098a12fc2da85ad1d850b1e16383c493cb12f4215827b13ca27de059809493cb000c4d889a5056226ea477d0cd156112f625e89e513ee23bc53bca1f15c923be24a906f1ede0b2c24a80b30c7218ec53a813d13fe0ed47ec88ef1012297e0b189f093ff2c5c31f852d13fe2c2250fc5b715dd27fe31c863b0596194c480851714e927de00189bd0b6e272a369cae70152298a25ec4bd0da5267e1da88ee9267049402848ef805e3bc2369c495200512f613d8003136602cc33641eb83d609ac1348a9c83d723bc558404784f60a8a002c51709f5000e7f68003000a18ec7aa8047000612f413f8287143a07ac86c85b71ed112f631d80050626000a023d10b000718e425e9073000612f452186390c7600140ae8011008e2a748348ab10b6e3ab45774047808e12f41038abe898302ec08144bd8c723c8426084bd20d21b4c7ba89f7098212f483486d30c7218ec002815d019202ec02389331eea42cc4ff899f145228240888a139f26177404349ff898212f483486d30c7218ec002815d019202ec02389331eea287485980450c8618fc4f489ff010e105c1e68a1302220cbc53a812d062e1f224ffd06913d21a5c3b086ab143e16dc4ff4a1f8d2e1d843558a1e949b0c5c0da4a1f949a284a4ffca4d13fd27a64f48a32943b2b0483b8aac898310ac86d84bd808e12f47ba84c10322061c50b44c1808e12f47ba8005126618e431d815d019202ec86b84c1143a27ec550811102061ab43ab8699143e021a260c047097a3dd410384c0943f011c321863f079a297a260c047207d12f60019004878b130425e8ec28273421c5658aac808f18e44f2804715de4294023813904ea2ac2023c9e5000a18e43208047143e41a413b83c514ee1b4c21783db07be43048774a1f8c723c844f28047000a287c7ba83c504ea2a345668ab31eea16dc8664a1f800628ec80c86d2878b190c31c863b07891b4e001906e808f011c50f809313ca41a453b86390c7600143694a77800600145248a512162408a50fc003008e024c4f280050c7218ec57a841d1491011e4f28003000a18e431d8429008e29dc83490b30da6287a53bc0030852011c4f28a770126001431c863b143e2bd67ba815d002208b47908ae3a19a2a34566c5b721d92a365198a4185622aaa50fc0a5081a024c00186390c7629447909023148e420c7e18229147227541178087003e0f947ee806293ef06445198a2913d316dc50f49e584f640ca477c26f15250f167cd815d01920f1404a46d382ba004483143c5815e05fa09cc003000a18e431d8a4315623f4c0ae4047832206545178f75149d000e0028003012e028c052804702723f1c5618f7d208a0f3c1e281ea879f0a1c80f4139808e000c05083ce808f000c05180a114b6001400180a30132029436989e9012e)) (q (ReplayFast.packedGroup 6 0xb2c35a8a40897f02d431f8643065e41a45568abd14b20c5c1da84bf14b2266c32186390c7605ec3f189e0878b103c20b8b08827b001414a863f0c860cbc353906903de0f1416586b5027a18e43668055085214bc285838f011e07f2366c6390c7e02240469042878b18e431d8aad157a266c52c831712560f14474413d93ca27fc1658ac714e20c5c09e46b58c72190431d8031005e3f5c01a89f5081220241e588068d4f41a435a8fc112510a5614a8003137a1b340024295800a0a5435386cd816609dc83486430c820a7c824825b005e01541c781fc8d4f000c4e5800320d2240214ac295000a09dc8104295800a41a414a84bd95ca2ac45128a1e8793021c34c87570e6613ea14ac005052a2bec5128ff4852b00140f78b15016609dc83486430c82412457c899f04b60a7a0f7ca25000b001425e8a43147e190c31f832f146e0c5c14a8a42838700d476b4005838612f4572800503de1a9c577800313760f242db86cd15611a9e55f8a9d04122bb21e4cabf153a2bbc31d903d079208b40e390468793023c0498ee483df2b9400189bb15d6130c0f783c90d9a2bbc30185fb0b0a1a9a366c0b50c86190431d83bf1f960154006802f04ba08aa1e4caeb15de3e8c55841ef95d6298c31c863f15ce14b437e4005957e2a7400189bb000a07bc05a83b5079119ce01980548793000c4dd820100aa00cc54141ef885a4314772400595d6130c00281ef1562000c4dd80b5157e190c31c86410c76240c10c886d04aa08247e58aec800b298c0c18abf014e098c5758415010e1a643ab87330986001457342958c760c0447441c38792070c14a8aa11fea2bec0cf8980852b070c047863f0c8612f419783c90c7619cc0cf8a3304521b34117866521ae06344028317014e0f3414a4805a07e2a5a366d0f114ad19ce31f8643097a0cbc339896a827b18e431d813d11c1070e31f84bd0792435c0c680030c72070c4de8aa115822bfc5328317014e1b347fa8afb11f2016c426850b0a5e201436287570d32403404348f995822994053863913ce0f1c0b180930a16177428690548d9b2b0453283170c7e190c197863b1566131616588e8838718fc32184bd065e0f2400186390386131433986cd11f2295c4d4802f015a291431d8093045208fc7fe48f9a1ae063400186390c7e0c5c05388f9155626c47fb84290a1614bc7cf880491f3029c18b818d0c7218fc86e8417010e1a4c3b886bf13ba213428588050a5d213631d8093083e08a4117823f1f92080454448058a1a02b401781b90376057c0868075088a014a366c4f121ae190c31c817b078e024c285850d21ea063418b80a7100a277c0b186cc900b0634366816305623f8c4e846cd8c7228ea339c4bd07921b3458a80ad005e290430185fb0ce63ef42c246cd8c7e190c197817b0d9a29d43298a708d9b18e431d83170d9a23e44ce89ed0fc7058c40783c510091b3631c8b1713e2130c0b1880e8ce718fc321832f0a5a19cc53a8a7109861a9a339c3170ce618e458489d5162d131631f8643065e2a5c47c884d158d0f1e32186410c763ec411441c3897a0f2414486cd1252070c05682c9885202520e1c4bd079218fc321832f143a190431d825902f60b244ec86cd0c7e190c25e832f21ae18e41e3841f0a1614340e143c78c7e1b3431c842920850b26321864104b2435c31c863b157a266c52c89e1062e058c51e880f0fc6201426e84c50b8e0b241e349298006272c480c5b713650f261e4863b050208b40e384bd12022a845608201150d240625e83c905023ee43208643050218ec114822d038e09740018901085a02540568929136d240631f8643065e240449480ad0cd924a600190011361240600186390c7e18ec4db8a5b158e02b42618095084214b4561851712520bec48043c9a18e0f224ecca5714fa277a1e4c4bd07922acc1658003137a2b0432186390c7e0cbc532831713b202b401789e3085a2916285852f14830ed402a49e38c7218ec470863f15f613cc29588e293b32acc56086430c8218ec55743c98792108425e90d7031a000c32186390c7e18ec19789d913622a4c54b8a57016a0b2c18b80a711c20f2c1e684c311ba021c55386930a161dc428684450d7e06e40dd816102c604344fd89df006e014a4ecc63f0c8612f419783c90842435c31c86cd0a1614340e180b121a60b2c4ec89dd005e1994879863b062e0f2c46e844500a9277600182b1092a26924ecc4bd0d9a213615884951441070e0c686430c8209640bd8a3d0596070c4f1884d13ba2764119809d043a0f347d649dd94820b2c426864302f6190431d83171eba201411989dd079627d401988dd056210244e881251dad2906001863b135229f44d049e3859618ec52d89e302c62a3251ec18d0c722ab44f08a5902c6027418b8a3b8372203c36283cd20a5286e34c80868d9b18fc32184bd065e1ad4366802f1522130c56588f515b925ae56388f98986199247ac129201d1b3632186410c7609640bd86cd059623d442684c314e229f44f6484d8c7218ec470884d062e08cc4ec48f58c7218ec52d89e3158e058c26188088d9b18e455689e114b22ae40b183170986203a35ac0030c7218ec4d989b713523b8c1658ab687930f2454982cb097a2a5c32186390c7e18ec1978a57062e238426188f9154d1a562078ff28793) (q (ReplayFast.packedGroup 6 0x95e0c58a8084a7095c327825292d70ce41d7838292671c1c21a492b9e121532494c0b107fa01da481c33907050cfe31e86f106350cf619f833d0c1d1e1601c8251080201da3c0c28706211dfe3bd873b0a391df61db86728ef33c1424d477786823c423b9c0a5216d1dc620890ac8ed3185c78c4761807a3c7a3afc63b1e591d660c290ca8a9b184c2a644818c2a120223fc61508fd11f630a847c88f7185423d454f8c26153a2a4c6130a91152e309854a8eaf185c78047558ed21d7a3a4c7690e911b663b486d88e871da43a1473d8ef21dda35ec7790d791c7e3b0871e8d471d8435146fb8ee23dea379c7710df51bc637986f08dcb1bcc372473b8e7a1cea395c73d0e551c6639e87188e0b1cf4382474f8eb21d523a5c7590e951c0e3ac87028e8b1d643a245ef8f0a17ba39ac7850e9d1b9e37387348e471b9c391470f8dce1c3a37cc6e70df11cce3ab87328e431d5c39046c58eae1b1237ac7730de918f63c0863c8ef71dfc31e47778eee18f23adc77d0c7919be3bd863c8bdf1d6c2f740098cde0022332c1830cc924060568f788cf3187433c48f98c3e3d3a47ac6171df523be01e8f248c6f185c31b48e9816a3b4a2b1c6190ac50b8631d82e08c63185c31844878c36121a26bc63909ad136631c84d889ab18e426a45618c3215822b4c6190ad1159630c85648acf18642b3448b8c36122a242c61b0909122630d84888c6b185c31a46338c2e18ca173c63b05cd0b8e31d82e285bf18ec16f44db8c72136a1e6c3c3079923860018fa090a3049c849484d80663bc2404c0b51f95201e00189ca900b000c4e147e3800626fa37ec00313791b4e00189b68d6b000c4d946b3800626b2356c00313491aae00189a28d33000c4d046978006269a34ac00313911a4e2e786508d1704840db4665817e058409f45b98cc619422d9c5d304a9130601788f4897f19841778eba897b022c2f34331806e03d2195c3310c920caa1e6c00504f23daa1e2c0331e4d0b1e018893283d71a24043c7710d650016002808703de07ac2dc8f5083d73dd4064812f097d04e604e8237004a017a043c1eb000a04dc001808720d204e4163903713762b945318abf030a1b4c0538a03017a043c57483c5033616cc7ca43c5800a04dc81b8a631406043c0f58abf15ca000c4dd86b5030a41a409c8643079a3e6a163c1eb000a3dd400185fb0c0a0b1c4de8ac114ca1b4c0538317097a3dd45148a09017a000c4de84bf021a299480984c0858f07ac0439069027218fc321832f000a0b1c36983c50b73066c83345b3882a1a2a1e2c00503d618fc321832f20d204e416384bf021a16cc0c886b50c7218ec7cd815d02fe02ec0568055078a040c35687570d320ed440243c5881a025414283b5078916ce0f59069027200147ba86fd144a3eea163cf75000626dc7f589a51352064418b82c7134602f408785b30336271420a8f948b67000c7ba89a5098341747cd42c7800626cc4db89990c8618e4320863b205603244d082591ea208cc428819b109616cc2dc82c71389021e0f58005026e000c043903713762b9454e8a63157e061435a86d3014e098c50180bd021e13047cd819b15d640c47ca44c195d2298c501810f153a098c00189bb030a190c1e6c15f02fe02b402a813d076a2b9a09ec0a70d2a146c7d38692810f00147ba90ed000a18fc32181eb065e199486b83cd027a1b4c25f810d0dfa06442608089012e201c04344c1800a07ac2fd863f0c860cbc33283cd027a1b4c25f810d0d6a17cc02a84c1077e18c415e44c1a1ae1bf40c888050d2e1d8435587e3032218e431d84c102b5201e7cd87e382be1f8a402ca39010e2b0c0538a688fc7064434987710d7e0ac454b8a571fde293237ecf75142e28840c380a7062e021c34987710d7e06ec0da8a2d0a2a057c517819b1f3512fe35a864300a2403c04484be8da70324095904d1ea11b3612d8295815e0a8a0f5c1eb000a3dd42fd860520c6004425e8f5083df000c4dc41eb800a07bc572800313761ad405986430c7218ec02881eb1f8609d4116801102b605fc0958ad083d7000c4dd86b5016601445318137206e06140f58ab10b6e2bbc8128ae70da6103c04386970ec21aac568810d030a000c4dd812b214107be002813d0d6a02cc32186390c7601440f78fc304ea08b4008815b02fe413c15141ef800a07bc14a46b58062190c31c863b20b11a9e0598fbc897f05fc7cd42959eea2b8a0f7c27b000a3dd409e80b30c8618e431d81ef1f8608b4006801100a2056c0bf812b097e288a0f7c27b000a3dd409e80b30c8618fc32081ef052a0cb414d825b205600bc097900e897f0ac454d42959eea43b409e80b3204a190425f802f00aa0a544f48076852b02cc0178055052a04ac812827b1eea17942f18091206a3e6c1de80710d4e1ad41588aa307c62a7a35ac63f0a5e17cc302848705622a8c4fd8aa5153e11e44a9851b14ad1a9e31f852f0be618142438a2b142e27cc5168a270a3611e41f18952897f04f414a812b1eea190c2fd860502fe3e6c25ec19b09350a5605986430c7218ec0288f79001600c482b41ef800a4104048908e827b3dd44774005800a41a409e8a2520dd04f60029069097a18fc3218295065e0014834863b027a2b045328ab3062e131209ec63f0c860a5419780050d4e07bc09e80b5097e) (ReplayFast.packedGroup 6 0x62c7cb49cb80c2272c071505f89ca147a828c2ed20a11bd6010804b06b21bd4340505d89ba19f282cc20104062e8a5a6cbb1022e2d3282bcb51021e2cea82ac2ff0cb20c64829c6f10f1d2e961008ba49db70bcc76d5051829e05e2827c0bd1f29411e08a811b18e141165b6820916dd410e10582131ad94106174832e996b32d459b820b194540fe10382031b7d40f600681f69e8f062c0c68f46a06f182430681d6a04f0bac17041eb813e063c0b384c3139207ac813503585b20aba819c02f015a014a37fc40f07c60f441ab86f70dfd40c62158394a05f15e47cd4d819b02081c6ba44bd811a12f2815c33b07ad409e05f81670281133e267815ca04b07440fb502385da1942810c4c3028911a623483490c1d4076065800d01e9406e2688f2287a70f4c538501986f600f42b3501383662ac4312500f8c1e109c1a483d8a01b1d943a08548a00f18ec17486509e2f198478b50058062015a801c353200314d42a444758bd611d42a64fff8c9e05ec0bc803700ed167e29c859e87e31d6c38183f09ffb137427984c69ff70bcc2e9807104b10d8e1b18373002d3fde17f831a9feb379c6fa85b71bfd3fce04c801b0b693fbe30884a909d22a9a2cfc59f0ac13e96272861505520c047d24c35846e30d27f6c2af0c1d3fae222852e9fc71c6423d4fdd8ba218643284fdb990a058c5f14fd98c220c0475a4c3d846a08c461e4dc1984208cc6e04fd78a6a152a7e9c4e50c223f3e24f8aa69f630f2c2634d2788b611f260bc75b0e8a1522606cc0d1f62322c0b38c168cef19dc3c44c0d981a349a7e5c67b0edd3f2627984c89f8f119c26c4fc38036012c83f90749f830bc40bd4fbf85e20cb27ddc64f02f53ee630f863295872b0c3374fb595da11ea63ec61f0cbe18ca606cc7d02d230327d8c16102c62fb27d6c16718393e9e01d80769f4b171c10c87751fe20b327d1c6450c7e3e860e981d50c1d3e7e30781d51e393e6e0e281f895f32be417980749f3302dc2294a278672289a7c9cab507bd3e3e20a86fa9f13084c6fe4f7d87c60fac6264f7b815e08f403b4f7983320b6c0aa4f7584ea0a7a7b7c41d08a13dae2ca894c9ed3163c2c489489ebb3afc3134f5588d2124c1a2860e9ea30f941f18bee9e9f18445534f3397ea04645ee4c638e461a1a62cc65d0c3e0aec3194a239446318c20b8c589e5b006c1f280609447103c5114f27807a03ea792c6b90d1e01824cfc02b133d3c7e13f80949e3311e425846a1874211e4350804a9e230b641854f05817a03045ef46a18d42038a780c0d502b93bfe23c88689df701042ae81e69def062c85d4ef18082005a777c1c1046a0872773c093011a07e4006805495ff108c57f4ac183320b6c5604ee58b7a0bdc10b82de854b02bc03b429d854a022c14e44f989f2177432a4ee39d563acc32c4edb80e205fa76bc8d90b2e234a75dcebb06653b4e2168eea9d7727842974d4b83e637c23c6c73b0f19344632f865081ff03240aa40f981fe002c07c4ce78b461d5a62ec4850c12158258dc4610db52c5e13f8310962b13fc1ec4b0d88c21212584c0b108a52c1632f82b90c652bfe1a0839495f714bc295833313c20cb21c3c5490e861d4a1bec37d001e0e1a57cc0b100ed2bbe01d83f706760dfa576c7190ef52bae230848695d31c4c3a085490bd611ea573c75b0e9e16fa572c45f090d2b8e27884d695bb053c26b4ad586de3cca566c53d002d2b2e27984ca958f1c643b68eaa95871c5423e4ac184fe0c3a55fc3590dea1c2255ec0f309112aee29e853b002d2ae623084d4956f053c55ac46709ad2ace17586509543137c5504ab1a0d60c6a557c0ef090d2ab682f86249557071c1134aa7a0be3aaa552c7290ece3aaa551c5350b7d2a8622d84cc953f09fc16d901a953b105c37d4a9780160782549cf4d012927560da89d500bd2a4601e81e695132a440c58a8895232a4467181931a952a460c8818d032a339a544c18f031a3442543cfab0d112a0e0b4805e94fb18640f34a77813a0f9c01385b494eb00bc03a4a718a0e29a623384d494cb065c067815494c7174c2044a5f899e3aba52dc05f13aa06da52cc0b314af00d47774a51832e3dda527c46709fa1352524c1350215291e04f802707d6018a522c09308a1290e044829e947f02dc14f457f8af615fc30745438a86183a51ec279062128ee047810a94730d141a1860e946f09e41918a28946710741ca498188be1212126c24d130128be7f0824702f20bc41524a2d85e6096a515c19d062128a605b82a2944f0ebc1ca4a2388263172510c4110df5287e0448308943b067404a429b86460a6a50bc55d0b55285619386509413012c501d07f00c127fe387843a93f700f44fac0c7024e03d24f9cfab1f4927c636281b493db04a41e249e984f60a6a4f3c0b708a10c96192865093cb0b2c0c6813e93c70c1c04a49e184f2068450a49df834227424eec45f0db50f3e0ce83ce93b306dc03089d59fce1b024e8c2871dfd272e351868c93930fac03049c5816a3bda4e1c67f137f3eac12b49bd870226ee00a81e69373146c0db49b79e0e079a4d9c10313633c4c00449ad883a113a128c251049e19424d4c0150701269e28a90be934b1bec7d249a38df62b524d0c2870bcd267e23c80e2933b3cbc0f0499b8206426c0a0499988563b724c0c3ff00ed))))) (q (q (q (ReplayFast.packedGroup 6 0x14542898d8c9cff363c73c85171cfd471615582ad002d470e29e81d6a2c3458420451c1881246fe0588454a37b09d41134f3785be3cdc30740e381c60f740db44579d9e10c422b51bb86ea46e619d83d8a36f0f2c56551b58c3218ec155853d0c1d46ce4ee8454a36318848d44ee58a6e176477286568f9f12b42548f410f9d46062b091810ad146be2e38872a35b023c0d08f3aa28b173c8a24ffd8c32173c8114acb89ba1dd4392875b0e9e13cc5658ffd026e17ac2df867d2343085c8d051ab9e0e0782266c13709993e4e09b8f92a35318ec00b82ab21c1469e1ba84848b770cec774458986ea26020b6c4e902d90e1e29a85bb0b120e1a8d2c4f31e570bfc33e48c19e3a3cac17047f98ff21fec27188c08ff3137427487f8a34737dc1038bae955b184455651a185ee0b8a8cfc48506963d728cecebf0c49466e230848515d60cec8ccc03f0701455617f87830a32143c18d90530cb11e0e17f8eab22aa1d8c2888782a32f06b47fb5195a32a22bc27787faa32b139c27487f49fc70bfc7684955851e3b42412c5c50b862552411c82309ba138c412482392de13a44114f5d8b863d748004747a0023f8c3a3482b89da20aa8c9cf09200120ae26f84e51055408e31d9022a32301041c1518f8b8e1dea8c6c5d90ca9462e22d8fb495d30d545744ec183b63b028c4c4df09ca23024adc4df09d613944ad5187842e2a8a8c2c00d20c5460e2e185c710892b362b4856306f22b328c0c60b0ebd3ed630a8fb4a2ff02f486050038b2a400a8bec1ad03521ed28bdc75b0e9e16ea42ec5c310b916ee29b85d90b7545e62e385c5107921762e385c510b945de8bb91791032139c412517989d213bc4a9517789d61394276881aa2eb06b419f517385fe0cfa4b1c5c50b86258a648c5c50b8625a2641cc831922058c5fd4aed8b923702240caed090145c61a0842307b145be16f819902ad45b635e86eaa2d714d42e1854b9e12152a8b4c6210c1d2ace31d8ab2a2cf3aa42428487067603ac00b51658b2a229a8b1c595102d45861ef841b0815457e0488310957b0ddc55e515d85de34423a9c7530e8640028adc0c901e94566308861311a9455e0d6912b85f244aa8aac2ff2255454e13a822ca26f023c0489136a2a3004c00780faa29f111c04a514d8c2e19743284aa38b862a8a8a5c2ff0cad45260ea81c70ac544de116801507bd2a9624f8aa5226d451e87c8788928b127c2518944a28b0db42cf5143832e45060678156a27f127c755513d88d20f7a573c5eb15cd424e2ce90929af738bc6bd85171c6525362ec894ca27717644c751398bb225f289bc45b1ff944d600b82ad226711ac3074f3f88b62a8479f847a934702ac4d15131801e079a897c5f10ca144b6333832e9a23185c688512b95623aaa894c379224f077c2b351258c22185445f512386f2102a890c7650c4905b60d6816ca23f06cc3c8511d819203f2537c1c703cd29ae53585130a3629ba88dc5c312f52c2e2ec88d694d729ac28b8b0aa233127424f88a8a1d7170c4695013895a404a52dc09b14b5269e0c489a6945f02bc51740e580560392821c0a521d540362138f929b83162480646ff866e1bfa6c0d0431b0130f661e8dc08d1702843455099804a4262810c18f2041400e2e190029ed716247b549c9813e272277bc0c11ded2a0e0118a8295971374565511782560aea83ec26b20f91dc60548770a103006c8404eb58c223ad277cc4dd1df144560e781faa1b7103c86d50d583364352889c19b2195429e01190a6a2230bfc32c510f83421e0257cc0b115f129460678a50849b02c41265075813241d2886c6390c76056c009815901220f7c0cc80049d9f184476740d78336035a885c65d1f71441615c8c7c94bf066c52f510387b60f64230833b091144062168281012943e63b38626a1ef053c87350f58b3a18c2879c27703f9039623c80e4a1e3004400581e6a1db004431d82e705be0744176846702ad43160e281fa9f5b3e0c0254079816201e2736c1a10a15397601e80fc9c47397473685b71c453da62e285c312cd252e8628fad1a59251e05982a2899f252c7b4894681af035c26749d1815a2742875c3a70a3610ea437c02f077e21ba53ac0ad14e943a601880c7024a03da0f2c1c703c9439e23084d6a1cb066c07f45b5813e104c2da50e18c1e0cf486ec541002d436e19b83e307a14366189831105d23c7286bc57320611ce60e68738a1ab1094268850aa1a7033c7e64f778fc2076c3fe45e3818e3dda2f0c5e10126178a84dd09b0289434601a83bd00a515262e48548a01b14cc8068626a19f137c22d847aa19b05fc0ab50cb89a2055a860c1852181275604d89d4a18b05a40b08c10a187197429750c1814e3e5285fc185020542ee0c2909ea16f064c08150b387e63b54857caeb06fd42b6572837ea1570bb40bc50a9949e055a853c16901360182852c6a30d6d07ae01581eaa143008c04d89caa13b18242445099846e018a849c5390ac1424627d86e70d5d28561948a14a11f19d421c508d84323a9a843c2ed02ad4216330852aa107260407e507f822e06140dd4b99846a2e6253cca790d690f361e686fc9a4f137c69350778406373a839c5350b86152a5d2c5390ac52e565d28b94a0df14cc2a449cb82d2272a835c11518e541a62e980710815419e17d86589f2f) (ReplayFast.packedGroup 6 0x1d943b187511d622a8c8d086588f5f3d0425484ad090e12143d680f306c2005a3c1c78301e6459a3c1c48902fa0fdc88147058c42183c29fc53f21b907560ea88cc8a9b0d9424443878f621eb430d845f15ca277424280f30f5e0d2c1b083cb070e46c43dc42238a6a088a1f7c5350b863b5c76041d59fae1e0c256849f03aa20fc7a0879a83ab14d42e18fd70f0612b425481d509ba184c79d8f4108be1eb4242918f13ba0d2c382872b0cde1ebc3a183ef0a993cee7eb87831083127c45e478383aa3f5c2e1861309ba2a9a0eac7831fae075429a88410447172c11147839fae3d3442088911e7622dc7a087b31ffa12b43c14f3ba312127c79d4f4d85da053c7a68ab69ffb21043d984ad1e753d362848b169d7f170c75f41d585da0752111c5971d8107560a78f1d0ebe230439c82ed029e3c740ea801505c20c1c55b84670a0e13641118f4d07b13f5e1fc88d89f9f13942798f2f207619627cfd07108693cee2e58f378c262a9a3a9c7530b793cae2e181db0b2e3afe3128ebf1fad3b0e1aa8353127101b6036817e87f30fe44664e69829e0bb41ea8e49238925c61f688d287f30fb446983f907da39a4761865f23963cec4b84ec38a6a170c1fc86131cd2197c1768f2b0eea1c947cf84f3117a116c79781370e7a1e1c32c8ec305ee3cda7cfc65f1082076c309916b0b0e1d5a1fcce690cbe185c176814f08ce401c26c917107f205ea79fc4e511793cee30b861f13ba117c4c08abd0c622b941b285a701d646a279bc2a705c13cae30f8613130218c41a58587232539a61f688d31cd2231444c84f309ba184c1f691831e553b167d4833521b516f629a85bc9cd30bb40a78e69156e119c284850709b23a161ec800f1e76022c03b817a9cd3053c30b82ed0c3e119c26c83d51cd246048e24e698c763e7c4604e4981da01b40be497189ca25c262bcabd06ca4712573c1f30add2b2e0938178887f10fc8a7474f8696260238bc3cb06aa433c79f8717026e1d3c8c38f1c9527184c8b5499d869e3a2474283e518ad22b60bc817b006e03ea3e7c5610082078222bc63b1e6d0fb68dd88cd07da053c3e784571ffa2a4c317859d0b461784453849d161639a222bc3ed05da053c8ea8ab7235a267422b8ab70f9e0bb40a791d50c3218ec30f910508ce141c30784d9055a478a23dc4a511450fb646683ed08f60db48ee85cf1f9e168c7ff447b88ae22f430a8ae687db3f3c22b83ed08f6167422b88cd117a0a742f08b0b114e127472488470e230a3c44c447b919a115c45e88ad23b60d2c46284e508b62b2c24e847b0e221c94797813715252b2e272861510762a4c2e384f3026e3b12456cacb115a22ba8d2c725099122b622b8acb11562b2c456861508ae131c56591e522f246944464acb88ae0bb446683e1159622dc30a91d0959722f41f091791595479622b83ed8cbe3ff446688b322f2131c46288a7117a12741f64acb8796185456551e387b2003c07d81788c6f0ae431b51e1807605f28efc3630ac1476e8ee85cf1fff476c2b0499d962e183426c842507b2003c19d899d1ffe159a8c0c06d02f52c5e78e8b1705c125c626e897092cb25944bb4a938b9e0bb48c08379152547661479054a3af187c87a47cf8f9e23627e9c4e709ca22aa3e7c8cd08ae1f3c8bc8fd311793ffe17691ad1ffe022c79d496589d6259279dc3111e7546f621283d89f9f23643e78457224a233422b84c7117a45e47e74ae785da47424adc6470ad125460e391bc8e0714e42b244c792b625421f6c45b07960d3c218847b07da1c0c38b43ef87960fb41f78513046a2b9c2634ac7958e433a8e3c5c50b8e2162762cec5224546ee22b88bca247116c75b4eb988b63ae27e4c00d002a0dfa4a8cfc909ce13744a84fc992a613844b74aa587962a92797c45b1f912a4e17691d50b9e15842b183671e5e471a3e7c2ed0f9e47542e78a9306da159c4ce806d007a05f2549d1d70f9e3d3417691d50b9e115c549846707a6136422a9123133a159c577817aa247173c03691229527173c17687cf23aa47744ce856723ae0d9c2b185a923ba46ec183830507262a4a3e7c5cf029e47743e791db0ac20db41a5845711b222a48e791d9117947762e7800f00da0de48b051d98c4a1d943899037a19e23123e7d03723b647741b3836d0696161c0a5814f08ae16a431087cf08b247628eec5cf05da159c84581e105560b7a8ecc8a9117a462423d87190eda189446c5037a3b20b6c1b3836d0b5218840a587cf0aba471c2bc9036a3b347648edc53d0a76471a8ecd1d7060a051c0a785cf0ace078400a916100d202541c9838b0b51475e3318ffca3ab182c29e88c09223244449151bb85da0b8415591c6a2330a3c18c48a9a23222a4467849d117d44668db91190952227a8dbc8a3094622e2488c4a912213cfe26f8f3e916b3a646cf85171d4522868e282de8447075c11180948f9f18648d444579302115c1b4837b08be187c8da91c688af260422b846121ee053c26c84252375115e4c0837506de23647a088cd05da115c3e784a911411f3e3e788b4914322a441d88a10c2217348db51d38c221cf222bc8cd239622cc46287bb114e13cc22b51d1a2f222cc8db88c4a39f166c45351cd8b22235a8e5c4e709ba22b28e4d1c505c1471e17691c5002e052c4604d91a38e39ec28d8d90a38f)) (q (ReplayFast.packedGroup 6 0x159a531c10f217520ae0388a628b7b170c2de48239056208a882c5d3225140062e1900093a306844e85099813a4262881c65d0a552a0e04d8a829f1b17447c64ea58c763a927c8c1131f2140e63089038a1db0aac8764f4783063d1a57dc66115f5272e01189caa1ef0e74010804a8f1b00cc7a4451d8a3a1e3432c44818c2a120286ec6130e7941e614c8297012941c6270866ea0d700c4029503f807e0dfa558cab10c4d40ee0d684e90a3d3ffe27986589ffb00d402b492196ce34dc1018d3c923714ec1b485608da71b4c48d84eb12413f5e7db86809fa7116c23f4f8d8a7a07742b14f2782fe05ec0648f269c0b381400b4f8b802e052c8e44f3581de14ac0bb80d7090d385e27e8ab48da7137c27089188d331b4c79a86989b6b13f42954db38c4244ca61ec64902fd30d670a8c351b6530de61e8e17186e08dc6da4f7f82ba05ea6ddcdbb1c3a30fc11a8dc685130a2404a4dbb9b7608c411b8c389b77308c1198dba94f31b4c0028a790d653dce27285228eab05343aa4f3b8ca241e40bd4f3784ea089279acf7f1f1a08cc35a49c9804e27223e7c60b03921f3a795c197019e042a781c19902b92a5e0088a969dd305ec0bf8ea50192404401f800518af0cec00b48f198ae23c425188fc98af127c62b4ecf9dd214ec19d85669b3b3b3c647906b16791f0e28a86530a2636723e0c7c3093e1f02767cec116a6046c6774ec1821e04445bb4a799ee629e2752c015002218e40ae8f8b01223a8e87e8004868f0d1c1eb4e8582e204d2724c429072938ee17d831a9c6b0f542014e0588de053470291bd09b1381626b814d002d05260a484d698b3105c8bf48eb85fe23aa497c92f16fe40fc6d44c57895223b250fc08b143d214e42a849f10a524a601d89289547215c43a849d10d524be4978aa2977f3a9474086531d45113e20f844e962b38ec5df82071c092b760d984e715b923ae18088ea95bb10c42914abd9bf237441018bb0954f171448e492f841a08045c54927976a38d41038dfc922f3aa400b80eb090d068e08381a2922701c420349119222245c493849d125d244648884a3093e244a551cde9207e2e7a4f1c2af067925c601f80fa91bf0c0446f49658196033430747298e5237a41058b9e92b33f4c4b247af819205ea3aac46f09ad1ca610482131715195645985078862229a280d1470ca91176282852886a70c144f141d583aa06c4330852b0f721174278852f0882112428082ed0e52141c15385f920460ffc0bd813706a51ca6182838686a714d430988c5117a116c26f84c90eaa1ca20eac35303aa06c43a3916507f3117c8cf41d586a607548c183f9117a128c45343f985da06c44ac84450a5213c422e87af117a0fe409b8b171c920e248e243f98c260fe44624959917a129c3dd479f92b2128c253879e92b3214c25787a086a70d4c46c47af85da053c4ac87af162d25660d882ed235a14a242ec4f10a550d4e0d883531e8231623a3cb1b154d0d4e8c188bd0362197430f86310b0e0fbc3dc8613114e23141a984df23250fe622d84df07f10fb6310858483ab06c4176863b07da186c0ea86610ca217541f681d50a0318ec0d8861b05da19844ac865089ff0ce41c041d587da25c427f860d090a075442e861b0c260bb431d85d50ca2140455144ffa30625c41f6861309fe1d1c55144ffa30625c431183ed036213fc55391650c4a1d943a090010696122c07782bf0b56399a553c36b088a1b6c231852f0c8e100c781852895472a9c46284e1116516fe10b85be92e7053c26c474783620bb4230814f118200543a344ff83620bb40a790f705c23c7479a845d09fe3c7a4b8c8d903620bb431d914d0baa19741f6895993020fec2974747a1ee2c5426c45bf878616fa2c5c08b01120c42296c58b132d0fb61f691830a5a22f446284df1e6d14b63dc81b089f30bfc18c43ed89f21d1c2e185f905da18ec29685d50ca214041f6897f1312462c1aa896c8a0306c4330860d05da053c56e84d90a0213fc742452d83621ee42e185f90c260bb431d897f1312137c22d918b0ef60d2c1a987190e5611f406d817902fe04dc2648aa109e20f0c2968647080611144a7452d8ca20ffc29647af855a1834176814f09b239a4456474783620bb431d914d0baa06c43dc82ed0c7645342e0865d0c0218c42c383ef117a231426f845b0e8e1c5e1a988a689f313e43d7895903621ee417688c70e2e25b24acc4f90f5e25fa3dcc4fd156d1ebe0d882ed0c7617548a644f989f223623c1c6610a5d141e89682de89f306c432e861f0c6218ec30b83ef0a5614bc24684cb8c1e3d542b88a3288bb0bb40a391ac87f346943ba43ef8cba3faa1f6c3ed09be13844ac43ed92e613ac4b043878892110404a41d58c1a315a0d8c9711fae06c4111884283633f5c0ea82ad055618341f787af07da0fe41f783ed1fae075415682ab054e18342838f410a6a184c0af82c5118a0e1c3b287630eda1c9c3ae8eb10e761eec22e8659231a13e428f8303030e235c0d88a1b0d7204fc26583cb11662af41c88016870f3d0423885c30c4a3b3c2ca83868a0f13cc46243f989ba23121f7cfd707de127c111883e87df3f5c795884687db0754155860d05da053c55b84d90a0e1e0c0a781d50c1a13641e18ab709e23f5c17683ed107e1ee489f43ed9fae0fe41f683ee8f73) (ReplayFast.packedGroup 6 0x14340de86c11fce006c03083e1070214e44b280f50c36132c001905b06721984572852f0a56107c78a84831dbe00fc04d805d062a14340de86c11fce006c03083e1070214e44b2805f09fa205c67091e300b604cc19385cd002e45fc7838dba8b9b173418a81bd0d861c7c23883ab09661844830869789c220ba265c66115ca14ac297905b09fa141476f8339083e3c5440b83150a1a017404d81bd0d823f9c361871f0d36338424191e300b6186c238915b1f822a042598697017603a406590bf0d5a183c265853916aa16543cb469780b63f0419c841f1e2a00fc04d801716ae061434b4b57867200fc00b8edf083e3c5435690e122fe3c1c80e8b4502660c9c5cc469782060004060805f0d2e45fc7838b5b046a2d5a540cb5316ce0614540515b807e03248d4815c902f017482d8ae50fa603bc40b505b8cc20eb4297502b92ca03d26a6cf071521338e060814099c3198466ec4950a552e6601281391732017a2bac42509a240aa2aac1cd0aea07e202ec05d15c90c7e27d80bb045712ec0ab405d8456478c0af81630d2e01743c186610c36120c295831f200e0c142aa4b5f807e0e042ea80151522094a2aac39707f6107c01f83391e2a3b7c1c090250ab215542f28584863f186c330878300ba478c115852b09060c542868cdd063e12540af90e5083e00fc0b1869700b604cc07a80cb16be463c0098cdb072e0eac6708f0f19d1338605d809b030a416c83f4cdd8cc214ac0af861b0f0601748f181630d2e08ac32883fb0342107c1cb83130116114266dd1b916ce04546724b418642279a115c05d072e1e0c0b1815f23c6016c33083150a1a186c115832d06560bbc17480b715ca00fc241852b083e43942828ce3030e353407a80110176031c22881e107c2336c5a08ce099b7026c0dd86c30d821a6c7f3810319ba336a6a6c4950265338e8728697072e2d846a483ab1a9a125419c8f0f0266032c80e82ae9683057c08b918e84571984115852a851309947ce422b95ca198430d878300ba0e5c8f1815f02c61a5c20f8327065e0ba4872815f0cc2186c3c1805d072e478c0b18697083e0c9c197803f09060bbc327822b05120da45a08ce3152e158c29c8ede99c7193c34b80170a7a158c78a8f069683478c0af816300ba1e0c30d8661072e1a5c20f832704560a2401f89f50aba456c671810d022e048407a80c71681456e8b3892099c7198419782ef02d6058c04d83150a1a456c36181bb20fe061c671515b8b0e1434238871f096644b68bc8d3f8c224182144c03f072e13fa115c483007e198430d878300ba0e5c8f1815f02c61a5c20f8327065e0ba4177836506ea112411580f50572049c0f185ab002e0a2469f83ab1e2a42a60e889209a7f353467482b11e2a074469f4289872e16ac5ae8b57041e2da2115c3970022032c20f8f151dbe183c282857b0afa08ac1444327864e279a34bd10d0d2d279e32883fb13cd01768c6864f0cc22b9401f81630136478c18a850d08e242a4896915b065e0ccc428805d168233948f489bda3de1a1202ec661231a193c8ad833315ca0cbc29581a105ee00fc3c183fb0b8213c40b5815f00b6032407f8f7901ea0c1415c844300ba17444de825280bb3f9402e515b8f0646341fd86610a56107c05b83ad08a144b60af810d22b647aa854cae502be478c18a850d08e244b406486610a56444c0cd90a8a25b0614080803f02c6026c8f591ed225946363308ae50a5600fc0af91e3062a143430d900721ca47ac8c651ef8e4212c28f5c16302be043407a80c7237244b28c6c6610136478c0b18ae50a56057c30d900721ca1a5c328803f062a143423891eb23d21a1436287210376061c0c291ef0962057c8c651ef863e27d467151eb8cc2026c8f1816315ca14ac0af861b200e439434b8651062a14342388b6723d6061c8f6c1bb0d861c7c25851eb96c20c7c5af51e98036012a8dcc121022e2d02896c09b16ce339400d8185022a44b40dd493b811202442284857883646e202ec85700ba24ea8f3c2a9059d47960cd815483d3155c0f449e3802a004c4f151e38cc2337e7ab852e99bb42640128cdf00c6199c11a8cdca3b71be434851d58066079c0f085d10ac1474605a83bf08aa4024226841b081126e605489b89cff364473f51cb839a09f40fb504d818e41340854a3ba2d607f40698a3aa0db02cc83651bb806203ea8d8c0b7148146b613d902d1dd546961a484d909ae159419d91bca3430a140fe519f894e13b47a7518f988a36148c6c16902c632e48728d46886f103c21b41e9808207a243ac65d0ead0d2630484d709b20d248de486b884a0f5a3d1c60d0c02126a3d0d18d0f46127c3d047a990d621d425087a8a31b12b42538862a31713ec0a08fb70e611e2e3a5878aa31318442779060a303010462b4b0987ea2c22371c65d0c61132637184c88cef19dc32c402d8ba60a72004c337005a00228bfc493091a3e828b5c1d103f5459e2bc8a269faf007405f8161014205047eb804aa2cb02fc0c1814094130e841f38a08a29f14540c4868aa28f033c88946a1803a1a8289fc47906ad2ffe058841b07ea01d400783d6963f301c58f820b17fd15be08a8cfa88fb0dbc2e8859e83eb07d42b740c3818602f423e513385520aca896cff9009544a609b9028a1771b7c1664f099e12152284ec5d1213a))) (q (q (ReplayFast.packedGroup 6 0x46ae0068015070545a622f91689e7b0eb42b0494b9d563cf475345cd92961732417c82f222146761b78980a3271d5c32f82bb0ed1463e105821319453b362e98ecca2eb0bec4304fdb89d245d263ccfdb18f1304e6098d2302ce32126d3c20b042608446d3518d82ce30528bfcbe30a8e2fba8adc163036d2b362e78acc94672bfc5198406a283005400982aea267173c2b051278b8a13bc39e50f984b6199c12e50e1802611b485fc4d923ca1352540d19d200116562ca8a80a0c320a42728834a0b703bc76d501d85d64074829c2211141407600b81532391400e2e8837b224d3bbe12d80af00e93376274873c962719142974a5d86aa40024bfc39d1ddd00a652e80db0c8a00a40968cdd12fe2c4c24f88cc9627185c46c4a739192076c42149bb808226ec1c14a31953e09624e5ca9f04a925fe4e5897f0c3628c453989768e9b19ec3a64a738c32185c5338b13200629ca589ca670c32185c28a8b1320070ecc2d54a3194ba036c0148a19892a04b24f7c32f0579272e52e80db005204b43228cdc937b26f4025402992fe1914014847913de2bcc7ab852f0762272a4f7c3b714a5272e30b861b115100a64bf86190c2e00a453983b70b5500a6014900314ba25fc28d89cb02522b7c56b83bf14a5272e801851b14ba04344bf85f10bee126c50c900914a627bc5838a31013602d422780bd07c2272a50cc3b71431294e30c86170b5528661da8b0693b7186401981e7038e078c326864b2012213412c402992fe1914286852f0052276c539880914a5276e05a8a5d021a414c339900900aa29fc4ed80190252026c0b480e3143100a6322852f0a1a29744bf86190c2e00a480e9053201216ac0868adf13de04a404d816901c628c2829ca5d021a25fc1cb83bf09622b7c38d81291f56298c518501d8c32185c53983bf0b55297630b87bb023a0b0452e50038c3622e27e5d079065d3cde20d84509ddf2bcc0208c1896073f9c8534a6794d6299c28a851b160537be1fe86ce9b5f14cc60b4d2f814a43da694c6451a3f14142954d038b86464a670d141162d336e01a89029833186430d890292ff25fc2cb85991732303e30b894e92ff25fc30c8617181e128c4ca4c0f8c3222945ccc38f0c32185c120497f8c32186c4bd86170c36165c4bf444b889614ba5cac3ed170b0e3c2d5445785ba297c22b46e1a1f21b825afc4d921ca13525adc22105c926a600689a896af0a0c8124b558ba2158a5a7c3010b222d347e58626868f119c1a34b4d83e644ca5a5cb4b172a2e125a5cb4b040e080c6e44b4b9b5e08346f74a798c86190412a8a789693005400682ed11412d1e31c865081c702f40c280e2968b3a8c19d80049683117c5728485007e27d2563c49f158d2a0680184a3233928d6572803f09090b3618082a90599279e2e7856893af032406684d693a705a40b08c0a91cf0c0447348ef846a0f9c42f48d5830e02a434e482fa0a63fda40bc61509da1cf23f2c7e5146a05a44e947e582ce05844eb47978f2e059c0b08c188f2f303c0b48d28864f0c9c5f246cb801e01522e6cbf51902058c647432798f6058c6434241864e09022b7c16902ce34ba2afc1db11a9132e1808c0c864f16442cb8992849300cc8d54241932a16344cb41e98b3226520dcc2071865017600f804a8007198418a850d0c36026c8f1805d15ca120c2978ce10006043453686ad03d20bc432882410996092419185cd02720804347820d041e1b140dc818516aa2d1c1dc85590b4e0a0c812861d0581092604d91e315ca3384001805d03d229b430d866105e2194429582410996009429783fb0d5a107c18a850d065e0c9c1b783b904921754117805f0d1e1b140dc8187030a2d3a124c1150fc9090633082f10abe0904197824903c5090635686610a5e0c8c120855f07f61752120c55f07f6016c12083ad16bd07a68f18ae519c2000c536810d00ba0c54286861b03d208bc78b85d10ade1d84265456f8136009402f86890d1e1b2c36281b9030202040c38183030a336c06480ff058a3bbc2b781211a060b6c687456f969e3de45a441e9a3c6338400181e90ade132a356cb4d0242045468441e983d21984297805d0fe60ee4286831523c60174330852f0a56338400186ad004a1e5c11a80b7102e045408b8f751739205e3f28f7516911f9609082111a3d1e5e04d805f13c21a3c36281b9030e06145a781211a1d1ab60f4800319c21984297805d23c61734356856f099608dc3f2820d041e0ee45aa456f95ca000c086803f0add1ab604d91e315ca3384001810d007e017418a850d030a06e43608fe70272132c2b7ca9701e907a604d91e315ca33840018a6d021a1984297852b083e120c02e83150a1a186c1cb856f06723c542e686ad030a06e436081e91fce04e426546ad872e0ce478a804914da04345a984af03d2132c11b82010fda2d1c8b388748b9b173409081151a0917362e68b4a83d323bc78381e90c1d15be1cb8a6d021a107c01f809b062a279c1938b4105d203d487280110176336c0c181b90d823edc09f80491e6e2e6c1658ba88997132c090856e8b9b045c5d144cb9706045c5a241bd802203d2001d05b0cc22b94297852b083e120c02d861b06723c5476f850509fa000c8ad8fc08007186c265800320b60ce43308ae50a5e14ac20f8f151dbe00fc04d805d062a) (ReplayFast.packedGroup 6 0x15545f080a706822fc419c8bef17e647bc2078bf50a360e6421a870724021bea134c20506820ce45f78269080a47bc5f9839b127109a610280b50d9508162148be11c9212545fa8bdd040a2f942c0857917f62fe484482691ec62fca134c41304d142260c0825f04ce42d27b1cbf9030202d433990ef241d09a60c2893b0a360e948444205885212545ee848d1c9206044e789cd1dda2fcc134893b040a2fe42b98f0f17f609c47cb82b117be2fb451b82d91ec6015285ac9f717d109a67768bf308262fec86b8bf9040b08141048be3109a2fa20c0d0b5163a06041cb826917e602245fa91e307322fba85ac18104d22fcc14dc3a717e9060614d8be504d22fcc0c0841117ee06845f6819f147f0ac45ee418184d22fcc0c08be1147e2fb40ce819903422f747828bf7244a040c3578fad8e1e1dc251fc26917e624ec5f0829b17ca06041378a1b0d8a48cc5ee819f17ee145c51f9221037528fe044808f062a0c5c1518be8927702a45f0426985362f940448269163a24ec5fc820517c619cc13483b5163924ee1348b1d17c20a6c5f289cf139a12fc5f48263014e28fa25fc3bf01220224047829f1452115425f893a947f09a458e83bf011228fc0868058947f09a458e83bf216a2fdc51f8faca16b42d40cf8bdca16b06849198bec9f5b09a458e83bf0302286c78990b51f5a2f7285ac08923e53eb614d8be51f5a3c140cc92169f5b06040814269a16a2fb40ce819917c22f7478282691e261d62134d22b17f242d45f681a117ee48bc0ce8bdd03323c145f080a11f5a28fc14d8be50302080c5f18269143528fe20c841517f648ec5f8426985362f94047826904c628fa7d6c39707722fbc0108fad216d42d69158bf905362f940c0808f04de48cc5ee819f17ee2f8405090b5246e2fa491c923d0d7e48d291ec1811f1e1bec5f8841917f60ecc91dc34121ad48e618a8a28a46f0a6c1038be4a46b06ec28a8bf4a4670a6c918c2b117c928fe5f38be9047228fa917c19d1e6548b67d0822ca4570a6c914c20b17c9489e1f9845093ff15e40fc48d597ba15069128be08537472c5f3808f03ee00340fe80890a8201545f083970b020ed414d8bfb17ea2fcc5f6826d082602a428d89ff11a9489608b8bf48a83023c0fe8b110a822c72910c089011e043485a8b1d00a20034910922383ee2f92910cbf5216a2c745f0810d011201440198be3244208145fc522182422c7408683b700b142d65fa812117c12c462bc8bf8943b08e414f45418a8242d214dc57905362fe458e8541838a08445f1429b838a0a0c2a0800d00a201542bc838d07622fe450e8565025e2c4414d920ea43709b45fd826117d2160490d521fa3962f9a90ed04917c5486e0598b1d016e2fcc045820317ca487490d81f8a43b02cc58e820317ca022c0fc809701662c7405b8bf317c2005408a8185011a0e541cb8bf500ba146c34286830d8a484483f8bed062a162a90dc9cf139a10446758bf6a1471044851521997e602d41d98b1d23eb084c5fc50ad806a42b2776c3b5016a015451bc03317c608045f491f517ba2fac0598be1040a2fe401a8bef001e435c5fd82711dda2fcc51b921785622fb2776cbdd030a01640868bf501523bb41cc851b08262fc42118aff0c423e5c5ef8675086a0f8480d834709353bb620780a9076e295c02c805517de3d4400790d717f648545f2827117d604a45fa8bdd0a360e640c28eeca42b0edc2bc8ee707293ef67de8bf8a427061c13286faa42309ac7ea51b1867a3bc22aac25f04c2098c1338be717ca15545fd4b11801a07340e28253016601445f38b1123622fd45f98beb02522f845ee851b030a41b45f080a917f2043418a863703761afc1918be101522fb413582410b021bec2098bfaa41f2f8c906c20f17d1482e04680b317d248341db920aa41b00541ca85792417083c5fc5209811a015221dc3bf00b102ae055843aa07b40f402a5185a30a0152903c3b123c548160538be090af0fcc42b520389a23c82900c185092a2f728ffc2ed02fd47f61068be2a3f72f840c491f9892a2fda8fbcbdf03062f824f6d1f717f208145f189ed17d547de1db91f5816647ce02c812917d533d61d790d699e3146c2898d6892eb129c256897491cb0bfc18088e491cf0bfc473484b85fe0c044254ceb891a124c0e84c6b99da144c6784c039b0a2dc408c8cea91c723ac17f88df093e0c044714bfd8232047c0908c6a96430bac59047a98f5208d41188c028f532ff41198cf48f431e843d451f19ea2331a8f7d1ef19960f9c5f951ef87d60f8c5f8518f9e260022822c69b14c53f0e00783949bab02647e14da7806e03f2607c619181e165c4524c2b807e03f221bc3e3086d2ed605283a70876425c0254b7f87ea45c2594c617057a2b7a591cb231baa37f41018bb496472c8c105820516fd2c8e6d4821117152c86172819905bd06e60dc8b29164608245904b298416084c61541b9988206e459449278e52249a6c0cd81208a2de23e7c7cf03c532d660687e8995b08141058b8696f72dec6ae820b16d52dee108820516d92cfe65a8b7b167e081c6564b8981aa05525bdd18f04122cca5a5cb4b1712369c5bd8b4b1712369c5be51ed816a41aa49fc547127d47ae0b18a5a97132d2c1078211040a2e225bdc20916f5479605991e3806a01528dcc0b300b1)) (q (ReplayFast.packedGroup 6 0x273c4e684910932409209ec13d032a089e5f2807f044d065613e807f163a04f41a2825f063e2fcc1098bf90af206543348bf6863f04f403f8b1d04fa084c1d98bf884fb04f403f8b1d23ea0d1413e8be7050a2fec2bc831e868b0d145f9818115e90d161a2807f163a2fe4109813c868b15e436581810cd904f65f4813d17f20d145f2857921e50d161a28be9030215b45fd827b012915b65f483450302025413c8bed056248d45ee4345a3f601fc58e8203068915068e5904904b50c7e57f9216832b0ebc5f78bf5072e01fc58e8195244104f603f8b1d0416084490e8be480ff04f45fc807f17f6407c5f488d50ada04f45fc807f17f6407c5f4854101163e6c18f456d827a2fe403f8bfb203e2fa42c0831e8aab00cc845454180fe2fec80f8be9085604f45fc8181012a0a1418fc20917c901fe09e8bf900fe0c7c2b5856d17ca07fc5f3854117c600cc0e280170682485a2a0c13d17f20c7c2b68be50ad61504045920b03f1150609e8bf9063e15ac2b68be503fe2f9c0c09217084643bc906438d80aa3b9c7e1434597d22f8c13a8a1c863f04f45fc831f011a10742118bf317e20d145f48541071a21348f18bef080a3d44381917f073624da2a0c31f083a2fcc5f0842917ee145c294898e868b0c7c145808d012604f45fc8209041e2f945f18939071a19ca18fc13d17f201fc18f8be90412083c5f28be30066071400b8339068a475218fc181016627dc877827917ca27b451f8bec827b15045f989e117ba04f45fd83b70ae6435c57f80150d4e2fc47568bf717ca0c7c5fa413d876e27845ee813d17ee3ca45fa413d8a822fcc49d841313c22f744ff8be90aaa2f840c2869d0dce175c51b8be50a2e423c1f0813d1ec62fc209ec9ff17d215045f989e117ba2f8409e8bf4946f15045f9857922ce07ea4ffc0b3076e0154007921513fd15061df80b500aa003c90a854093ff28dc5f249e197d601fc0c08fe892732fa40fc81c511ab083c5f146cba2ce27fa334c9cf139a33ac0fd45e7803e1b2a2a0ceed17c9103619c8cf4840b06247c740d3816e24e2051c315221d01fe0698bdd00fe2f945f582b117da028c58e8181040a10345f48323062110360518227840e2c72102c279040e2fa203fc0a3163a01fc008857920c62fe41098be8814701fc1c780a301a6004c005820500aa023478a846b0935028e06988d480ff034c5ee80bb002610341ca822717e60ed458e8f330146020c03f81031f062f7a051c013081a0e541138bf3076a2c7406983b317f22f740c0854117ee064c7de8097014602545f48277245115061138bf3081a034c5ee81810a822fa44f080b717da43bc9184541802610341ca822717e60ed458e80d317ba48142f38fbc844f034c5ee85e70026034c2a08b1d1e6624ec5ee80bb02063ef478984130d0a2fec11390f717ca2fbc1058cf517f11506009840d17ea0e541cb80d317ba02ec1d8854117c22fbc0c2851b02061abc38786689f7b034c5ee90d301763e540698f32881b034c5ee90d301761034214841d17ee2fcc0c9893b11aa3e52794c205022e2f825efc3b3075a3ccc5fc90b917dd089e0088413044d19a685b90888bcf06145f042279d5a2fea069d0d30176004c0678bdf044e179c0698bfb04f60a1c1408be917da2f9c90282cb092a2fdc8068bf12042105433440d3844e034c5f480cf04f22fb40688f292465034e06980d10022273c4e68fbd17ca48ac0fd4fbd844e022c005820704123ef458e45e7819e47da113cbe123f22fec91780cf17be060c0678bdf21a606042f38095012e286c35c923717e2089c5f680bb00260c4c162814507bf12ec1ef5237a3f22fec20b81810bce025404b822717da033c5ef80d121a602ec794831317ee0b140c78669204147e62f285e7a3f2179c8fdcbe7084610ac5f885b717f547e649d92388bcf47ec21180cf17be434c2068a1b0d7202ec0088bf1045a0b14810842917ed089e0678bdf01a202ec00882f7246e47e435c85e7085a109c5fb8bf120420b2c11345e7a46e034c06889cf139a15fc2f3523b830208241058be913ee2c722f3c5e7246d486626b83dea3f348dc91d80cf17be063406980d121a6004c0c08a1b081a02548fc89cf139a10445f980b70afe40c490c8be8a477060404b893b012a10845f95239883a2fca113c22717cd48de5fd9235892a48ce3298bf6a45f034406784191e522fda113c22d204e089a915c57d0b06183a869d0d304be00440fb4739a04e1ce417350d384be2f941388bfb0bca2f94138842b17f506560c9818f032a2f745ef8bed24560434869522b80424896289841117694886289841112761bec383877321120f8479184bb0791459e4e789cd19d62fdc5fd81cd17ce09b4209893b002a48841ca9167076e2fbc58e92171e42119c0e8849917ba3ccc0c9867121ed48865fd8be70846485e2db8bf0a147062485150b18826105c5f990b117e1483e49d829b8536012a900c70b0ee147ce21a83e11ec73d8c79150b7872e146c49d843d216b0f848b85089927610bc5f891ef081e10d280fc42b030209ec4fb431f88562f840c082b117da0a1c85a813d822e0624208851b12760604131813d0d3a3e5c7ca815f0dce0c7c5ef4f63897613ea49cc27b203d1b2e5f08269814204840254205840a003c1348bf9138a1a9e00786a717d2) (q (ReplayFast.packedGroup 6 0x3e441e9903512220e5417582ef061624442f0864919ce0af47268e51227244ec24f8d4092230bbc3248621228a43d415e89111c9936de2b383af0ac5352e17c82eb05e6171482f8d4b0fea40bc0d684f11fee2ad437581371b6d352e17782eb05e61714875905f05f20c2c23386490c9e3e4483084f1156a13545328fd71dfa0db4673838f0ace0af446b90c51a9541866b08800a0bf192445988cd206b3e4452784fd0a4e11147eb502fa22235843c388af0dbe44a470b426f84de43aa810c06f01e9407e2338b5f15c93fa65af83af233509be23382f305d64674586836906ea3fa2135c26f04d6379a80bc5390b513fa65758fe916bd403617f892c8f331f743e681ad0f313fa68de8fd788ce2ad4532877891f34674233898115ca1d5c47c837b06d22d7c4fa859d1c921de27e2c88120ce224a7dfca6509353b8e17782eb05e6192455a89d714ca3b8c1d783b117f204ca571c13715c53ef630085f90c0e18349164837a2c620da7d9c0e901e2005a773c1831dcd2ba62e48ae897db060c5f64b6f80422dba7cdc61b22d13e461ea90e094f318ec53c4ec18c763b020eac54503a93e261038f889f1f02dc6994f8b816646124f4c0b713d11a667d986989f0702648f44b0988362c227bac42701093dae0b091649ec7117c51a4701832e1c027b0c42b0c723c8480b80049bdf02c46f74f51817a3e427a4c2ed1f153cce0e690ec9dd3035481a4ec18c863ba2089c1131d811d4e2e187529e5f137c7974f29a122427a792c1e303ad26b61d689ac9ddb117c7a084d502ad3bae01e8f489dcf026c8ad4ee381ea03e401f8b0c9d8704ac8f64ebb8a5e191c2014ead846642f273ac3ed0729389601d833b07ee0e0270fc41b244d386e0cb8442864b066478f432186420c92140c2811555269e08b89a69c33173c2228e1386da100a1dfc3bf077a41a26edc28303f9372619c8fc49b7b1b641594db98ba6408a6dbc6df23cd36c6279851c9adb019c05c4d61835a20ba1b8c0f106e212226afc1b30942417a49dc66105e23aec49d4d5d86c21212574c4eb15d12ace2e98ab28aa7168447a41cb8396154c5484c499c4a31241198e369a8317644cb4d358b9e0f541b384089a67108422a4d018cce35fa0a4c509029130060ed88d297d7034415747a997d61ea46004cf789fa293c42b852899eb2a5c72e4cf3a28228e2656cd6f19fa04545c54c419bce0b2c6f84c3b8a661522561c6151585309622f8ae5090a13fe01f84fe8ebb0aa43ae4c03804e0d5c8ed80608a230bec7a78eab1dc61dbc28886f11c752fee2d790ba97f31d5c15e4bf79b5237341588cf686a33b0c4a0835112ad2fd608a8117164d2fce0c281b697e304744dc4bef823a267a5f6c11b1fad279e1b689e697d7016c3d48cf3046e34025f4c05b046630d25f3c011002a3f24566838297cb08dc1198db697c70fac1f38e7497c319848034555847215525efc6490a552f7620a851509f52dbe1d08b6ba29e3fe413443dd823a26e41ee899e8d4302fc3504b4d82f600dc0bc4b1d963a42641198d32963b34d411a8d409623140c20e85288e9b2d343a68ae695eb03240ab452d806e01d20c0c1810b3614b44ca4ad5893e2ab251fca3f15aa2dbc1018d6c95ab08341008b6c947f357c5b582071ab928de013809b02c63c940a04a218066015a50ecd611bb614546ec49ff93fe384c6f2820317b527fe6568b97042236c22a4c3550a9127b6179817893c3192468f49cfa10e0b7a4e6c013001e03d24bcc8bd01be20024b5c96b046608d46e183eb1b8925ae4b582371c320fac70d496b9b6e0fac6dc4345868a31046128231187524ee3308fbe8d5b1ab4601493986d6122a49bc5d10acd244e2ff8ad482970bcc0a58f1d047e05da46ac0c113350b3610c82cc8d97418427684e912f11a9e2e981b08d3b102405880728cdb186c32846698ba6244a2f3c3f70b7515b617f83010f7d133e178832e868b0d1470f82351b910d1611b82331b7909f60548a20832b174c2054181899e3dac4a7413d815e08f47ba407f80fe2f940ca8bdd030204f413e904917c6486c90f427d84fa2fa203fcbeb032a01fc0c0826f17da098c5f48323053704b415d418183022fa403f8b1d040e2f940c08be9053601fc58e834523f9060614d813d011a022c0c080b721622fcc5fd856d17ca48ec5fc85731dd515b6208841317ee2fec2c08668868b071409e808b00fe2c740fc834517d2084c8178bf8868b04f40458181216216045fd429b868a0a6c5f2813d011601fc58e81fd1ec22f8c1088b10853706545ee813d012e01fc58e820717d202dc5f98be1022a061437d867f053600047ca429b827a025c03f829b16390d160ca8bdd17da48c413e8be917da01fc58e904917c6007c09e819517ba2f8408a80b717e6064404b91cb17ce4844341920e84fb01fc58e820d040e09f45f181c517c90c7e04581f684fb04f4045807f163a081c91141f1838a46c20cac19503e22f948798621063d07c609e819517c212545fb8189016e2fcc208827d012e07c437d431f827a022c4e789cd0922409213ecbf5027a01fc58e819504fa2f9433f80b717e60e9c2f3921c84fb1c6c33f813d032a2f8405b8bf3012e01fc58e820b04062fe45f18bf5074e048428d826921ee12c400c8bef08e2089e2ae896a832b2fa4113813d0116) (ReplayFast.packedGroup 6 0x704101907d1862314413b830e84870bac17783170616314200fc1150012011409c850d031a0bec096816b021a030c17982eb05de2ffc121824f0496369c6f780bb0a22125c1858d0f1cee389c6ec8e7104ae0cdc0e0801f1361144670e8dc71c8238fc68281c1231e095a24bc0a103060c5c0dd820d0d8633ec1f4c69b04ad0bee093807f049e092c64e820d1965063602280db1431002609c8115021a143400483e905f63c4c12b818c87d3143408a8139001202fc08682eb05de1b0c360869b1f6e095c1f48161092e04a41858b27177a090c4f28b9c892f0bcc3248b53050a301217dc50d022a04e4004810d05f606361f4818302c206dc053818d025230141258d0487d32ddc0948cee85f71b4406d81390a0a0454086850d05e61924080818b025a0bec142813705d60bbc1178c1d0b9a06dc0538c3f047630e483e907b18a10bee0c580db026e043428682fb183a17340db80a7187e08ec1228c390382308a17dc0db020204b41798649050b29d47f5900880130434061828504ae1a6c78986c300120bec0958b270486093c5ce81c117050bee03f8243049e32bc0e08c9c80130bec142818b01820434004812b191e0fa405381b680130bcc5938bff049e37bc5e68b8300122f121f4c13705e617345ff824f1bde333464e800919910bee0c6812b00fe092c659418d964e092c5d1413982d60454086850d01860bcc17582ef045e063409c816303063b9c52d86c30046006c34d8257050b0a14093812b16a50a166398129167904e62818505057a21d41858d8f050a125402d81370b9a0434677812d04ae3bdc05a88090d520b2c6b38fe71af204e46804285821a049c0958cef16ee095c3548f131fce1a1483a8f8307c20e5c1428d9307ce3c8c6ca42859e6230aa0c6c10d031a0434179822f020a36140b1818314b6006401180fd197105ae08a82f305d60bbc32686430c9208bc22f8ae50a562604074816b1682049424b89e31f663bac0e88abc82d72604324852b15ca4394286816b0256351c4c0850d15ca1924295816b025637bc6228ae502560434286818d9a12095c34d86c31dce36120b5cdef0c9a190c0b5845f09260ce4086830b1f6607440c68c0518a20ac4618418d831a0a145a98cef003647aa142c2570d361b0c773873682d7439422f8493067203a432686431f663bac85441158a1a030c17982eb0c9208bc17d82851ec62b944c080f50176031c06485111496339429783f11daa070c6f784f11aa62d9c6088d2d022a028400d875902d60614354869b1fce1b0c44981bb07d223e43d54511850a0bcc17d80c3045e14420c6c18d0316343a288cae51ec603d406580c70176260422f864d0c861924295852f0a0a3b540e18def09263b7c4b2857f0a7237241f0838704be1b5c6778d9516ee30740c585111fe51b5e0b18183180a316c6338b2717ea105c0508f94850b2f7c24a82eb05de0c2c5ef85050a060bec324852f05d6030c179815901f217345ff8243049e092c058809504be1b5c14287bd19ae33342db8cae8f7b1ef40b08d951af216dc6d047bd9a5a33946a98d431ab6043c62c46d78dae1ef469b8d43040234f23dec16119de1cde6c782b11ae51b5e64e8cb3040232aa288c64d0c86105c6d0857f1dbd0bee17982eb05de1fbc3f882fb06160aec726443b816a10ea1f8c45f1dc21212137c7bd1006037c45f40c38c9236d417782eb05e6030c13784670a22188436b87371196233c30883f1095212141a588e305fe3f6a471c7ff0fe637048ce87fc919f232c17782eb05e609bc06186d70e6e184423387f110f613a47f783010cfa222c575848509e23b8a39bc8cf11d60c2c39b88031fb6226a39bc803113606b453046d781860bbc17582f304de232c89287370dae3f6c47588e307e11b5e40186d7093e1fda39bc89b0e6e0fc2465c2eb0186144431088cf11962d3c44045118a22030c46c4737893e2492288c5110d970bbc44c4511919a119c36584d709e20bac179826f0e6e419c17d87871fca39448ca84e90fee27743f984a90a211cde3f784e905fe3f92365c2ef05d60bcc13788f709e24394365861118761cf439b87871f2223e47e287ef2076127c575887e9f2309bc365861105de0bac17988f709e2439461d873d0f0e3f141f8849f15d6223a61dc2f3187613a42768aeb117130ee3fd84e515d61fda365c2eb05e623dc87284f101860bbc13786ca91f30bec33e46cb95d64494365873d0f0e2224833889a91ef0bcc1758a6511e7119c24d48938136018a36bc3f1100513de17c91e687e33d3c27487ef0a221fc2061c2f305d6030c30f84671c2e13f47df40c385d60bcc479826f05de221c32488f9232a0fc43fd87f70fe20bec30a8e51067e3b443ba877b0dae1e1c0d98ff10e320aa4888914b1d4e0ad427b851504da030c86043f187e222f440b86eb11ee23321f8c88d1126223c30a875b0e8a0fc44458ce70cf21d5c44a88970b0e30ea1f8c8170e6e18541a78431093a1204291816907e123e6233898115ca1d5c47c8fe89ca3185439e88171a9713943fd48f7835a38ea479c2ef05d60bcc30f84670c9240d447984f11f7e2ad2479c89910023584466481b91e6127c47b48199032206c24e8812922323243fe81ad112909be175888705de17146a5888d05de0bac179826f21d6352c180830b0c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c04780930916119c2468f2110f205740bb81eb057a18c443a86470fd223a420182310e721fac3d48c0d05fe24520f5c177160a07ac842845483d307a42cb859b129107a60f4894e8c87368c28d8e9c868f108c1a3456fa36e2642227c1f9001600341c6856f0c86472c22746438b06193c32486430c6248ac15790070579113e0fc800d1f02160c1c6844f0c8e18c47c589ee889f15bc0fc800d0252113c2118f2121fa1de4915850924061cda227d009119e15bc0fc800d1f02013400581290256160c0c0838d000a48ac7c5849b02fe13c40fb808f000a096c24482af05c6055c27e8409089e1e5c68888a90cf91e5e33e8797068a1ea43f988a31ac2222a3d4c3a5073e31545f28e3c8f2f20fc41d849d108519f66dd883f1076267441e456f83f200347c0804d0016402409588cf03020e34381864b0c9a17e40bf867d2396096c16f8f2102b645842b787e51eee2a145478a8b073e303a33ec5f90c9a192c8e582df217e45c47eb84fd1dea102a0fcc1f900220c7a0fcc1810256015424580b5071a02cc04b8089011640240948583119e1c0c00b81cf039a094c0fc849b09e21e5c31c84fd2456460c32586170c8a193420582bd02fe0cbc17b867c8f2f094c2c087031e4210143d4922b0c9a43343cb47a98fce00123cbc1770ade1f940148f77151515be4fe8a0700fe281447789f883f3073412981cf0916160c2c0870308b217dc233848d1e4214a40fc8eaf0ade4364799456f880a14a4129810d062607ac15c87390fd208c43d487eb190630343cb856f11ca151c61347e984a636ec2e688030fd11ea64068a89080a094c11887a90fd6303413987ed12d63e5c37d8689163920362098419082e3a523f6ca231e0a3e523f5c25310323ddc00f896b18411ce62948253177e0d14118c84b1b2232d20f5c2532306101429481eb04620d143f542318462173460683010ca623ec47891591d8e24120f5c52903d608c42e68c83181a1e5c180839f08f223b22b7c16902ce34c2118c83710521fb44068fa5106907ae54481eb19b22efc7498ea11b4a31a42b780bd07b907e60bb81b102b906061c688cf006a0ec419c818100aa015c046812b13620e520c0c3b11f1606040fc8339006a0e34467839312f226c402980891f0d07e61d8803506720e34467839501260234029812503f22b945f34181876200d419c838d119e3e2c4e289cf03fe39241ca8ed915fe2664049809103f200440e78be71dda117c7a0849b21b2187c39c8b1104620dd40c08e22846326a453a8f8d046221cc89d8c4884630cac73f8d7b10962fa461a8231183d273e4e283b11f1600d41c688cf241225e619c89790b06160460c845f136203a44e781d1002d273e3f38b44938b0ec47fe49b195ca25e24d1c00904b925e61c1837f0b9e2e92467c033038a233c18f4921830a06446c648e385d60b7a467d0c511c6233c862435b88f200ac1ad48f982be444a467c033119d23de27888f70a2a31aa47bc8f71a3111be31c846e91ef145c677446f8c1e11bc236801691c70ec40e2803303ce14e48ea41eb9a2a34746038ce918ea34840f58d16919f07147b848cb8066079a463ca290126144245fce5d1856159a44fc03903cd224e8b884d490f3273c17347eb8fd6217c8c48878884f109c1ec487b82a6217623780d8871b0edc90a8579002a0e3404581f890ab066416c8b8890130224048845490073ddc00f8a1c8f7b0ba416f47b59d563acc8a547ad9c923bf23d5c4a3093e215236ec6dd1b36144c45a43ed87da18840e8431f863e015239bc00b009a025414182e3055d1b7628a88b48daf142455a467da2ee456433e46d192f21eea365c413134515fe18591c5162d144605b84548993191c297447b81ae4394243428589920a1423d88b889931eb43da849d0f6112ce44887f1027621ea142c4ab0942227a061c6131a050026175888705de002414280c31132233409d8497835a0be436e84f68187030c46243e9a33a2452187cfa104a50bee24f8d26850b0bcc400424f9eae4742125c5c512ad09166e88e31040237e209cd0cf069624da08ac2bd025d002636581150c92002406182f30272231c401813b20521b943c7885d222104e636581150c920be4154852b09e2419c3c4878f0ece1b6437890388013192442e82eb0d96188c004850d01860bfc888882f20aa1e1c05386df110e0aa481486771e8e045c12b86af0d361c8c36184b3036e04e44624243822e2caa11dc5c51165089e2e18d3e83833e348ef418d87663cf209cc4ed0276116c09c416b87d21b0a09cc4c923cd0456175888680131924004852e804b0104113401f86022a32004c2eb01860bcc4f081590012351c17580c305e604544f081590012007c1258c11048a34dc01280b7021a14341778649045e0c2c6a4852b1a5a140c0c38a5b0b9a04ac8778920803f045417580c305e627840ac80091a861434177830b1a92351c08682ef0c9208bc5fc801f16ce04a44e2812b19ca34b400c802f032230442e68a5a803f08341038d371a7a15e486240098c9214ac09c8009188a04540b5800905e619241428133026a04146d340098272002400f8c1d049e092c6b3820d1afd007e28681150a0a04e4004818d021a0bac177822f0306028417d801f180a095c354869b1fbe1b0c0dd8243187e08ec1228c391846) (ReplayFast.packedGroup 6 0x204206ec7bb08fa03744ae8b1d1a7e287445e82ed09be22b446240dd9132037423e84cd0a1a2574312876f0de21d8c758876b0d921d943938713163622f429c82ff22221ed420c85df071e229c0248139052604fc46283c90f72069c8958886827f137c22d8629219e036c1a5834f02fa22ca09cc31d042a06bc0d381d902720f2206ec47d113225744c7815f0c4a1db439d876b0e961d9439388bd119a06cc6af912b1ee613c42088887085e2adc4628ac70c5213d41a580dd20d222cc56e84331d72229c09f838f0d72235c0fa8a1a88fb226431182c3099a257431287631d6211f43d88a1c88fb2c6c23e8b27914e012459347b1a33a0fb42d48e66899b234c266895d0c4a1d942e18b3716821e463c888170f612d0659b84cd0b8622f48cf8800899b234c4ae86250eca1d0483981db166e18943b28751108e133445e4b3792ba18943b287410e9f1d3c8004b2b84b6454c12e4b29a06640140bf44cd899a2a044594b2795ca40145d84acd81e603ac55d489783e6225a542d06918ae19a2503c1db1071263e0d8895d140e2a1450485c7131e2b344274b1d8b8e211a58dcb0b22952c462e2891e960b3da469f4ae98ffa449c4584a818b863afc29a8a810b7f07641a585be80cf019c04a4ad589ce34fa566c2f920251eae8be87aa8bb7171c66e41f58a6e176c0fa4811902206cc419497f813225fa3d6c5390f592a8e04c8eac8ff70e5c3fd4a8d939e2b320acc19902b1273e29d89ce8afb0b5c2be454d88c6153222bc2db08ad2a2631d91349413139456a46cb84ce1b2a4bfc0271411256e0c7918a82970ab40a5493b801a2f9a350c18917b9047e08f86a090a7029c909427d831209f23fdc3a912fd1b863708aa28b7f1fb42df882a8f57447c3fd46e190a61eac254886281ff24ec1ec809101fe256a19ec60f067a120c81f45ef92ba34fa2b7c6230add0b364ae86e1059911ce30885351eba11cc2f74a85924a21a410c88fe8d3318e434c4a61908623067a082c0915b053c82888ad0022032c4604a5b8c8e192412a42cd90d20b3447f4a4b89e24442152c14d1c2d091e12382a4944721a484688fe92bb288c8e6481d903a13bc4ae4a458cc23faa4abc82f12ad210642088cc94470e3c8e74465826a031c099436b86d6174c36d89391636118c232902122c1255e4ab84ef104d274e2438d5d1f650c9e19389d3231a34924bac45b1f6121ee156887a8fb725d43ed47bf8f3a0b343df495f807a005a432c5c30b8e219244ec5c511390cfe3ba8eb122220bfc28a833e8cdb174c336469792be1a5c40f495f89de138c4af4a1d908e226410c8886921721dc485821912610fb629c862108be3d8c4c0836907d9286642382cd110d20b67d98ae4903b20b4270881c92bb138c4ae4a07836224b44398219121127f61fe8ec1135120be27684eb103d1a6623387048a331a645a242198432252a287c50f0a3220ba4f7c5dd0791279629f858493c30da448b49cf86ce44ca4e2c039007a05fa42ec85d0fee13a445c483781ce20da4d4c6611d91263e2e387a6879722cc1e588c492fb3c8470c45918b22263c24f897c838317440e0456f895215ba4cec58706c62aec2b047ad8a761eb24bcc5c5079645ea3edc7db093e1f5a4b5c4e71e9d256e8738425127505262338148929304bc09980ed00a924ee2308b5e926b00ec0bf4905946a005a47dc031091123c6004825a86ef0ddc243848506ca3eca1bbc4631d523ecc1bb848a913f095444f825890bb13b46a54443888614ba41bc14d10b9205606480f6902720dc409881481c7043c07147798ef20e4457f48ef80e205ea46dc3011d623fc432c84f111b6479a476c4f320b9236e09b90e6911713cc417487989fa4212421c93b210920f617f830111b520ee12c8f07113d1cd63098c168b7b1cfc39a85bc906f138c277893490271384409483581162912414c9e307011fb617987ec8d9b1b3412a41778166014a06bcf35155e03bc245852f0a5600ec1fe80d702ed20662d581e9161d200e55981d48fe7174c8ae44cd95d244820bec2f300e220ac0be83c309991fb62e9807104b51fae7488e87098635421bdc37b20321222291cf4b0a451fa61b2848482b30b6c0ac47e796e22ecc28b8bae8fcb173c70947a999462cdc1018c968f2f2dec6b58b79040635d239ccd8102d206e239bc4bb028105de0bc8af902ed1c0e17980710ba6097233ec5c90a663c222cdc189036d160e1068b928b0300fc8f0457d84fe3ef22b2c5a306de18c43238c5c889f168c4ad85a30c6217f42b243ed8c3218ec8da9134868b186c4b284831dd50c7e29e81c50ac508c6018805483d707ac63c41678462059c0b18c8c846301fc0b08c1a83f3317c0b48d9683ef16dc71641eb982605a40b08c08839f07a456f404d809a3e2c118832b009a3e2c0f5858103f2233c80491cb04a615f41c6828303ee003400881cf00aa3e6c04480b5063e0fb46758491062614a409781b101f90c7e322864d066508c67c59009071a233c8e581810e06013447a81e9068a094c118831f006232ec72b848b1dfe399a118c38d119e0604381804d03d623d40f48b290b023e2c0fc91cb0b0607442338f211c4507e63f38ea283d7024c046903c809b160c2c088cf03020e34381812b025240240fc800d001601347c0844f08b218347c591cb03ee)) (q (ReplayFast.packedGroup 6 0x22f20d2c95d0c4e1d9436f8a2314122424846887282fb069c44c816512ba04fc0d280dd1e8205f431387631d62292c2948445114e1654251890a834f05948c1895d027e34fc0d284df01ba0fa40ea8982834b03740b2813f1e8225ec0ea82cc82fb460c4ae8d3f0c4e1d9436f81b10366257431387650dbe45540be4165834e04fc0b285891132257445e81a50c4e1d8c75887650dbe200415a8886834b18ec4ae889902ca04fc2c481a7035e189c3b18eb1117a143430c876f0de21d9431188011636205c17f84f91562452c88885df0c4245142d785ad014e06942ee84f1114e0af429483c90946393422084bb1c42396c2be913c835f16240d788cd108220048ab8886835f186431186631565069e44c813f00e205942c486190ba600240d3863902920f4c2338d35035e0a9427e8edb063a14a431084491dd643e20d7c0090c723f743118662834f257431387650e263b6c18e80db228a22f446282c3114d05960d382f91132257426381af02ca43ac69f41658c4e1dbc37887650dbe085447f882709ee05947fb421593020d2c67b8f5d1186138c3fe41a7834e06be17c895d21d6189c2198764834f0be409f889912ba03740d388bd08be121c4c0836519ee06ba0d3c2151302069c1a58f5d1191085688d885d1a7d069e00486270eda1cec3b286bd08be27742438981114e036c1a5837709523d740d382150ff90be609f895d07f2234a15ac47d102d031636f82f909ee44ac0c186df055213dc1f682b5018a116c4cd41f5a0122e2a0d9ca090366241c8468870836725740fa81b2899b2574266885d230634fa266c6270eca18444c0834b1eba211446485db0ff911f623e8ea6898f131c42e8d3f0b86220c17c89111561131e313876f0de226041a58f5d1106244471d44ad831227ba23ec5af22950fe62e186270eca1d443a083f888e733dc4c04433902e20021fcc5351eba16fc83943e988ce25cc7348f4c849714dc2ec8ae6827f2574125813f07d2255c23943e992ba260467b823b03531a5c69f413f8352092c06e810d02be2574313876f0de21d8c758850d05fe452c88884f91562177c2ee813e8587128c693413f814e04fa0d4c2c3049625740d486d322e2293a161c24b130203747a0895d19ee06a444684ef09c2203a125c24b0586092c27a80dd12ba06c47a084330c4e1d9436f83f902fa0fa423e885a82fb218c846817c87f3189c3b286df093e0fe442c847da11a206a125c95d04964654239c23b1a7d092e06e8f4109ea257423e824b08e60fa4457447392ba189c3b386230c22254c2e2907108e625ba125c95d01ba13d47a0847d0c4e1d943118611093e11cc263824b0e7911f623e8963095911f624f84cc886713d406e8f4112ba189c2198765093e2a9c23e42c3a32a0b0a27ac56d12ba465427a456d81ba3d044ae895909eb08ec55644cd904a12b64ac8d3e894f006c4ea447d8c221cf450484eb123911ce2e880090c3218e42dc4433924624641fcc5c515a907d62e181f51eb90fb6308894b0b621d721f4c5c506d713ac69f431d92ba189c3b18eb116350bae5d68bb70b6e2e6a161c95d22590a4e8048a5904b908662d48f8c842b40ec571816c83eb11dc69f41b392ba189c3b287510ec6256454081d503660aa410c8473107d06ce43f84e5110106be07782eb034e3eca0d4cb111a7d069e15582211e3a2c8457a413f8312269206ec95d035e04fc0d380dd0c4e1d943cd85c70f2103760d3813f035e03744ae81a90c4e1d8c3b78eb10de206cc3ec81f50b8e34fc26f82150ada446210ac7b90f6507d63cf914b0bb20e3c3d241b392ba189c3b286df0c461e840d8908d0f8106a60d3813f01ba06cc0d7879d0b8e1f1c4ae86270eca1b7c3df87b90f92137c69f41a792ba037409f81f50352069a0fac0dd094e12bc09f894112ba069c06e81af027e129c31387631d6212b40fa817d05860c742e38d3f12ba03740fa84a705261ee44be8214863b1e7c8a585d9071e219a161c0dd035e04fc25384ad034e25740fa886502fa34fc10a80dd094e25740fa829303aa22ea149c4a710fd0856455887f09c21ee445b417d836223f209fc7bb01ba2574257813f02fa07d431387631d624674149887c827f257409f86270ec63ac43b2874101ba12bc4c0834b200222941c7914b0bb223420d9c7c7093e1f2a0d7c7bb035e03744ae81b3042a06a625386270ede1bc43fb81a91fed0856253888e836706cc06e84af035e257410a8981233a162467b8813113a34fa10ac95d0c4e1d943a0861113020d2c80088a506d62ba20d9c0dd095a129c45c80dd12ba08540d941af8f7603740d784a7117907d631387630daa0aa417c82b5022e2ac20d7c0dd095e25740d786270ec61b5475881f50526467441e8ab1022e0ad4154887c85270fb458d4215895a12bc8ce88a283eb0374257895d0c4e1d943a081f5114e26041c7834b20022c2c7ec888283eb257406e81b3095e189c3b18eb10eca1d443a082f3114e1d1c7b489811ec60e3c1a583612002471477288d0836712b431387650e82117c242834b200223220d7c7cd034f0374253892502fb037425783e9027f25741fc88948247173c1b38e3481bb1eec06e895d0c4a1db435886230586226409f8b270da2229c40080490352048a09fc4cd01ba188c161919d01f21b4465c41398352) (ReplayFast.packedGroup 6 0x35c313876520d220ac20d83c300e23f043a883bf028e41e48c38ffa877f41a4415841b13ba144422a8ffb0e06022c7d742c987f627f20eac9a9077e133206bc6230592198403282230c361d3c40180d70582075224fc19b1e56126a1dfc5fb00a50d7e3a090008593088c0d8849e80db03cc03641a5819225c2032c74f0d2e174c11180711f82019430185f5034a2a7c1908ffa834b01942fe85f50c061824111874f0d2e3b6c0388fc10192174c27482f10c4615143dc832b052e0b243f681650442051c0a783bf094e06942ca843f15090b261778eea80cb088c3a7869700e23f0476d85d30c4615140328199153e40447fd87ed0646441c19082ef029e2b7c2e2916080cb088c3a786971db601c47e080c90ba613a417886230a8a01940a3814f077e129c2ca82c906560a5c0d2846f087e0d7c8298a84877f01c42e98edb1f8203241df84a7a2a225c48b0406584461d3c34b80710ba63b6c7e080c9045e0f84178831502be188c2a286f3021a0b2419582970a82129c5ca85a51b0e311c7278187013613d403244a7a18e034c3358668859301c47e08edb0ba60bc4528873905320a5c1948ecb0b2e126c0cd82c8877f043476d8071045e0c540af84a70b560efc1cb88050daa1b7c3dcc5d3142a1ce67fd8703038e2a42379cf2701f6003459546df9762420462246d5938242044f544a79cce04340958d9f1d0231945eb8187094d1a5e274854523061b522fdc0b51e85165e2fd912e8b2b03b403644e98e9e165445e42ef802a44c2111c0c512ba088a113c5cb108d088e111854f0ba6200417785970c362f8411384e91199165e31387650b86184c2cb885d0e79165e45e854f0b2b16542cb42ef90023d741a582230c4e153c2e187650ec634fc40b84e9117a0bbc39c87f885df0bbc3308ebd0909147e37989328447088c423449f8c4e1d9436f8a1885f7208c40088c5117a233424f82fb09e63cbc0b0851e8b2f2914453454f9166165c3c981d90b92189c3b287410a9e0d2c86e86970f711f0600482f48d7b1af459547bf86aa11fa3dcc5c912ae34fa34bcb0d0d2d118e23187e88f6b244c2b244578c723c8400281a122110b5616a84568f6702a485146dd89e21b723d8c183146d1e7e2e488b28f2706a43118ed70f261d3e31387650e8222cc3a786270eca1d043cf47a59d6a1e8618088868f3f297445e47938352234a3c8ca8f1552080c4e3417d85e605f23b7c0ed12691af601b86bc8ed744e4251894c8ebb159c1de85628e9703f409a40ffa03e2bac586833b01fd1b4e021801683ab198417881d48d631d94389837a879b400c4f043c7a2f2231483888b286d724dc566909c83530dac0d483c7233a1b4a1e3c8b306d606a411d896b119906a60d480c50c4629821bdd03711790dae4ae823b052722cc1b588bc835308ec0d489570bdd06a60d4919504ff08ec2f741a992ba06a41b78485161a1a5c3048937225906a606286610c3206a417785d11fba1ac430286031d9e0dec49b8563000a152c1498f6704fe1b3c1e683c6835325748bc898119ee06a239cc8db12111b5645e8a0911991b4e46684a9114d1b266e68df1040238aa35ec54b0a5a022c11646b18cc22d1a33ecca71672080c64c462983263ca22efc20b1bd9171e51484d30cd111be21f840a878b2aec237405180a2401212cc901078a096203cc0790a5d16f67579143093513be2de9072848f00e412342b384020aca271c4e31062138441044e389de138c4b045c5875e16aa221c2970885112e1aa867c80a3112c02845bf8c2624aa2dcd04720ad0d961b287d28b63172431e45af8c2636ba2c1c2df062215f616f81991e390ee61dc852e895b12b4295456f86020bfc46e44098c9e102c2048809016a2b82240c09322bd11d63ad84811f6a1d1423a456d8cae36f43c4454b9dde095229bc2ff11bd14d632e863289f3184c2a544f7a45a094a161c6390c8200145a282c2899b16ac26641f783ee3fd227ac9f10d1d13b6724839507d30fa424d44cd83d21a52263c3fd10123dfa256c41f08a109de13b902488fb0c043c943ed89862f3a196c3ed065a0eac1cf83a51785110639c8b3e886747bc8f88cc488633f4453c43f99662080459943ed865a0fb41d0839917a90fb65e483a71d190fa60488f8687b7004c1c1432d865a0f6c1cd839d17ad0f6e5e883a31d310d963ee84310fa904666fc811919f90c9e0f98326865b3a3c74483a917890c7618e90591706081c6e3431d9bda160c6d642f9807e0e0a175c09b1f390b366d48c2d046a379a0fbc1f7040e0baa0fbce1503ee38da161c40b07b508e611c8950856b107428842a5803a006c03f4291814206ea10ac43112d90756199832d220e09e452141b390ea06be1d78980834b25142b7894082fb18e47ee41658e061fb413a922c827f01cc224852e81bb402412e40c582ca05f409f8589018a257445e86270eca200458e8816818b031409f80dd02fa16240b2889912ba189c3b286df034a0fa470b813709ee221a0d2c50d117a25740d284df163a34fa0d2c6270ede1bc43b18eb110da0bfc27c8ab1229644442ef82910959031609f80dd02fa16240b28899021a06bc0d8815f12ba189c3b186d50eca06942e391af109e127c06241af8362257431387650dbe288a0bec16502fa460c4ae84cd1a7e08540d3c80109da))) (q (q (ReplayFast.packedGroup 6 0x9a46fc415980be37dc54c8a9b04ca099c1308df11bfe379c1458c2d07ca42646d481c702b237cc20680411f122e2c1ac836d1add056686d89c90976130c0af81591a710d6604683390762005c1ca8f150af62592145c28b015a2e2c4938dff0b52017c6fb8587081a37cc01083e3066e0d6410684ee815716a402f8df7012e10d41f28c2d015e02ac6f443c980be37dc6fd8411079230b40578de90b7a35bc02f8df704fb09f438345bd8b52017c0558df687930f246b745a980be37dc6fc83a707320e945c58df31bfa02cc056840d1bd230b46b78dff0a36099c2d483c99bf606241e445a980be37dc6fc83a7171602cc6f483a51bfa0e646f9840d1bfe099c2098d6f0a3602b461680970112125467e8117030a423c1c389a507ca144665284c7883237d21e4c05f1bee104404b908f07920f841f284bb1e4637d21c3c16913e6298a189c08901164714189405f80be37fc05a8b8b070e37e4253c3a1075637cc2068dfc8833057c0b18d390192432a1c3c0b5016e229c1d9892686d7125428a8dfa80c704846fc405f9bf20dac6f980b71bd2099c05a8b8b016230b400d8d6f012e0e84134867f00be37ec20c81890df5017e04b80b7016a02c46168d6f06d637cc5c5801b074209a449786811fce37a404580631a72058c551805f1bce08bc55540638d023f9c33f836b1be602dc6f48267016a2e2c0588c2d003635bc04b838710a61bec6f8818519fa033c03183e71bea13448a3870102be2a8c234c2db1bcd018e03180610466057c7bc8de6870f022404584171bea406c26883871e350db68538ca486d70eb404683391e2a02dc6f48267016a2e2c6b78a99153637e4090836b092a33f41b684171bea0fcc76a84fd08990db619c90c1125e02ec3ee8ef086d702d45c58d6f1bf2048405b8de904ce02c46168097011237ec28a8419031226941e4815f02c612ec2de8d38823735bc5c58cad02363e1c65243678e0e410a179ca11141e194216ec6df1f1a168c7e4417d8b0a10ac042413982721e620a3c10719c1035e30c82f300e2035c76d88ef0192051c6dc8ecd02fa19ac7818ea5011e0244161822d0e8d051e76d82f311de032403881470fda20f41b38d351e4220aa0a3c1470c7e3b6c17988ef019201c430c836b107a0d9c69a882b08d20b7489b8f0086d73b6c17988ef0192035c381836d23ba2aec49b8367002e08841b5436d8e0609d417988ef028e18fc06b8619029e171c91641478c7e3b6c17988ef019218642ff86010bfa44140a38a8d126e18ac1b687050b510dae825815c828f0dac76d82f311de0324038883d06ce34d44158147226e05720a3cedb05e623bc064883d139e18ac0388d3506d6035c0a3885b0cc50dae2fe91050c023b6c17988ef0192035c03887ed1ff6077441e904b150a34d451487c702b9035e06b8edb05e623bc064883d10da15741a0882a81af21b430c807105e617443f6836b1db623bc06480d70a222aec2b3836d06ce3b0400b89a90fe608840e985a90d3205742639137080d035e76d82f311de032403885d101ae129c36f814f0e7121b64e782f30de63b6c06488ee89bb13746d8486b860223b2433c0a1134921967058e43040e2f42431c02f049a149457c844520111826268886a81b3182430580d88bf7184c2fd41bd801a06f215fc62300ca0afa403c4c312b51bfe23c86fe8abf157c42446fda1920cba35acf61001e218c403863b002a219400286fd1fa216dc35a486587862382431c63b2012015404680b51eca0b0a42ec1a11e3d216e10f822123ba0e1c54244ed8b3a23d2243c45f0c3e2604243836909d921162ce88748e9f1d3c498483f83be407241ec1df03ba005a3dcc1c917d518de3dc883088fb007c31b80f9022611f2418cb151062084c1058dea90632e841048b8c886f0f8c21b8337157d2096323840a9047161c3b4479b8f3605fa410ca071129133e32f84ce9037096c12e8275128d20461de8ffc827320440d581391259205e3248647053a412c333825a902716745aa480f836208a23fecbe31efa313a3fcc48d1e1d1fde27089788fd30c2c00247dd8926123478347cd81f232223d3c40f07c61dca3cec021009634bc0508d7084871f343d3879c822736745fe8243022604745a1424397fa090c59747a7851e1e9a3eac869051e24923e6c28f0f991f4e049902c8f9710ec86147c984122e8a1edc00b07b51f1e13c88e28f73110400f47af8c8e18bc2b44111991a2dd40888cec8f371ebc8dd475180a6434447d46958b4a090434a474f851e21da3a3ca291ff51a7634e844c8e8308848e147398ba22caa379cf8d002e077c54646df8ba214f40ee85668dab13cc7a28d2686eb3c1c27a436b86ea0daa34bc0d720d119ae2e78f3a8c07185445e45fb8c2a22ea2e2c06b017116fe79f88cc88eb184c23a4597851e211a0edc1db108d16060ed879a8a9b27342a643338c8e193c199448981e61604244444b8c2613ac22545958a6616fa288c2f10b2908564c88215129d13d67d0854a89d333c46ef44cda012015401a840a877f08845a443839d52274a0eac0350705069603280c481af01c41798edb034a05ea032c95d00c901b6073817880cb088c17886230a8a1d3c032861b01ae416c03885d3077e3c5c03687471d8207521dfc6270eca1d041df834b20010efe11180650e9e) (ReplayFast.packedGroup 6 0x1b9c38686c7086a0ea45f9416b9ade0d646fb8df90a3602a40a2839702d60e942138d390192066c88983c902ad109e6fb8145084e2e2c6fc851b072e046c03182570d5e1c8c1db838f096e16446fe416b830a37dc6fc806302be26e43608fe7139230b40b8816b1a71109e6fb8df90a3602a40a2839700c634bc34286870d8a1c3c5f9815f074a10f21d4c15f074b017c1f083eb0a5a30b21c3cb8b00c61a6c7898fd50d0a097c7c18c2d124e0c4e8328b2285fb16ac0f48dfc828b051416ac2fd053f37cc6fc8b8b04630e84453422d84622e2a112d11d1a71051601f811b15322a6c48182251a720a7c61580110176032c0638cfd028a14e46d9414583160ce40318aff072a39244cc8df5012637ec12b84c30d523edc0a282c5045a3fd214fc11b007e240c19c837f01ae0a7c54b805f01ce41ac08d803f12060b542a88b2285ab00fc481833906fe173c54c8a9b12ca158c2bb840d1bfe187c6fc876b1a810a7e08d803f12060ce41bf805f002e2aec02a80d705aa24bc49d8df900be0a7c0498a2709da22a216ac33900be00948f18927053e024c13d8e74844b37e408d803f12060ce41bf85cf01922aec45f805f023600fc481833906fe173c06480f7002e2a6454d817101ae05cc5198651092212642768fa31dd60b3437040f7807e032407b894901f503de01f80f723c604ca08dc063023637dc6fc822505aa0bac189838702661f421c3c11b1bee0a246fc4313844a0bf602f823085d7017c1cc83a71be62e2c01f805485ab08946fc811b1bee017c16a8399074a0e9c6f98dfd1716120c092875085ab37e408d8df708e2018c24a8dfb0a2612c438f92011add08960d782248513146c6b7426184ae33f2112c98106de0e3c3b482411bf9046e08d898083a70ed45c5419180be106c229411b8236017c4d6411b80be10748d94119824a070a087c2571a71018e0318d6e81070ea44534063821a017c0318b8b010633f40878f85194902ae1f58c028107018c5c5805f1bf204741638ca481030f9421a405f811202ac61680ad023202ac61680ad015e37a40418dfb1ade017c6fb85a90236379c040823f125d046e13087b2810302ac61680af1bd2020c6fd8d6f0312017c6fb85170822020404b808b03a6089416b8df1062e0a2208cc10d0235028e1f58f9f1391020e040805f1bee020c6f980a302322e2c697867f0d0a1a1c7d586c50e1e12546fc8cfd05fa095c6f88d39032203546b7851b0d161e9c0af91131be9046605180831be616a402f8df7012e02cc0568de9185a35bc1f584951bf233f428d8185070e1b2c6528dff00620464346868f0d361c7c362825709622fcc69c847102be447208cc0810c02017c6fb8a991392291c0af8163045e08cc69c8de705aa4392051cd6f092a37e408b8cfc8107017c6fb82eb0106104c2078dff1bea103424a8df919fa028c2138b8b02320c4a213cdf10b5202cc1d88de9065635bc18b8914862735bc5c5805f1bee146c189867f0d0a3eac362875904ae1a2c05d88f91a710c4e5c585a91f0630b405789268147017c6fb82eb092a33f46fc84131bfe025c1898b8b02320bf46b7869b0a361b0c051907e85d737e417583131716109c0908d6e8627020401a83390625109e1758b8b06b2017c6fb8d6f05fa1abc387904285fb35bc0c280810b52017c6fb80970eb2095c0008d391e220c5414042eb9ade37c46fc82fd171602cc6f4831704ca061c2138c2d00be37dc044851b05d6043408e8117194a3e1c67e42fd830e109c61685a900be37dc04b801b1bf20a04134867f05fa1bea213c05f1bee02b40578b8b1bd235bc1b38df88503146c09090e304d1020602f8df7010202ac61684271be60a0454c8a9b0826103c6ff8df5091a124c1fb900e850337e41408b8b1ade048402f8df70a362ed42638dff084e37cc0558c2d015e0a042068926898f00046fc8281171602ac6168d6f024202bc6f4808104ce43041ac436790a60d9a213cdf905022e2c0558c2d1ade048402f8df70a3602bc6f485a90f3a1a1434386c50e1e16f40418291062a0c5c2c58df086db103c6fa40ab9ade0a045c5801b1bf202042d4805f1bee146c13481210d021a143438fe70d8a1c3c7738d3906da37cc21383e107ca02aa213c5a900be37dc04b8089214e018421a8ca5081e131a1b6c281171637e400d85a904d21a1c38786811fce017c6fb851b010202241f589c90f4e429c28842819bf202042d4805f1bee025c04480ad185a35bc28d82811be60fac1b6815f02d2058c6528d3908322bd41e4cdf50976103c28f90da86db02b4616805f1bee0a046f983eb1bf235bc28d80810b52025c4e4868f0d221b143878435010626e408b8359892a33f2140c5a90762229a0accd39015715d46fa408180be37dc6fd80810a2637e2040cdfb079202ac6fa8341010230b405680af1bd2099c1308dff1bce109c0358281125d02066fd805f1bee1044040868d0d221a0c38785bd1bd202cc0ac8b8a810337ec1e480ab1bea0d040408b8b016637a46b7826704c237fc6f3842707c23c8484c90a71b5232944eb81c712bd02060558df50102017c6fb84110b52025c0ac867f0d0e1cbc38791f28517058c69c41599ade006c2d4828a8157017c6fb84110b5202ac38587090d061bdc19a8fe702b237a405780b3185a35bc5c5801b0517)) (q (ReplayFast.packedGroup 6 0x3dc6fc80010a1a018c05183e107ca37d47918bb5082213f46fd40a380c637e41d38f830d0e1c3c34286c501320184000850d086a10442078dfb1bea444c0c88d3880bb37e4030806300be3db42968def07ee37dc0818b8b014a0e9c051870b0d0601746d48fe1047e249c20681f6820700fc02f83b100a903de03080010a1a018c02f80bb018e032467e8d39031603dc616852d1bde37dc0a181030d5e1c3c05191e31715028e0308def1bee017c2968df90002143405283a70145050e1fb8df5081e0e5c1d883af171637f405280a30e0e1bec12f83130e5103de0638cfd019234e40c580bb0002143403181030d361b0c0c840819bee37f420e8f0e80c337e40008061185a050c03180811be605646fb8d6f02e234e40c1850d02be02a40db86c70e1e0e6407b81731e4610d41f18df481ef018c0408df302b237dc0308c2d1ade05c469c8183000214340af80a9036e1b0c3418d2f17161b047db805f0976338c07b4173881e45c46fa414380c602046f981591bee01846168d6f02e234e40c180010a1a057c05481b70d861a0c6978b8b0d8e1c3c3608fb707c237e42948ebb073210d42098dff13a23dd46f88de70596050c25d8f2082b302046f98061185a35bc0b88d39030600040af850d00c605645c58021014206dc361868300960e846fc415980c230b40b88d3902ea00dc0af800100be10741da8053024a33f422880c10a1a2a6454d83f507fe37d42928dfb098610544ad408180c230b402f8081028b0ff411240ef9eae2e2a040c05f0102481c5c5408180c230b46b781711a72060c000850d00c6057c6fb80a9036e1b1c38786c30d0605d402f8a9b008a020402e8da90f0a45340518247124e0ebc50b40a387c20fdc1b68434810303bc6fb40618002057c28680811be6028c5c58d6f00c237dc077809900c63e0c0ac86851bf61b142cd4061828a34e40b98d6f01462e2c0408df3000237e40af805f00c208961d68f6e80c3006c04c8a9915360f841fd80610a4a1a3c6fd86c5229d05166b780a31716006c04c805b0002057c286806300be04dc773817b0d861b0432486831fce3e0c030839707c212b429741199bee2e2c077c3a71bf1028e0518001010237cc02f805b0a5214bc32480ef02f503de1638cfc81df00fc1d8849501ee03bc02940a3800202046f9822500be057c2868063077604640e18cfd01de35bc5f986c30d3603dc0874081844a37e402f808119fa028c0a28d390002143403183a11f061a1436281919dce35ba0a2c2c71715028e6b7808119fa009c0af80010a1a018c05183e100c21a3c36281b70312055a051cd6f004e057c000850d00c6017c05180610d1e1b140db8189030e37ec6f8842920360c9408dc9df1fe9028e1f583e71bee028c6fa4081804e057c03180810d1e27240308df707c20f9c6fa8f230976028c69c818b11a9028e20e815f00be406c6fd8d6f16de074c228408182be000428680630d8a2fcc6b7400180c605141cb8001010237cc051811b02be06441f083f5185a009c0f281d2844b026c6b741e59f060264501419180020644051411b8146000402f811b07ea14b208dc001028a074c616811b019234e40a2839700c63e0c33f8fab018e098208dc0010146106c0a2811b1cba0e5c61680631f061a047f3805f1b52114c1f08dd5213208bc1668de92192199a051cdf903ca30b408d80a3044a017c05182c701022e2c6f9815f1ade2dbc0ab4225818e369a0f2c2251bfa017c05182c7010205145c58df31bea0cdc000839700c625fc04c83e71baa1bd411785450a8e36a401e81e51ade379c0b182330b6e34e46f48dff032e034a112c001076605120c9c25f0129028e0008145076637e40518031007a2c8a051c001028a0ed467e8df5028a0e5c08d80631716028c0b5867f1f56095c112416b9716018c7c1892716463f8461640a3810237cc0108145072e018c0af897f185a05c46b78d39138609a2040c001075a0512000cdf71bf20a240518df3028a0ec46fb8d6f015200046fd80a31be600fc6fc8145072e018c5c5819304fa30b40b58f8302b204cc343819f0e1e10646fa840f010109f6054806300be3db429683e107ee37d420784350e161a0c02e8da91fc208fc7fa8de913be0d9c6f84193971637dc6b780011bf6028c6f98df9028a0e5c031815f02b230b40b88d39030626e4361869b032609820acc0a900c6006c7c186810d0a3f9c36280611e5a3b9c1f08158832700040abc4951bf500066fc8df7028a017c0ab815f000233f41638b8b1ade0e5c8a78fad0d8d00060ab815f1bee37e40a2839700c6064c1458b8b04fa3eac0818d6f00022daa145c0a31be60ec40a2415782ae35ba13ec397014a104428990fa82af37dc20880a31be600fc0a283970236018c054818902ae33f413e88151a720ebc1d8838704ad09f61d8813282d7046c031881505161e520abcdf71bf2144c0a2839700be0b1c5c58771031202a4031870b0e1a09f434186c51f0601741488c2d051a36a47f08de8814737e46fb8145072e018c02f816b1bf6144c2088d6f014633f41638b8b1a5e2dbc343815f0e1e0e943b940a3831202a4208851300c60ea427d84bb014634e40608257134e1abc0af870f074a10d2051c0c901460e940ab8435033219d41818df08147057c0b880a318590ea605480630e66) (q (ReplayFast.packedGroup 6 0xf841238da8818f008c6fa818704e603dc5c583370002329423c802b00c63f5454e86f70d7e0d5c1f083e7185a00bc53a815f00c237a47bd80c681ef0e8405086710035031e2db8de6810337ec04081a100be107c78f8023023502066fc8001194a018c6fb851b01022e2c00e8bb48103001c6168dfb08520202055c001072e029608c90328103008c02f89d103423c7c7fa4007800232940b48006804700040118c2d014a00bc0408df307ee0ec40ab40818156057c1a08423006a34e40408dfb031e000465280bf004630b46fc8063133e1a7c043814109760f5c1fa8df707ba35ba055c023185a029401780811bf600d469c8df900023294031805f00ea0fd41fb8df71be60e6428984790962000465280bf00c61c7410d80ab133d02960408dfb004630b41e180a516fe37da040c001194a00d469c8081015705846b74081804630b4055808100e2000465280f71bf102060008023185a02ac1fb8df300be329401a8d39017e0fd46fb80c7010201ca063c001194a37e4031802f171634bc340821b01c902ae0008ca5015637cc21280351a72008c6168df9018e003c01783d7171612ec1d08bed1add031e0558df3004630b402f80750103057c6b78001194a37e401a8d39017e018c4cf86a303060f746fb80c7033e0202055c023021e30b201ac035240637ea01ac0351bee37e40318513015635bc0c480a9036e1b1c38781491be6040c3b841498152144c0318189036e1b1c38783990ee103de1fb8df3091611e441340ab804630b41e180351bee02946fc851308220004652806302be29d41f083f71be600ac23c8399015610d438586f70e3e0d7411184b8815700d46fb80a91add02965c580a5015500d60118b7f1859008e6fc8001194a016c0118d6f013605a40a480071bf600d469c84d11daa37cc23c80f719fa038c28690d481ef134407b9146806b35bc0a48dfb000232940b480071bf202fc0c18081033e031c3518bef006a37cc3608ed51f6e1cda063c6c3018d05261e18149000232940118df900c6017c04d818902d214544ec800707c20ed479b414997160264055cdf91bea00046528b8b003a018c05592251bed02ae6fc8b8b00be106c05584530002329400e806307c20fd41f98c2d1be60e840f281691add02ae5c5805f01560eb470f40ab8a1a37e40008ca5003a018c6f983a108f226f2003c001194a008c03180070156040c0a48b8b216a07920a4c149000d055e19d90af1e4502ae0038063000232940118df71bf237d41f280ab1716052602f920681570e9c0f240079bee37cc00383991bf1001e6fb8df300c600046528df913921a34351809f08f2267c00380aa82331254097410f80022b9402f8001021e00ec1fb833b070a215c6fb8df90d9e3e9c08c8dfb0a2610442f38dfb0ba200046528063097605243aa8629107a2aec67e875d1491046602f83f71f4e0cec36780010c1227b2087cae515dd040e1cb833b00be040c0878e1f1bed043e2178397000242b408c4103872e017c1f991e3023103de8ff870081c333f4066c001194a02f40b4802300c6298c354821b01c1028e5318cfc806b00046528161017e018c6fc80a3133e2e2c01a8df2818f017c570841b0002329435b8665018e37a433382791881031e0c18063014e06dc6fc836b010100d619d8035077642ca051c001194a060c5f88df70102453c0ab40818306000465280bf19fa02045c580a11ea2047c35b8df3028212ec76a4081800204bc67e8ca5017e018c0e18df3133e26fc34f4061814e293202ec3e107ca0dfc01d8c2c808b00046528063033e066c67e8d6f1a7205845f940039a5e425c3d3400180c2000c6f9804519fa031c0008df7074a26048748b8b014603da000c003000226040228cfd018e000c6f98df900c243a45c583a102050006000800305a900061da8b8b00be018400084450a5a30b404c86850d8a19fc0228cfd0a1a018c6b78ee71a72450c70d825f092a37ec02e820509a637d202ec04519fa00040309143088a224a022c06100c62a6454d80450026032c06680c91a720174040810f1bee05644e1816a82b310741d98f0e821f02045c58045019234e40018df300c6270c6974081808a0204000800300c235bc6fb80a91be60e9402e80c91a72143403182570d5e1c3c21e4081808a01741da88a680bb03340658013000637cc6fc8a9915360e5c1cc839f010101160018df31bf2017c0228397074208b2022c1010006018402e8d39008a2e2c0189082808b35bc0018df31bf20184000850d00c6011400d81330d0a1b1477383311859040e03080631f0603de6d38c2c80bb01746fc8101000637cc03080010a1a018c02f8d6f0a5203dc5c5813300361a1439084b108e203e207bc0311481017608080031be6018402f84290336444c52f8af5012a37d424284bb04be03e46b78133030a00c402a83b51bee103c0548ec4803700841344003807e37e403080010a1a018c02f80f700362e2c1d88053185604942388cfd000637dc29482eb09621c6c22e84fd1f562bd4087400380362e2c1d8803f00be014c0928cfd01ee0184615800100ba30b46b7800300c62a6454d810307e20fec23985250a0a1f0457a82c51a72058c77b401b81ee0184000801b1bee0eb48858c2b0906040c8d382fc82070eb420e805f08a1006e02e8c2d0036) (ReplayFast.packedGroup 6 0x17c6058c15185206b4262405f9baa2db45ac87b1171d01765c68dd5185d014e105805317722c945b987b116c1014e0f988e6808b06e44188d811baa007c0b18b5d16b208245b4403b807a04b2017cf1b22c2114a011c19b01b2005a00ec48d092a0e3c1c587690eae192431f86470c3e159432f88750ad2000c4f383b106e6007415d88750c3e18648b58023234a447409640238a16412c5a5401d87120e2c70280070a16066c0368016800f0ebc8c940038a7a36da000cd6f005e01146fb85170152001c61680031be6017c03083e10d9e057c01d807700a613c40118df50002329419c805d070211c455c89ed00c633f4071801d03e9018e38080cf238a245c41e874080c300bc0228df70a2e02a40118df5082a06240008ca500c601847d489a51fbe057c0b08d39008a000c6f98df70152008c6fa802f082a06240008ca500c60ce403e904f19f901f602f8045000e30b40018df3007601cc11780cf2286299400b901d058a0b6c0df821d1bcd01860228007185a000c6f9803b00a6000402f8a991536097c0308cfd010e37fc133807d1bd1021e19c8999081a10ac310857b012a1244307810913624714040c1c9055d01f612f8045000e30b40018df30076017c54c8a9b04e609b46f88de71ef608f42008321054101860008ca5005e01146fb85170152008c6fa841508724114385400380a601140038c2d005e37dc28b80231bea018c00181f480a700bc0228df70a2e02a40118df5082a0004652839700a637cc015833707c610d438586f7227e37e2029c397008a001c616802f1bee145c0c48001194a017c1d88df91716014c0a18a54808b37e40228df3004637d40008ca508f200bc0408d39013610540c4807d01ee2e2c03080870976450c380848b01460e7c6fe82ed10de05fa051c02f1bf2145449e910b108603144a1409b804637d40228df3005e10540c4807d01ee074a043c0451be600bc6fc8001194a11e428a8063010e1c6c04d83970961026e6fc80231bea00bc0228df3082a0cdc02f86a10e620cd41e8841d130d021e0118df5005e1cbc3504081817e05842618bef214a3daa03ec07d008a02045c5829f000232940228df3005600bc031839700961a143908df90a2a3c62040c3b5010233f401784f1004600046528087017e34e40cb80ab14d21c02043c08119fa021c6f4825f013637fc1398df1033a2bda04dc0231bea00bc20a8001194a034c7c781970a1a34e40b08806810f017c13282671be20f3c6ff4081800232945318081171603348058c2c81033c4c342869b0d8601f412f8001194a01146f9802b005e0624031805f00960e5c20e84550a1a026c0dd4045805e06240008ca500c601140438cfd14c61a6c361808104be01f40514081805e021c67e8001194a02f40408397004637d420a818900c63e5486080a11bd247945c54087808a3d5c5c580871a72065c0528df88157017c12f8095084237fc139826d08d237c2052c0231bea00bc20a818900c6017c28a841d0326219a043cb8b014200046528045004637d401784150312018c2618f6b0d72021c50d86bf04be028e0da809b862a0a345148de8810337e4022802f03120004652851501de014e00e82691ff21a2a022c001194a057c0b48def185900be0118df5000232946fd8df9005e103c20b8df71bfe014c0228b8b003a09a433f8fab092a028a022cdfb004637d4017840f1bee00041da80451be61254030c001194a37e423c80231bea018c67e812f017a40cc08d8c2c80a737e4000805f072e129c5c580451be60e7c6fe90d7092a003c0978052808b04640e1402f815637fc6fc802f094e2e2c6fd810f185a1254070402f815637fc0408df1030e37e46fd8001194a017c0178b8b003a028413481490d021a14132826b1fce1b146f49101018e01140cd8c2d0a3634e411e8df702c2047c4948df2805f02ac6ff80811be237e46fd80231bea0004652805f15322a6c017806104ca09ac6f491010aaa066c0cf8da91a7204bc05f8161013612fc0e18dfd1be6151c19b8bef06b61be4352409b800232946fd80ab1bfe017c0408df1005e01841359101033634e40b080bf030e37e46fb800707ba30b40528df2805f37ec2168df9000232940318a99153602a404d80a71bee30b46f4802f01a621bc126819b033e37f4517812f1eae218c6d48569206637cc7cc8547127211e43eb40619bf602ac6ff842d010237c40c38df900023294031805f0df61afc03081611a72066c04a827b1bd20c5c0dd850d0a3623a46fb4061830e3ea47f386fb0d7e031c6168fd50dee018c4d28061137214346f48df71f1e21bc1dd8dfd020637ca063c187000232940318169000e2a0c03081b5045e37a418a89e88157000465280ab185a026c0408df104e6061c6fc8dfb1faa3d441ac40ab818e37cc6fc8dfb028205140558b8a828b017c1d381451bed05060408df104e6061c6fc8001194a05045c5801d0142052633882688283031c6f98dfb000202961d880a482370f9c85040c7804637d46fc80811be2061c13980f71716000465280c7021e30b404d83e716063ea2087c3972011031e6fc80811be2061c13980f71716000465284790696031c054809b014e37dc6168de9005e21bc1268dfd076a21346d48569091624fa081c0231bea0cdc0008ca508f200ac1ad83570a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x22f40d788a681ff376c87984ce81ef1ad475140ef8f520fe410682071925038e83b8bae81c3243c193880a81b32044802848a81a73da48ac899701a641bc3a1896d20e22622069d15912d21fdc4c240cf939e0bba066c4610db603fa063c7b5090d02fe270897480fb197403e40bb89d61efa00dc3a1003502ae0658e5c815314e440940a589be3f4a051c02311b1026e1a0842321fa1dda043c329088500de01b813e80a30bc4330810d0c363d8c4c08d1f0a5e210c0288f8705920b045368875036645342ac8c2480fb197c806406f93c64662001c5a3000501b62ec889b22ea2222035c5d904961e2c8a540638a76159a030c3072081017e2c087b680bb3ddc53981ad1041016e32885f905bd014e2318904808b00a4545403b86ee153201ad0330f35008e01188bd0076231426f8035163a17ba01ac023117a01145858035069601742518052808b257402287a4806b257431387650e2600d42e88023117a00ec46284df1616167c45384a306f60d3c45980d700b616b47a7405d8076008c3588eaa80b70114443803b118a008c45e880102762a8439686e52051011601180451082257401d86250eca1db438987270e76016c02e802f05f50176022803b118a008c45e884112ba18943b284df23a5016e0118045119a22f401d88c5154a22ca022c0c5007600d430c863b05d21984349823b004622f446284df0bdd00ee01d823b12ba008c149403b804622f401d84a31082229c52280c48077257401a85cf0c32188c308803b008a20040628be1119a18943b287630bb63ac4423805b02a21b5a02dc3d305d218642e78be100b6017c02e8ab5012a41e4278806b0cb2097417b883e80bf0ba410f830505c5016e2e78619200e2f840a9805b0116024c10f829714b620f4091838908a9016e0a982e90c32173c5f0863900b6017480e883d0642272a02ec12307aa34d421f8a71237d016e2e7800f06f201bc88286f308de405a022c5cf0c72186406b81b11352031201dc0350b9e18e430c8023117a221c062803b01ae26a44238fa5119900ee44382a912ba008c0d38625155a0c043b28bfb1eb500d60d288d28047008c4598035119a139c13f4035808a234c01180351e82153a01ac03500761eec2578053871e229a022c035004606a429c898115ca18841b4855d068a18e44ae83cb0b762bf201ac023006a198446b88b30c2236d43fb88c4806b235c01188b30c4601142308b0d15d6385c51a834b01922bb446981a906d2005c0e282bd149e07cc01a404591ae00ec0118611118a01140d48981233a0da445384af0b1e1eec313882d0ece07741e34045804622cc27086231ed2090469f403b8076231443c80c48077008c45984e100763da47a7403b804606a425d86111d561d9c01d83c703ba26042ab83cc80773aac3b28023116618448938800805f43ac06b8b1c804706942c488d2803f007c0118bdb041a3792011c213041e2e1a00fce4b174e08446e5401d8dba190c45a4019806204ac07d40038ed21d5c31f86470c3e197c3118619072e0e2c1c4838f003a007c4798ab508ce033c26a916b1e5629440868129003215a400183628033033c30c883d1e0e460414e81e1003200e41ec83e1167e11040dc8d81214e0794346871f0046009e5c987c917ad008e25a84b708f214545e3401f803a1d5c323861f0aca197c3b488751e42008c00f802709363bf422c846b031a15840e087e5076245e42df85370c2a0d2c15d877b0e3211fc06d812c804f008c00f87570c8e0e3c1c4863f0c3e1864248870122d6009c30587b90ac5009e3ab865f0c3e0bdc31f87690c32183c01381050575009e29e86490c7e197c30c8abb06c62d343d789fb0f1a20f401c829d0c6d008e3ab865f0ed20aec3ab8647003a0e24324865f0ed221d401187af0ac2182c77e8147020a20f40d84023803a187c1b98023092204148da836280471d5c32486470c3e21d424d87a31dfa11ac2b181c10ebe422c0d8916e803f00741c783890eae18fc323865f0c3e1da400f82bb004e0ec41b9802f09363bf4235856303824314011402f871218642488105002e3c1c00140278c8e197c3b487af0ac2431477e8105025220f4011c29d1061007e3ab865f061500761c7838907161da43ab86490c7e191c30f85650cbe21d430c84f1092a123400e87dd232645ac00f850b1cda066c825802301b6445c01e8eeb239225940738557078200bc02d88310b7e403429b847d1b0206b4259816f0d761c948918890804704b41d880330046475200fc619091a187c1c787570c7e1da48c9801d0fba12541c4838b10ea197c2a283970976142401d9117009e0ec41da82490f1a475406c887b012a08bc09b90d5029a0c2c12f87e514ea007c2f080271ce239bc7398d890a3644ea013c7fd0fea009c03f8c4f189a314401586fe804f009c02981690089014e0138d8d1b16027c21b404598de32fc6458cc3030a16d200fc01f008a403201dc757091a142430c861f071e18fc8c9916b003a1f7424a83890716192432385650cbe21d401d83c10aae0d8c4b2812c808b221c24b8898807712ec0868619072e3b7c0c6860b007607841e2822f017620dc096911d0afe2c5c1a484d907c2111c58480450cce014c02e805f1baa2de45b487b11791017e58f82b118a5017602f8c3280a7014c02e900d003e) (ReplayFast.packedGroup 6 0x3cc07580ef0a7e03d406280ff021e18ec4758ad0821f2b9407980eb0a7e18840b8845f0c363e6c08482af03920c3a084c0f30722471207fd01106160b647cd40f586560ccc51840ef93022b94079800701de2bfc19c8edf0cd20e02077cf411e56001c3d68219079903662dc811081a720ec12a40cd801219b40038fdd1849007684a825c800f028c4c0801d000d021e30f83af057618d2036c2ff1cfd00764c08009003a01b404390850cc214142818fca810f27747a0808701a60dbc3c9806d0016324406684e322b20d2c1c78997048216bc07f40d380da002c4ee80870f2600741b0836f0696117c1b880091142085c1c789951a8209043a9406d803a0d8422f8371001203d48298ae51e8203344ee80870f260dbc1a580ef0012117c30d838f00da03641d786470eae0904069406d93ba03343c9836f0c3e138c036899681eb0d844164087803a0d841b7845f06e200240438a6f1141021e077836f08be0dc430d89b7010e041407483b10259021e310861f13ba3d04066801d03b20dbc1a5815b22b203d42718c91132e01b404381090a0a068a036cc9122b201b2043c6210c3e265c7a089dd09c60dbc1a5800902122bec3308087065d04262ca80ff931a2614435890c81eb06944ae881d1609007e00b91c516b500761b7845f06e227746e4838f075e007c22e81a1033a126c30f801c803f007c1d7838f06de277422f83711b9245c41b080ef0012186c07a80111e0e1f7430f8eed0afe1e0c00ec241003a233207ac45f13a5007e4ee8f410716007c07a838f1342117c1b88383071e277422f837100120ebc1b091c51e821e4c1d8917101de186c00882210a960b943238eed0eae33ac6a089fe81eb3d9488386cf1e3e094a00fc9dd0f260e2c1c789a107620ebc22f81a1033a126c30f8d41003d03be31d89dd0c7226042dd80050616002c7a9838f07621a5206cc0d90d7903867d088f081b3003427a40d18b4e1da2065c1db10ed02ee5c8851b16d901861df81b080bf2f4c70682071c89016628a84e8803f27fc879801e80a3472c8798254809303e4021c9010f35004e2a485eb0175002e63e82b90cbe185c02880130c3a18c42d08391008646e48198059200a015c51080d901160224046800d001615c4024828500be032c7b3806109ee183c16b825281973a8c8208fec80c33d9c30782af05ae3ba46dd85cd0fc1017e2338eaf0b9a2002024cc7d0572197c3e58630808731f415c804315ca1b4463e82b90f76017c024804315ca2cf425288bc80bf197c30e86310b42229a021cc7d057218741c8865f0c6216742d086170ec215c402188a718fa233415c87bb0956017a021c57101f214ac7b1804280bf31f415c80f90c2e20144b28f6301e9010e0de839308be03d406589651512026c22b84311d45004e030865f0eae06bc030865f0eae0edc63e82b90212014407c80ff00c2197c673861f0c2e1aac51d804303c603bc864810b0022004c23580d10a85010e30b8c7d0572187c08480ff00a203e43558a3b1e56010c32f806119ce002402f832301c204f47f0867d02361eec097810f05963204596812118ed046e63d8ca102360b2c3e240e198fa0ae407c86170c3e1aac51d8f2b02460382097c1f31109048e63e865f0572339c07c800900be0c8c30b861f0d5628ec79587bb023607cc091411b82362cca091c4cb0ffd047e0f988d680bf0cbc02f8fcc823732ac0908c86821331f402882b901f2042408987ba821f2cd41018c948213197c087806080bf004487881fb01dd010e63e811b05d2014415c80f901fe197c030875719ce187c30b804300be047c1db83af07120e2c077810920f2048c17188e31e56066c3d14123844204f4369411f85d2197c30f8c7d05720e2c19782e920f208e459082e30c1a127a02fc05100c2197c3ab80ff18fa0ae407c8043023618ec30b832302460edc1d9838b06a6094405c404398fa046c32f8ce70eae078c02183230245010e63e865f19ce078c08d82e90eae187c1cb82b90c2e047c02182e11e561bf402f8123876e03ba02fcc7d03c60ae418a813d21be09d433389f7012e02dc089805f193a31b45988c9b190a061415282808087182c15583b7075e0e240778a89027a010a08fcc7d0cbe339c0f1811b05d21d5c15c82e30f7a3cac3d183b701de3b4c089805f0fbe327a08dc1ff222a376c3de411983fe44546ed88e281ff014407f406180a2018407fcc7d0572036c57286d080eb119c757406180c207ec0fe801501260e52039c07300ea00242d940618c3e014463e82b9023203fc0304119939a03e41ca8e4908be0fa2030c61f18fa0464030800918fa197c31880610d56197c7ee85a680c30ae4355865f0c2e046c0858091072a0184679411b80262a5c1ca90df01dd04660898c7d05721eea081c3a7114d03fe02c8057011a3f0a028c0ff00a10186864806080a3235c63e82b90f76197c30f863105e219e42ce88a711a601240288c2506fa22f41a884a516522f12028cc7d11a6229c15c87bb05e2197c30b8103094a12ac02888bc82072ca40818ecd03c6076c5c14051919a0144572410f876e1d5a084c01100163ce454441039652201207fc5d90ad6178407f810303e63842081c65f18fa0ae42ec856b0bc203fc30f86310f76040c3c1843b03e635dc0908b9682071eec46684ab0942)) (q (ReplayFast.packedGroup 6 0xfb45b441f5988638bc11b8dce83e339842618d4483d305dc0c9404b872e012a011c397004507961a688a683c30e7445341dd8b26229a0e9c599114d07461cd88a6839f0e8c45341c7873e229a0e1c3ab114d070624e88a6837b12ec285415d897605720ddc4d7118906e626d88c4836f13f4462415382a623120a7c14f118906ce23688c482ef119c46240c5818a05da017c02f047506a67e3850a834b143c19f407989be1b5201bc03700f1068e53988211fb63dda01dc0150075008e01184b4833f1d54462418f8a6e063a0cdd1cb03f6376c5a440eba0122134075419783f2333a07fc08d0c7603fa0c9c4d51189064687388c4831f1f5418c8924831b002402d4113825a044c121414996c6130c5e040d3918a18e40a440298052034a0c4c02906e905de01487f882e700a43ee417180520cf20b7c029147105b601484f682d700a47864165805209da0b0c0291005056e01481f082b300a46a64151805209220a6c02916ad05260148ecc828f00a48b5414580521e320a1c02912c9050601491a8822b00a481140f98052074207ac029204903760148fa0818b00a47aa409b80523c1a032c0291de5016e0148650809f00a430740499ad2348c2618d62808b4144462404380522aca01ac6130b92026c76887351e1619ec2f682b28053051430c861714a607a40a18065006a3b0c014864d0c8a192c0a34035914e00a430c8617029a294c0f48af307322c1a014c6190c2e206403283b70c2e2c3c30c82410052016c5628b0f00ca17d42f88585119e083c545402980ca192c32680c5005218640f1803314fa17dc02d801d098217c424d8065018a192c32680290c32078c0198a7d038e0964095804f006900a60228029008600d403283b7161d010e0228035008601941d880290c32185c5458af10a8e2652022c03500ca0edc032864d0c360114024864b00b6193406e825d0086186430b814081bb01144808064808b0314032805b0c9a1914325812b13f2280410782f2806b019402d864d0c96011406e8034808b276c032403580ca402403280c5006a04ac02180f501f2011402186190c2e157a07cc05b13f2280411b807e81eb185c424403580860314032805b0c32193430b861b0c962884819803504ba09bc07c8140809f019402780c50252016c32686450c2e03d2021c04309e2175c4ae850081eb277c19781148087031407a861b00ca193402180650be217dc0b040f580ca03d41da80c501f203d40a4815102b6056430d847914ce25da0adc0f900ca17c42fb815b02c304a424d415b941a186430d82bf0fb505460a8815b0052281207cc0650c3604ac07c415b876201920a8c619160229ac0d2898a81eb052445381510c3603d40accb0114d623320a8c15900c90526322852a818b03140a48b9915bd05261db8064818b0524032815115be056456b80c515b5056605a8d3282af298c54390a682a3229c0a68ad3073e2b6a0a6c0650c32186c66d4149962601941da81438c32185c2d586170c32073a062c065081a0edc56980858732229a032c08500ca186430b80c5029226bc0a18b85138d052630c86170426081c5c28aa8818b016c30c8065010a185c54a8143170a2b22042c06500b6186430b85a50482271c56482071551019602d86190c2e02142d2824103fe271c5648065041a2a3a032c05b0c32193432581c500c902160a480850af2271c10680c5151d0526042805b0af22b22042c05b0c321934325808500b605244da821114f50526109805b0c321934325820f010a26aa0a3c02905e5050e02d820b041226d2062c05b0c3219343258085838a472c032c89f03c5016e30c808503c6016c0a186170c36051c062855f00ca22ec1c78148828f051c0a141498c32185c45385ab03d2128c5874085828a052402d82990286186430b85ab03d22b7c160814d20f2041c6948455160e08541c880850c9613320a6c3930285052602d814312ba05140a4839320f1052630b86190b56229c30d8d2901ea2c3a0a3c6190c2e0e3c0f44145871e050a062c6190c2e2e145474085914e186430d832d05f204b202dc05b028e1f4c325864d2096050c13c89f714520a542a0838f0289016e3e981430c2e0af456786190bea19342f986450c960314475805b239602145ca4147a096185c15e861903c629fc4108a3d05fe2b3a0a2c6170c32229c2d581e9160e271c3fd87908287186430b85a50c32185c12081430c2e17846a08b18828725742f08b190bb218640d289928283157c4fc413fa32e45b40b6413d8c26172c4aa413b8caa233207ac4a301e904be8c1873c82470d948d18e2e81df11943a5402781de009a08dc91b1f6614f4088c561068a158a087c84d23ca15a2084c413134903fe50f82c281eb12a44bb4051a18a0142079c0611e9103be07782070426383a077c5df1c8d03ae00e88ca81c303e430d902a8137184c2d8406f8c761fa2002c0a3000e117c30d800b00de18ec31f860706161d5c04d800480df26047a08ae508be187c19c80eb0012038424480070c36005c00f8eeb1f421fb403780a9018d038622f861b15ca03cc075817101de187c4c08ec10672033400b8eeb0c8e0382077cae502e203ac0798f41000e117c30d88c101de188429f80f502ee07bc7cd8109055e07247d0816511e21744414898081eb002457281711182) (ReplayFast.packedGroup 6 0x390a01fc2ed029e0b8a00dc0a3001e1eec0688021013e0704040812b007e168400d811f1ae2046401890f30b2e35f200dc0a3013e003c3dd80d1004207040958081007e168c2d0862d0b0e1f8c093850d00362d4402e80a1001a00f40fd8cf9040633fa02ec19b023e33fa01fc50d078200fc19c80f303f20f0419c803f223a47243248bf88037028c0fc809f0a2a003c3dd80d100420704040812b0fc614342df85870c5a18bc2d085a300362444050800d007e07ec07b8355037607e4021805d152502860fc89110b7e03f488e8143055a14c4813805d044e13e200dc0a3013e003c3dd802103821684095815f03360ebc07b801b023e02ea00dc1870142006c34286c505fe06d207bc2b11c0d03463dd8081001e04ac04f8e7901c639f406880eb838222f2068c0a301a2168c01e81e305de03c40f3408183f2003c04f87a11cf23644278812b17761f8c0718e7d0102375c068820d038241544924081814618b40e581430102123402740e39776070c109820b01a238e48248e0281ab35c45ba82071af903465dd80c78146375c1068203042238e47018e7d0b4243ca04fc0631199026643a80a280c7430c051404b8e2e030a01cc2ff006307e444c402183f20bfc492400f814607e400780230b4200846e780390062399201cc0a3001e008c2d08b0a806346b4717820123420002011c769014500860518005001e187c0188e630b4643c456c83af076e394c5d7802103ce026c2488023026603ea011ce5f01ee32dc09884790fb10086010800f1cbe03dc01c803d188632dc04c84790096318c01140319046028a007c0a303f2003c30e84ed0c66191c32480312012018c40d80a303f2003c27680310c3a18cc323864900c6373c80485351cbe0a7453981f503820014434406381d6078a018c0050146003c47a8e5f175e15e400082311ca60094071400f8146397c0838ad9000a2bfc0078baf0462070c7298e631dba0244214861f03d2027c018846b020a0354063403181463ee4323833904563a14203903f1879003e018800f01463ee4323808d072a3b7403180d08063028c0028e5f22161da43be84bd1cca44e40e0913a801f001472f91e300aa394c0078031206232dc73284792271041e3dd80f7820e03dc5d741079b06043472f8117023a341c8268cb681ef360c0908e5e81eb0054078d1c50442238a066c1f90da20332074c6130b8645ca070d10b0145021e0ee88d6810747042264037806e038404180e9039e021c5b240e99d06130c6a74083810607440a440e181c2020c0e88bc681c32f4c0e78e8a806f07dc3f581e1006d033609c87cc818f05bc0b5830c802713ac3ad866f0e8a1c540094073877a04b2036c1a10379019644f81c514b5014e0bb81b700771de40c940379ab23a742618e96803f2cec66781c319a50016051800515c9002e466806d0fe1001e4108a7300ba222a002c61f003e001c063800b08be28d415d805703de1da40ac85a70ae215e4070800503e1007e00380c7001600dc00f865d184a14ac02180cd0a060c2c07b401f807603a4078845f155e187c1c880530936007c23d81411301007e22f861f00a6126c00580c7006e00ec1c88fb3072603a40788009155e001c00f830b1d46056406e8065035245c44c085d31c4a096a032c08f0112412c039816c80a7002c063803700760e447d9839301d203c429f800908be2abc003861f13ea041c09284951f721da403286470c7e3e8c2bc81c9238a2e24014830b0322231c90c809f00a62ea43f3807c80a7040c55e403b81e2117c5578007018e187c029803b061a27d406840879796130c5e94053800e031c6124037818e03a4078845f155e001c30f800b00a619743718981184a00dc66f852b0076140c297829d0b4e14641fd914d02820bd2029c0c703c603a422f8aaf000e036c30f800b022204fc07a818902561acc0438b4b01f2014c61240878016031c06d845f155e04fc0f1811101ea062409586b3000e169c0d78579051e0c7408d8b7d0206021a0d7c00708be036c088800b018e2abc09f80f50312078c09586b30b4e15e418e811b147e021c28d892c8313031c0f1800b0e2236fa09fc82114e63ddc09f8d61026e13c427981908223002c14e40f5818e078c0788007001603d4092812b00aa1da42c5838d17ed03d606381e301d2001c30f845f0d660444043811b01ea03e402988348237001c30f845f169624bc093862f093610a406289810852117c5578007018e002c27f83f307f6202402d81a905a60bd2088c0c703c6044418e8a3f0a3621ca088c6b308be187c0a380f907223eca043c007018e2e046ee8dc50386081c6f08dab0af2169a003c007035e1d5a003c9810c7e001c063861f03c6002c14e845f010e154c3b48147077a24ba043c63f000e031c30f808703c6002c14e845f0c5e04ac1c781471695021e00580871301031e088811b018d044630f91d70b3a14e41c886470c7e0444572411b8c3e06248eb859d0c8e18fc08d8ae48313117c55785890f6a187c4c08ae5146a0da4074830d13ea3ee4323863f0c920624005898106d2117c5578ae5146a187c3da830d13ea3ee43b4863f028e157409281f1853a24ba0c4c189002d06ee3fa8d61111906ce0bb81ba833f067c0dd81b3003d027e0f88e58813b027c04e8cb083f3002c05141f797b2))) (q (q (ReplayFast.packedGroup 6 0x7e4089412583f2063a051c845014504868eb80a2823b19e4051406f83f201ba03ec07d0145046e0fc829a823307e451e40a98152028a08bc2dd014504460fc8816821f07e43a7410783f20a5207dc1f90fa503de0fc904a81e713b405140ed83f21f02075c1f9201903960fc858281c707e42b740df83f2244206cc1f911c903560fc884a81a307e429b402d83f200b2064c1f90b15031e1f780a2818307e458b40bba126028a057d103014502ae7dc80a2814f07e43c040a191ea028a04fc6310145027631780a2812b197405140818c3e028a03fc61d014501e60fc892480e707e448f406d83f20c2a02fc1f9061101760fc8310808f167405140458b42028a020c1f9053900fe0fc82ba8053168c05140258c66028a00fc7570145002e002800a803715744dd401383f2007c00d8cd300422cec0148013000a009464d820d0fa632c2014c0050146006c66985791952167400f802116760ce48c8820319350086051833914ae0234513859d000a075200fc0a3001e006c6698ccf198e08c459d838d1952007c6588263201201fc04e862d0042015c02a8129191a022c638818500520d0c1a08ccb086600fc66a85730bd100fe5058a9d082e1a2453b9099045e054464d40298146003c00d8cd3199e331c1188b3b00ae04a46388055011a0224086838d1952007c6588263201201fc04e862d1416435c1ca8cd50b3a080464d81e321e2079c004814502e605fc0ca834700ea20347cb8c7e8043007c658801b19a6333c663823116760e3465480330402326a00fc1f9198e003c00d8cd3199e08c459d838d195246e4059812918e20a8c13c82b1197d006e00d801f198d006e2c380211962006c8f28b3b005201041088c9a805300144814021803e331c109820916760604654401f838e333a00dc0a303f2334c00d861d0a72007c2c28ca904f6251c1058b3a803f07e4001906d003d000e00180a28037028c00181f90036043c2e8829c803707e46698b3b039e331c3e98edc8027333c1188a27198d002e01c809f003639e4075801b002632fc0058d0d00f239e405e80211cfa038c6c68a630d52086c07283b11cdd008600d8013197e002c03c87bb1cf222f423c80731cdd002e005801b0026027c0108039092a39ea010c4f109e601143d08e7e8017006c009809f0a1a16fc00788bd007e04a4010800b1ac200c2005c1f901461f8c28681010fe2002c24782ff0cee476428e8cbf17760a9c15487e10382038c23c87ef11c6031c73e8e6f0c3e037477d402183f213c4286800b1cfe00840148047015e065c0e087c3071e12f2023c1f90ca601740238e9a80bb07e402387c28043194c0108a250f8500865128e9a803707e4009809f001e006c0ce8a2b147a0a0c0108f2b0252125402f802981aa1454432402183f20c2c1628a2b050e097c240819d147a008424a81b28043143427981bd1aae36646688e451d3e060c05386650d72177450d401b813e006c01081f9014604dc17b850d061612040a784f300da3ffc3c387270c3e126c22c8eb6804307e400d8013013e143445e80210f7601743f887ab0da23232010c1f9033204341888a3d04be0a1c0108e431a32365c6678e9b014e061405e8a128043143430a81c1025a028c0fc819906220a1c18582d1147a120442a910d15820bdc30f807500060e3c0b7849b076e01b431881530c8e051401491831616068c6f1401b813e006c45e802103f2028c007858b06160b142409015021a0bdc0188081012a3bdc47b86771a364764153885d05ca1f8204ac0a30c3e0bdc6aa8fcf038205dc0a680a0810306b418d8d2b19da1bbc040873b1df1008600d82f70026008404f405d8356037c646403f83f200fa010c1f90f76036445e84a10a1a16fc09c89011a56059c29187f08037004c0fc90ab0615004e0fc809f0a1a006c03c87bb0616004c02e802101da0bb404a819f036102560fc8481034206a41a0857e8043028c0fc805d0026008400d800f00f21eec18582c5202a214404f88bd038202ac0d080950a2a23dc0408d2a815707e418582c506220a0c050c38f100207e405580811a56028469d40ab83f233b467f80a1835a225a040c18b0101017605181f90026006c00780790f760c2c1628481202a214404f850d09e6017403680958146346c6cc8d571dee058c630861f1dfa050c6d3405d83f2027c279801b0902162c0af805d012a3c7a02ec0a303f2006c00780790f760c2c176815f013e13cc0098481202a04ac2868f1d0c1a18040a68095147a017204ac1f90026006c007807906160b1442881a11a363bdc6ab401383f2006c00780790f7612042c5830b0256027c2868199012a28f41418013029e13cc02ec1bd00bd004e05181f90036003c03c87bb03320324010812b10a2036c04f850d0b7e22f46158e5d1b4e18540e083c1089e161c3168075093613c486a84051ed206ec2908013122100860fc801b001e01e43dd830b058a04ac42880db013e008468c8bd11b2e06140408d55019206640a78e5d147a0172040c2570182426a03cc1f900f1006e0fc801b00f3043401fc2bb001d008603c802109b9006e0fc80db013e003c3dd812b024e1f8c04080d10042006c5e88d1900f20bfc1588e0b239638a401f80a105ce238c0648cf51072369c6ee823518bd028630686010156059402ecddd041a) (ReplayFast.packedGroup 6 0x4400680f307b646ac1be8029008202ac324802b0ede2a12015c005185604d200ac0fb002900a607082b5001e010407d80052372033400680110d2e03cc1be4001805207cc00040298032235a009cedf00250076735802903c6043c0ed8dd28033011405040158166213480481108027107457f80828023004404281031755004672a81e1176100360068bb103c23b7472a400d810a040c76e8baa8017005400c8e490a52005400c8e49001a002c8e281c9072a024c048805d03fa03ec0038055005a39fc466400b802a00641ca80931c92024402e808115fe01bc07d8007001a015429e8011009e124400580f5003a018407e812d022600fc0098e30803b0254293400b802a006429e8aff00de0e5404981fd003a00ac01b822903ae15742ad803b0016018c09d403b95fe100a01bc1170ba60632015c01d003200541ca809303fa03ec57f8007001a0154008809d005620f408b80d701de04c2015c09d001e191c29e800d0452075c2ae840300ee014a00ec01500320e54049809100ba07f407d8007001a015409f801e8033001c00680550a7a004403f804702423e34323864900820c7c2b1914913ca072400c82df027d0066324806d0afa029a009c00f02062e7a003c025009202d400c8013002a00348e28063015a03fc0468395018a05ac0238177019203c403081e3000e37746b28059119900660458089004a02b405a80ff0026001400c8015001a47140318049011a0e540b5804702ee008406480f100c2078c01b8075000e10240f5803a8033004401280b5001a018c07e80c900c1004e00e80890116017c0248005004a02b405a8097037e0054008800d00ae043402d80190252019c02381d5071a435c034807300f2004c6c68d0d189e00ac49080bd02ae07944d94079810a343c6608c511b1e0fac0ab40739cde39c465e8e011896342c6c48e7304e205a40c2851b021101a606880d90a5e03ac0e08d1305623822033c08d002a0e5202dc0ab003b01240028025015a02cc05a80150c8e192404a809d003a16fc007805b01e6075441288cd0a0e01cc42f80e3027a259a02dc025016a012404e800f000a02cc05680890116017c0fe80530036091403e86c880a70254026c825027501260468015072a0094006805700220234045801500fe01342f289e4807720cc283881e806f005400691c50112022c00880c101ca203c1154025811a00540128394805b03ac06881c106390096033805300b6174c03c81c90c1a00dc016807f0c8e00943278047011200140248b8900d202e40bf842f0892036c2f1803a809300142e98647004a193c2c38011001a012424a811b01fa01a47dd4049804a00fc0468089093614ac565804880f3014c02d85d3006e011c0f1805300b6174c0458067045200dc008800d0a7e15e40eb406780a6016c064864f0c820044006853f00fe022400a91c52392013c03c844900cd01e604484c900cf1a9c03a405b8192014c01b8047002a003402d80f10ba9016e02986470c8200dc023807f0116016c05b80b1089a14ac246817302da175202dc015000a00dc023800d0702014c264813b0255014e01b80470022014c2488579000a46ac033805b0082026c05c80791e8600fc6d3812c80f3019c01b805b008202e402380530af21234294860d0022003429f808b00f6203c792405b800a014c24680670a5200dc0648047235615e424886050116003407a80090256016c083840b00f21ab4099836480b7171402d809d0d5a04cc0914067816e02c40338037008e014c2488579016e026c04e80050c1a0044006853f0116078c08d81d701fa0454114409b83c624ba033c0090039014e0028015001a004429f807f011a0324751804f238a026c06e80f9006e0224045805301da03f4033810b01de01e604e805a80cf027c08d80aa809300142df801102aa005490c81b9000e012454980de80a7005400680110a7e01fc04680c91d46013c8e280dd006e011c00291ab054e026c07c8053092a02bc03c808d0112022c0338a2c80f300142df85fb0192023402091830eea3fc446680a5017201e47c98082814b03240588069025639fc28380e280f301e461b81391b7501e606a82cf109d014e002808b093613c404f80ab0236036c02d800902ea010405c842f0076112402980a509be138403c91d910b102968c185fb0ef618f438c872b0de2049405280bf06a222c201dd1830bf616fc09788cd0dd600ec092409f8c9202740938041125d00de03f809f0c8e18fc324803701f2037404d808b024e01045a5403780fe0044006853f006e07340be4037800a18340a080a10022003429f803703ae124472e811a806f0234044807f013e02540bb81bd000a192432381410286022c00a800d063e3d7c8d5812707be1a7401b4143811201d20a0c07f0022003429f8141013e02543248647011205dc0ae8143016e02c400e81b082870224008815d00fe027c04a86490c8e01fc04680890116004400685e50362279403385411ad90506306809f0c9218fc0bc817b016201a40b8848d068e00dc0bb413f9062009c03ec07d02730704068413183fa00fc497403b8382139430a877f158613c422c845b007504ae036812b1d1239bc06881c101d504ae03680d91cf208c45dd40d981a21c5c06c400783f2001a093c1f90d9903fe0fc80fe8227)) (q (ReplayFast.packedGroup 5 0x1445e8001002a176446b811d0e2e161c45984eb0185001e0008015000e1e84004811d000a22f438b80010b0e151400588cd015e13c432d835f0f0d002e00288bd0002161c27280128013001c3d088870032235a003c005117a000400a8587000e235c22580431165001e00288bd000200542c3811d0e2e030c0d38005117a000400a816111660d542c390010e7e3ac48a580308007001445e40018036001401888bd0006002c301800103b2139400388b30f3e0d540d28474800f001445e84e50062000c0058007100206b40744007800a007c31f8003001222f401882ff001615140008071010205fc0bd8159026e3f3c0bb4003800a000402080070132233400885c10006471a008c005013216fc30180310b2e3f8a003c0050002078c2e78041117a026446680038f9e2a5c0f18081003e000c31f80070382009c0ad80bb2189002e005801d11a6004400085d11f1a077c00b803111ae047c17f85d90cae15b43c485ed05521d24573888703ba2674073814a803b001400588bd105e180c000803111a60bfc00b88d70bb208ec4304017800a077c2e880bb0672000c1bf400b80020044067800b0062234c400883d002e01fc05188cd1ac211ac08286e8802f00c417f88d7023e176432b856d0f121e3c2f687490de22b9c8cb81dd018e2332005c0d711a50006005800103a60e3c2c688d68017005c00588d2802f234c00286030072000445e80871616279c459823b09d62182005cba50c8e007a000c099000a00042df801700620bfc45e88d3027a211c00e800b0e0622cc1aa8034803b0014466801700620bfc30190eb034a3a0200bc031000a000430185bf005e01ac7f188d70152005a000c8cd002200c440082ff1ac2465c0d684f109e61bb4040817709361b640808001056e07b43cb401b8132233200cc58d0a661d3200bc597006100060948000802b027400040138096234a008c03f0001003660080ca800f19cc7ac8a970066001c00b400b81ee0462000c0ab0c8e1924000800d2396002c02880f300ca03ec87f85408017000405586470046038400280110af2169c0fd801300150046055863f0002020400c814702ee03840068023119a13cc0fe8093037a01042c3801d1c6500360478001004615e40fe400180020032007c4f90a66235a006c00d0156191c07080150036004400780250042026a012c011001e02ac324864701c20014014841d08aa02c401289a303ce271401e8135019900a60708011001e02ac323802181e6004a00dc01501c202ac3238023049e003c804804c802b008c0108023000a003400d892e801b02ac070800501f6000415a800f002a) (q (ReplayFast.packedGroup 2 0xc42cb8001002a161c0068dc70012047438b81c11e16370c46684df06fa018c1f981b703d1002600280010062001c2cb80410a8a078c0068dc70006089c00a85870b4e003c2df84770772370a003c0050002005445e80070bb2235c004800b034e137c069400b800a22f40008015023a1c5c2c380c28013) (ReplayFast.packedGroup 0 0x400180470b0e00c403588d68007234c0028003000e089c020854503c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32354 : (runProg 6 (evenMask 217) (s32354,get4 s32354 0) p32354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32354 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z971 20),Z6126,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1969,Z6905,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7597,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5333 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z6364 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z7064 u108 108),Z2162,Z2162⟩,⟨Z3352,(R Z7792 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z493,Z5559,Z493,Z493⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6674 u108 108),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2431,Z7227,Z2431,Z2431⟩,Z3666⟩,⟨⟨Z705,(R (R Z5820 u56 56) u120 120),Z705,Z705⟩,⟨Z1761,Z6801,Z1761,Z1761⟩,⟨(R u99 Z2658 99),(R Z7442 u80 80),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5010,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,Z6192,Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z6950,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7648 u28 28) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5355 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u120 120),Z6428,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2255,Z7095,Z2255,Z2255⟩,⟨Z3413,Z7848,Z3413,Z3413⟩⟩,⟨⟨Z564,Z5609,Z564,Z564⟩,⟨Z1634,Z6718,Z1634,Z1634⟩,⟨(R Z2478 u64 64),Z7290,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3729⟩,⟨⟨(R u71 Z751 71),Z5956,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z6830,Z1833,Z1833⟩,⟨Z2700,(R (R Z7485 u80 80) u108 108),Z2700,Z2700⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5200 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R Z6256 u28 28),Z1109,Z1109⟩,⟨Z2058,Z6990,Z2058,Z2058⟩,⟨(R u126 Z3197 126),(R Z7719 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5390 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6512,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2306,(R Z7141 u108 108),Z2306,Z2306⟩,Z3470⟩,⟨⟨(R Z621 u5 5),(R (R Z5669 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6748,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2548 121),Z7332,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z6014 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u108 108),Z6857,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2772,Z7513,Z2772,Z2772⟩,Z4816⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5266,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1132 7),(R Z6313 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z7028,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),(R Z7760 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z461 u26 26),Z5513,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1496,(R Z6568 u28 28),Z1496,Z1496⟩,⟨(R u62 Z2356 62),(R Z7178 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3593⟩,⟨⟨Z653,Z5730,Z653,Z653⟩,⟨Z1740,Z6770,Z1740,Z1740⟩,⟨Z2607,(R Z7402 u80 80),Z2607,Z2607⟩,Z3854⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6056,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R Z6886 u80 80),Z1924,Z1924⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7559,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4921 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4971,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u20 Z977 20),Z6148,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1975 u110 110),Z6918,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2961 121),(R Z7608 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5338 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z6384,Z1177,Z1177⟩,⟨(R Z2187 u110 110),(R (R Z7072 u28 28) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3372,(R Z7808 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5569 u56 56) u120 120),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1600 u91 91),Z6688,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u107 Z2440 107),(R (R Z7253 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3690⟩,⟨⟨(R u7 Z714 7),(R (R Z5835 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6807,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2668,(R Z7453 u80 80),Z2668,Z2668⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5019,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6212,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6959,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7678 u108 108),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5361 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6442,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2259,Z7102,Z2259,Z2259⟩,Z3424⟩,⟨⟨Z580,Z5625,Z580,Z580⟩,⟨Z1650,Z6729,Z1650,Z1650⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z7299 u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3737⟩,⟨⟨Z770,(R Z5972 u80 80),Z770,Z770⟩,⟨Z1837,(R Z6839 u28 28),Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7491 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4782⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5206 u26 26) u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1115,Z6276,Z1115,Z1115⟩,⟨Z2071,(R Z7000 u28 28),Z2071,Z2071⟩,⟨(R u126 Z3203 126),(R Z7729 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5397 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1459,Z6526,Z1459,Z1459⟩,⟨(R Z2318 u61 61),(R Z7148 u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3512⟩,⟨⟨Z629,(R (R Z5695 u56 56) u120 120),Z629,Z629⟩,⟨(R u65 Z1704 65),Z6752,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2581,(R Z7366 u108 108),Z2581,Z2581⟩,Z3787⟩,⟨⟨(R u65 Z845 65),Z6024,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1877 53),Z6861,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u62 Z2789 62),Z7520,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4830⟩⟩,⟨⟨⟨Z288,(R (R Z5274 u56 56) u120 120),Z288,Z288⟩,⟨(R u7 Z1141 7),(R Z6332 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7036,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,(R (R Z7765 u28 28) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z470,(R (R Z5518 u56 56) u120 120),Z470,Z470⟩,⟨(R u126 Z1530 126),(R Z6588 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2364 62),Z7186,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3614⟩,⟨⟨Z663,Z5741,Z663,Z663⟩,⟨Z1746,Z6777,Z1746,Z1746⟩,⟨Z2612,(R Z7408 u80 80),Z2612,Z2612⟩,Z3861⟩,⟨⟨(R Z915 u90 90),Z6084,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1934,Z6890,Z1934,Z1934⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7578 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4988 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z986 20),Z6164,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1986 7),(R Z6928 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7629 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5344 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,Z6400,Z1196,Z1196⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z7081 u80 80),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3380,Z7815,Z3380,Z3380⟩⟩,⟨⟨Z548,Z5588,Z548,Z548⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6700 u108 108),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2458,Z7262,Z2458,Z2458⟩,Z3707⟩,⟨⟨(R u7 Z722 7),(R (R Z5850 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6813,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u20 Z2675 20),(R Z7458 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z4735 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5034,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,Z6226,Z1077,Z1077⟩,⟨Z2041,(R Z6967 u108 108),Z2041,Z2041⟩,⟨(R Z3118 u108 108),(R (R Z7693 u28 28) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5367 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1358 27),Z6460,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2264 u43 43),Z7123,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3437⟩,⟨⟨(R Z596 u108 108),(R (R Z5640 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1657 u80 80),Z6734,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,(R Z7306 u80 80),Z2507,Z2507⟩,Z3752⟩,⟨⟨Z776,Z5980,Z776,Z776⟩,⟨(R u99 Z1848 99),(R (R Z6844 u28 28) u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u53 Z2726 53),Z7500,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4789 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5239,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1121,Z6292,Z1121,Z1121⟩,⟨(R Z2079 u120 120),(R Z7005 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7740 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5403 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,(R Z6536 u28 28),Z1476,Z1476⟩,⟨Z2336,Z7164,Z2336,Z2336⟩,Z3522⟩,⟨⟨Z641,Z5709,Z641,Z641⟩,⟨Z1724,Z6759,Z1724,Z1724⟩,⟨Z2589,Z7375,Z2589,Z2589⟩,Z3803⟩,⟨⟨(R u65 Z853 65),Z6036,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u5 5),(R Z6874 u108 108),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u126 Z2816 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4842⟩⟩,⟨⟨⟨Z293,Z5292,Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z6340 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z7048,Z2136,Z2136⟩,⟨Z3324,(R Z7772 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z481,Z5525,Z481,Z481⟩,⟨(R u126 Z1542 126),(R Z6614 u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,(R Z7199 u80 80),Z2401,Z2401⟩,Z3619⟩,⟨⟨Z683,(R (R Z5765 u56 56) u120 120),Z683,Z683⟩,⟨Z1753,(R (R Z6783 u28 28) u80 80),Z1753,Z1753⟩,⟨(R u99 Z2642 99),(R Z7418 u80 80),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3866⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z6100,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1950,Z6895,Z1950,Z1950⟩,⟨(R u121 Z2949 121),(R Z7588 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5002,Z35,Z35⟩,⟨(R u53 Z1032 53),Z6178,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u7 Z1997 7),(R Z6938 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7635,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z6410 u28 28),Z1222,Z1222⟩,⟨(R u107 (R u99 Z2235 99) 107),Z7086,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3386,(R Z7844 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z555,Z5598,Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6710,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2467,(R Z7283 u108 108),Z2467,Z2467⟩,Z3713⟩,⟨⟨(R u71 Z745 71),Z5874,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z6818,Z1829,Z1829⟩,⟨(R u20 Z2682 20),(R Z7480 u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R (R Z4748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5195 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z6240,Z1103,Z1103⟩,⟨(R Z2054 u56 56),(R Z6978 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7700,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5375 u26 26) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1439,Z6484,Z1439,Z1439⟩,⟨Z2268,(R (R Z7133 u28 28) u108 108),Z2268,Z2268⟩,Z3446⟩,⟨⟨Z606,(R (R Z5660 u56 56) u120 120),Z606,Z606⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6739,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2535 121),(R Z7322 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨Z782,(R Z5992 u28 28),Z782,Z782⟩,⟨Z1856,Z6848,Z1856,Z1856⟩,⟨(R u53 Z2738 53),Z7507,(R u53 Z2738 53),(R u53 Z2738 53)⟩,(R (R Z4794 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z5258,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1126,(R Z6304 u80 80),Z1126,Z1126⟩,⟨Z2083,Z7022,Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7754 u28 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),Z436,Z436⟩,⟨Z1485,(R Z6552 u28 28),Z1485,Z1485⟩,⟨(R Z2346 u110 110),Z7172,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3575⟩,⟨⟨(R Z649 u69 69),Z5715,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1735,Z6766,Z1735,Z1735⟩,⟨Z2598,Z7390,Z2598,Z2598⟩,Z3830⟩,⟨⟨Z864,(R Z6044 u80 80),Z864,Z864⟩,⟨(R (R Z1920 u69 69) u117 117),Z6881,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u63 (R u53 Z2836 53) 63),(R Z7535 u108 108),(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩,(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5310 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1163 71),Z6356,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z7054,Z2151,Z2151⟩,⟨Z3337,(R Z7787 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z489 u90 90),Z5537,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u27 Z1554 27),(R Z6660 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u63 Z2415 63),Z7210,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3641⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5772,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1757,(R Z6791 u80 80),Z1757,Z1757⟩,⟨(R u99 Z2649 99),(R (R Z7430 u80 80) u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3875⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6114,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1960,Z6899,Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4944 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4950 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),Z6136,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1971 u110 110),Z6906,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2958 121),Z7600,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5334 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z6368,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z7067,Z2171,Z2171⟩,⟨Z3353,Z7803,Z3353,Z3353⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z5563 u56 56) u120 120),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6678,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u107 Z2432 107),(R Z7234 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3675⟩,⟨⟨(R u7 Z707 7),(R (R Z5825 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,(R Z6802 u108 108),Z1762,Z1762⟩,⟨(R u99 Z2659 99),(R (R Z7448 u28 28) u80 80),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5013,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,(R Z6196 u28 28),Z1060,Z1060⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6955 u108 108),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3071,(R Z7650 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5356 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6432,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2256,Z7096,Z2256,Z2256⟩,⟨Z3415,(R Z7849 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z572 u28 28),Z5610,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1637,Z6720,Z1637,Z1637⟩,⟨(R Z2480 u64 64),(R Z7293 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3732⟩,⟨⟨(R Z754 u80 80),Z5960,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1834,(R Z6835 u108 108),Z1834,Z1834⟩,⟨Z2706,(R Z7486 u80 80),Z2706,Z2706⟩,Z4777⟩⟩,⟨⟨⟨Z87,(R (R Z5201 u26 26) u90 90),Z87,Z87⟩,⟨Z1110,Z6260,Z1110,Z1110⟩,⟨Z2061,(R Z6996 u28 28),Z2061,Z2061⟩,⟨(R u126 Z3199 126),(R Z7723 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5391 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6516,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2310,Z7144,Z2310,Z2310⟩,Z3471⟩,⟨⟨(R Z623 u5 5),Z5670,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6749 u80 80),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2556 u117 117),(R Z7349 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3778⟩,⟨⟨(R u1 Z823 1),(R Z6016 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6858,Z1871,Z1871⟩,⟨(R u62 (R u53 Z2777 53) 62),Z7514,(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,Z4819⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5270,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1135 7),(R Z6316 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7030,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7761 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z462,Z5514,Z462,Z462⟩,⟨Z1497,Z6572,Z1497,Z1497⟩,⟨(R u62 Z2358 62),Z7179,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3595⟩,⟨⟨Z654,Z5732,Z654,Z654⟩,⟨Z1741,Z6771,Z1741,Z1741⟩,⟨Z2608,(R Z7405 u80 80),Z2608,Z2608⟩,Z3858⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6060,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,Z6887,Z1925,Z1925⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7560,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4976 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),Z6152,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1976 u110 110),Z6919,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2962 121),(R Z7623 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5340 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z6386 u108 108),Z1182,Z1182⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7073 u80 80),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3373,Z7809,Z3373,Z3373⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z5574 u56 56) u120 120),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6690 u108 108),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2451 u127 127),Z7257,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3691⟩,⟨⟨(R u7 Z716 7),(R (R Z5840 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z6808 u28 28),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2669,(R Z7455 u80 80),Z2669,Z2669⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5029,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6216,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6960,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3102,(R Z7688 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5363 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z6448,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2260,(R Z7103 u108 108),Z2260,Z2260⟩,Z3425⟩,⟨⟨Z586,(R (R Z5629 u56 56) u120 120),Z586,Z586⟩,⟨(R Z1653 u80 80),Z6731,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z7302 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3739⟩,⟨⟨Z771,Z5974,Z771,Z771⟩,⟨Z1838,(R Z6840 u28 28),Z1838,Z1838⟩,⟨(R (R Z2718 u84 84) u120 120),Z7496,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5222,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1116,(R Z6277 u108 108),Z1116,Z1116⟩,⟨Z2074,Z7001,Z2074,Z2074⟩,⟨(R u126 Z3204 126),Z7732,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5398 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,Z6528,Z1461,Z1461⟩,⟨(R Z2319 u61 61),Z7158,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3517⟩,⟨⟨Z631,Z5696,Z631,Z631⟩,⟨Z1712,Z6753,Z1712,Z1712⟩,⟨Z2582,Z7367,Z2582,Z2582⟩,Z3789⟩,⟨⟨(R u65 Z847 65),Z6028,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u53 Z1879 53),Z6869,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u62 Z2790 62),Z7521,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4831⟩⟩,⟨⟨⟨Z289,Z5275,Z289,Z289⟩,⟨(R u7 Z1143 7),(R (R Z6334 u80 80) u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7038 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,(R Z7766 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z473,Z5519,Z473,Z473⟩,⟨(R u126 Z1535 126),Z6592,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2365 62),(R (R Z7192 u28 28) u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3615⟩,⟨⟨Z667,(R (R Z5744 u56 56) u120 120),Z667,Z667⟩,⟨Z1749,(R Z6779 u80 80),Z1749,Z1749⟩,⟨Z2613,(R Z7409 u80 80),Z2613,Z2613⟩,Z3862⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6086 u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,(R Z6891 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z7579,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4934 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4991,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z989 20),Z6168,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1987 7),(R Z6932 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7632,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5345 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1199 20),Z6404,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z7082,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3382,Z7817,Z3382,Z3382⟩⟩,⟨⟨Z550,Z5591,Z550,Z550⟩,⟨(R (R Z1605 u91 91) u127 127),Z6702,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2459,(R Z7268 u108 108),Z2459,Z2459⟩,Z3708⟩,⟨⟨(R u7 Z723 7),(R (R Z5854 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6814 u108 108),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u20 Z2676 20),(R (R Z7464 u80 80) u108 108),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5039 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,Z6232,Z1079,Z1079⟩,⟨Z2045,Z6969,Z2045,Z2045⟩,⟨(R Z3120 u108 108),(R Z7694 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6472,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R Z2265 u43 43),(R Z7124 u108 108),(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3441⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5644 u56 56) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1658 u80 80),Z6735,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),Z7308,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨Z777,Z5984,Z777,Z777⟩,⟨(R u99 Z1850 99),(R Z6845 u28 28),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u53 Z2729 53),(R Z7502 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4791 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5248,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1123,(R Z6294 u80 80),Z1123,Z1123⟩,⟨(R Z2080 u120 120),Z7007,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 Z3231 63),(R Z7743 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1479,(R Z6538 u28 28),Z1479,Z1479⟩,⟨Z2339,Z7165,Z2339,Z2339⟩,Z3550⟩,⟨⟨Z644,Z5710,Z644,Z644⟩,⟨Z1726,(R Z6760 u108 108),Z1726,Z1726⟩,⟨Z2590,(R Z7384 u108 108),Z2590,Z2590⟩,Z3805⟩,⟨⟨(R u65 Z854 65),Z6038,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z6875,Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z7528 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4846 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5295 u56 56) u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),(R Z6342 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2141,(R Z7049 u108 108),Z2141,Z2141⟩,⟨Z3326,Z7775,Z3326,Z3326⟩⟩,⟨⟨Z484,Z5532,Z484,Z484⟩,⟨(R u126 Z1546 126),Z6622,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2404 63),Z7203,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3620⟩,⟨⟨Z684,Z5766,Z684,Z684⟩,⟨Z1754,(R Z6784 u80 80),Z1754,Z1754⟩,⟨(R u99 Z2645 99),(R (R Z7419 u80 80) u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3868⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z6104,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,⟨(R u121 Z2950 121),(R Z7589 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4940 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5005,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u53 Z1038 53),Z6180,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u71 Z2007 71),(R Z6941 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7638,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5350 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z6412 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7090,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3388,(R Z7845 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z557,Z5600,Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6712,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z7284,Z2472,Z2472⟩,Z3725⟩,⟨⟨(R u71 Z746 71),Z5906,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,(R Z6819 u28 28),Z1830,Z1830⟩,⟨(R u20 Z2686 20),(R Z7481 u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z4768 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5196 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,Z6244,Z1104,Z1104⟩,⟨(R Z2055 u56 56),Z6980,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7703,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z387,(R (R Z5376 u26 26) u90 90),Z387,Z387⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6488,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2295,(R Z7135 u28 28),Z2295,Z2295⟩,Z3451⟩,⟨⟨Z609,Z5661,Z609,Z609⟩,⟨(R u65 Z1692 65),Z6743,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7327,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨Z783,Z5996,Z783,Z783⟩,⟨Z1857,Z6851,Z1857,Z1857⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7508 u108 108),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,(R (R (R (R Z4796 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z247,Z5261,Z247,Z247⟩,⟨Z1127,(R Z6308 u80 80),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z7023 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7755 u28 28) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z5509,Z440,Z440⟩,⟨Z1487,(R (R Z6554 u28 28) u108 108),Z1487,Z1487⟩,⟨Z2347,Z7174,Z2347,Z2347⟩,Z3579⟩,⟨⟨(R Z650 u69 69),Z5725,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1736,Z6767,Z1736,Z1736⟩,⟨Z2599,(R Z7394 u108 108),Z2599,Z2599⟩,Z3833⟩,⟨⟨(R u20 Z877 20),Z6046,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6883,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u53 Z2838 53),Z7536,(R u53 Z2838 53),(R u53 Z2838 53)⟩,Z4883⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5327 u26 26) u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1165 71),Z6358,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,Z7055,Z2157,Z2157⟩,⟨Z3339,Z7788,Z3339,Z3339⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5539 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u63 Z1557 63),Z6664,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2423 u43 43),(R Z7211 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3661⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5776 u56 56) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1758,Z6793,Z1758,Z1758⟩,⟨(R u99 Z2651 99),(R (R Z7434 u28 28) u80 80),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3876⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6120,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1962,Z6900,Z1962,Z1962⟩,⟨(R u121 Z2954 121),(R Z7594 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4945 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4966,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z974 20),Z6138,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1972 u110 110),(R Z6913 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2959 121),Z7603,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5335 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z6370,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7068 u80 80),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3355,(R Z7804 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u107 Z523 107),Z5564,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1581,Z6680,Z1581,Z1581⟩,⟨(R u107 Z2434 107),(R Z7244 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3677⟩,⟨⟨(R u7 Z710 7),Z5826,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,Z6804,Z1763,Z1763⟩,⟨Z2661,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2661,Z2661⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u69 69),Z6200,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),Z6957,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7651 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5357 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6436 u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2257,(R Z7097 u28 28),Z2257,Z2257⟩,⟨Z3420,(R Z7851 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z574,(R (R Z5614 u56 56) u120 120),Z574,Z574⟩,⟨Z1641,Z6722,Z1641,Z1641⟩,⟨Z2488,(R Z7294 u80 80),Z2488,Z2488⟩,Z3733⟩,⟨⟨Z761,Z5964,Z761,Z761⟩,⟨Z1835,Z6837,Z1835,Z1835⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7488 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4779⟩⟩,⟨⟨⟨Z141,(R (R Z5202 u26 26) u90 90),Z141,Z141⟩,⟨Z1113,Z6264,Z1113,Z1113⟩,⟨Z2067,(R (R Z6997 u28 28) u108 108),Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z7724,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,(R Z6518 u108 108),Z1447,Z1447⟩,⟨Z2313,Z7146,Z2313,Z2313⟩,Z3472⟩,⟨⟨(R Z625 u5 5),(R (R Z5690 u56 56) u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6750,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2560,(R Z7357 u28 28),Z2560,Z2560⟩,Z3780⟩,⟨⟨(R u65 Z840 65),Z6020,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R Z6859 u108 108),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u62 (R u53 Z2780 53) 62),Z7517,(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩,(R (R Z4823 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5271,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u7 Z1137 7),(R Z6328 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z7032 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7762 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z464 u26 26),Z5515,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1498,Z6580,Z1498,Z1498⟩,⟨(R u62 Z2360 62),(R Z7184 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3596⟩,⟨⟨Z656,(R (R Z5735 u56 56) u120 120),Z656,Z656⟩,⟨Z1743,Z6774,Z1743,Z1743⟩,⟨Z2610,(R Z7406 u80 80),Z2610,Z2610⟩,Z3859⟩,⟨⟨(R Z913 u84 84),Z6068,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,Z6888,Z1928,Z1928⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7566,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4977,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),(R Z6154 u108 108),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,Z6923,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7624,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5341 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),Z6392,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z7077 u80 80),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3375,Z7810,Z3375,Z3375⟩⟩,⟨⟨Z546,Z5575,Z546,Z546⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6692 u108 108),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2454,Z7260,Z2454,Z2454⟩,Z3692⟩,⟨⟨(R u7 Z719 7),Z5841,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1797 99),Z6809,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u20 Z2670 20),(R Z7456 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5030,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z6220 u108 108),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),(R Z6961 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3106,(R Z7691 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5365 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z6452,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2261,Z7105,Z2261,Z2261⟩,Z3427⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5635 u56 56) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),Z6732,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z7303 u80 80) u108 108),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3741⟩,⟨⟨Z774,Z5976,Z774,Z774⟩,⟨(R u99 Z1845 99),(R Z6842 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u53 Z2722 53),(R Z7497 u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z4787 u26 26) u90 90)⟩⟩,⟨⟨⟨Z178,Z5227,Z178,Z178⟩,⟨Z1118,(R Z6280 u108 108),Z1118,Z1118⟩,⟨(R Z2077 u120 120),Z7003,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3206 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6532,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2320 u61 61),(R Z7159 u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3519⟩,⟨⟨Z632,(R (R Z5699 u56 56) u120 120),Z632,Z632⟩,⟨Z1713,(R Z6754 u28 28),Z1713,Z1713⟩,⟨Z2585,Z7368,Z2585,Z2585⟩,Z3792⟩,⟨⟨(R u65 Z849 65),Z6030,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1885 53),(R Z6870 u108 108),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u62 Z2792 62),(R Z7522 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4835 u56 56) u120 120)⟩⟩,⟨⟨⟨Z291,(R (R Z5289 u56 56) u120 120),Z291,Z291⟩,⟨(R u7 Z1145 7),(R (R Z6336 u80 80) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z7039,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R Z7768 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z477,Z5522,Z477,Z477⟩,⟨(R u126 Z1536 126),Z6596,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2367 62),(R Z7197 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3616⟩,⟨⟨(R Z675 u30 30),(R (R Z5750 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1750,(R Z6780 u80 80),Z1750,Z1750⟩,⟨Z2620,(R Z7412 u80 80),Z2620,Z2620⟩,Z3863⟩,⟨⟨Z917,Z6092,Z917,Z917⟩,⟨Z1945,Z6892,Z1945,Z1945⟩,⟨(R u57 Z2946 57),(R Z7584 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4994,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z6172,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1992 7),(R Z6933 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5346 u26 26) u90 90),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1206 u56 56),Z6406,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z7083,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3384,Z7834,Z3384,Z3384⟩⟩,⟨⟨Z551,(R (R Z5595 u56 56) u120 120),Z551,Z551⟩,⟨Z1606,Z6704,Z1606,Z1606⟩,⟨Z2461,Z7270,Z2461,Z2461⟩,Z3710⟩,⟨⟨(R u7 Z725 7),(R (R Z5860 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6816,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2680,(R (R Z7475 u80 80) u108 108),Z2680,Z2680⟩,Z4744⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5040,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z6234 u80 80),Z1082,Z1082⟩,⟨Z2052,(R Z6972 u28 28),Z2052,Z2052⟩,⟨(R Z3121 u108 108),(R Z7695 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5371 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z6476,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2266 u43 43),Z7126,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3443⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5655,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1659,Z6736,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7309,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3757⟩,⟨⟨Z779,Z5986,Z779,Z779⟩,⟨(R u99 Z1851 99),(R Z6846 u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u53 Z2731 53),Z7503,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z4792 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5251,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1124,(R Z6296 u80 80),Z1124,Z1124⟩,⟨(R Z2081 u120 120),Z7011,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7744 u28 28) u108 108),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5406 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,(R Z6548 u28 28),Z1481,Z1481⟩,⟨(R Z2342 u110 110),Z7166,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3572⟩,⟨⟨(R Z646 u69 69),Z5711,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1729,Z6762,Z1729,Z1729⟩,⟨Z2592,(R Z7388 u108 108),Z2592,Z2592⟩,Z3806⟩,⟨⟨(R u65 Z856 65),Z6040,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6876,Z1902,Z1902⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7529 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4856 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5296,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1158 71),(R Z6348 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z7051,Z2145,Z2145⟩,⟨Z3328,Z7782,Z3328,Z3328⟩⟩,⟨⟨(R Z487 u90 90),Z5534,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1547 u90 90),Z6628,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2405,Z7204,Z2405,Z2405⟩,Z3633⟩,⟨⟨Z695,Z5768,Z695,Z695⟩,⟨Z1755,(R Z6788 u80 80),Z1755,Z1755⟩,⟨Z2646,(R Z7421 u80 80),Z2646,Z2646⟩,Z3873⟩,⟨⟨(R u27 Z935 27),Z6108,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1954,(R Z6897 u108 108),Z1954,Z1954⟩,⟨(R u121 Z2951 121),(R Z7591 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4941 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u5 5),Z6184,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z6942 u80 80) u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z3046 121),(R Z7639 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5352 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6416,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2253,(R Z7091 u108 108),Z2253,Z2253⟩,⟨Z3390,Z7846,Z3390,Z3390⟩⟩,⟨⟨Z559,Z5601,Z559,Z559⟩,⟨(R (R Z1631 u28 28) u64 64),Z6713,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2475 u64 64),Z7285,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3726⟩,⟨⟨(R u71 Z748 71),Z5942,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z6825 u108 108),Z1831,Z1831⟩,⟨Z2694,(R Z7482 u80 80),Z2694,Z2694⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5197 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6248,Z1105,Z1105⟩,⟨(R Z2056 u56 56),Z6983,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7707,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6492,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2297,Z7137,Z2297,Z2297⟩,Z3452⟩,⟨⟨Z618,Z5665,Z618,Z618⟩,⟨(R u65 Z1694 65),(R Z6744 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z7328 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨Z784,Z6008,Z784,Z784⟩,⟨Z1860,(R Z6852 u108 108),Z1860,Z1860⟩,⟨(R (R u53 Z2741 53) u61 61),Z7510,(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,(R (R Z4797 u26 26) u90 90)⟩⟩,⟨⟨⟨Z267,Z5262,Z267,Z267⟩,⟨Z1128,(R (R Z6310 u28 28) u80 80),Z1128,Z1128⟩,⟨(R u57 Z2102 57),Z7026,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3302 126),(R Z7757 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z444,Z5510,Z444,Z444⟩,⟨Z1490,(R Z6560 u28 28),Z1490,Z1490⟩,⟨(R u62 Z2351 62),Z7176,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3589⟩,⟨⟨(R Z651 u69 69),Z5726,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1738,Z6768,Z1738,Z1738⟩,⟨Z2602,(R Z7398 u80 80),Z2602,Z2602⟩,Z3835⟩,⟨⟨Z897,Z6048,Z897,Z897⟩,⟨(R (R Z1922 u69 69) u117 117),Z6884,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u63 (R u53 Z2839 53) 63),(R Z7557 u108 108),(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩,(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5328 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z6360,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,Z7059,Z2159,Z2159⟩,⟨Z3341,Z7789,Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),Z5544,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u27 Z1558 27),Z6668,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u107 Z2428 107),(R Z7217 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3663⟩,⟨⟨(R Z703 u110 110),(R (R Z5780 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1759,Z6795,Z1759,Z1759⟩,⟨(R u99 Z2655 99),(R Z7439 u80 80),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3877⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6122,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1963,Z6903,Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z7595 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4946 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4968,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z976 20),Z6146,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1974 u110 110),Z6915,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2960 121),Z7607,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1175 71),Z6380,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7069 u80 80),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3359,Z7806,Z3359,Z3359⟩⟩,⟨⟨(R u107 Z526 107),Z5566,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1582,Z6682,Z1582,Z1582⟩,⟨(R u107 Z2438 107),(R Z7252 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3689⟩,⟨⟨(R u7 Z713 7),(R (R Z5829 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,Z6805,Z1764,Z1764⟩,⟨Z2666,(R (R Z7451 u28 28) u80 80),Z2666,Z2666⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5018 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6204,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),Z6958,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7656 u108 108),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z6440,Z1235,Z1235⟩,⟨Z2258,Z7098,Z2258,Z2258⟩,Z3422⟩,⟨⟨Z575,Z5615,Z575,Z575⟩,⟨Z1643,(R Z6727 u108 108),Z1643,Z1643⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7298 u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3735⟩,⟨⟨Z764,Z5968,Z764,Z764⟩,⟨Z1836,Z6838,Z1836,Z1836⟩,⟨(R (R Z2715 u84 84) u120 120),Z7490,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1114,Z6272,Z1114,Z1114⟩,⟨Z2069,(R Z6999 u28 28),Z2069,Z2069⟩,⟨(R u126 Z3201 126),(R Z7728 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5395 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,Z6524,Z1458,Z1458⟩,⟨(R Z2316 u61 61),Z7147,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3475⟩,⟨⟨Z628,Z5693,Z628,Z628⟩,⟨(R u65 Z1703 65),Z6751,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R (R Z7358 u28 28) u108 108),Z2576,Z2576⟩,Z3782⟩,⟨⟨(R u65 Z843 65),Z6022,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z6860,Z1876,Z1876⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7518 u108 108),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z4828⟩⟩,⟨⟨⟨Z287,Z5272,Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z6330 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7033 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,(R (R Z7764 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z467,Z5516,Z467,Z467⟩,⟨Z1499,Z6584,Z1499,Z1499⟩,⟨(R u62 Z2362 62),Z7185,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3613⟩,⟨⟨Z657,(R (R Z5740 u56 56) u120 120),Z657,Z657⟩,⟨Z1744,(R Z6775 u108 108),Z1744,Z1744⟩,⟨Z2611,(R (R Z7407 u80 80) u108 108),Z2611,Z2611⟩,Z3860⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6080,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z6889,Z1931,Z1931⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7568 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4983,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),Z6162,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1981 7),Z6924,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z7628 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5342 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1193 20),Z6394,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 Z2228 107),(R (R Z7078 u80 80) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3376,(R Z7813 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z547,(R (R Z5578 u56 56) u120 120),Z547,Z547⟩,⟨(R Z1603 u127 127),(R Z6694 u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2455,(R Z7261 u108 108),Z2455,Z2455⟩,Z3696⟩,⟨⟨(R u7 Z720 7),(R (R Z5844 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6810,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2674,(R (R Z7457 u80 80) u108 108),Z2674,Z2674⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5033 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z6224,Z1076,Z1076⟩,⟨Z2030,Z6962,Z2030,Z2030⟩,⟨Z3115,(R Z7692 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5366 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6456 u28 28),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2262,(R Z7114 u108 108),Z2262,Z2262⟩,Z3430⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5636,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),(R Z6733 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7305 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3750⟩,⟨⟨Z775,Z5978,Z775,Z775⟩,⟨(R u99 Z1847 99),(R Z6843 u28 28),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u53 Z2723 53),Z7499,(R u53 Z2723 53),(R u53 Z2723 53)⟩,(R (R Z4788 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z5232 u56 56) u120 120),Z185,Z185⟩,⟨Z1119,Z6284,Z1119,Z1119⟩,⟨Z2078,Z7004,Z2078,Z2078⟩,⟨(R u126 Z3208 126),(R Z7739 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5401 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6534 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,(R Z7163 u108 108),Z2334,Z2334⟩,Z3521⟩,⟨⟨Z635,(R (R Z5705 u56 56) u120 120),Z635,Z635⟩,⟨Z1723,Z6755,Z1723,Z1723⟩,⟨Z2586,Z7372,Z2586,Z2586⟩,Z3801⟩,⟨⟨(R u65 Z851 65),Z6032,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1888 53),Z6872,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u126 Z2815 126),(R Z7526 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4838⟩⟩,⟨⟨⟨Z292,Z5290,Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z6338 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7771,Z3323,Z3323⟩⟩,⟨⟨Z479,Z5524,Z479,Z479⟩,⟨(R u126 Z1541 126),Z6600,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2368 62),(R (R Z7198 u80 80) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3618⟩,⟨⟨(R Z677 u30 30),Z5761,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1752,(R Z6782 u80 80),Z1752,Z1752⟩,⟨(R Z2635 u59 59),(R (R Z7413 u28 28) u80 80),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3864⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z6094,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1949,Z6893,Z1949,Z1949⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7586,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,(R (R Z4938 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4999 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,(R Z6176 u80 80),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6937 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7634,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R (R Z5347 u26 26) u90 90),Z334,Z334⟩,⟨Z1210,Z6408,Z1210,Z1210⟩,⟨(R u107 Z2234 107),Z7084,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩,⟨⟨Z553,Z5596,Z553,Z553⟩,⟨Z1614,Z6708,Z1614,Z1614⟩,⟨Z2463,Z7281,Z2463,Z2463⟩,Z3712⟩,⟨⟨(R u71 Z742 71),(R (R Z5866 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z6817,Z1818,Z1818⟩,⟨(R u20 Z2681 20),(R (R Z7479 u80 80) u108 108),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5044 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z6236 u80 80),Z1088,Z1088⟩,⟨(R Z2053 u56 56),Z6973,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3123 u108 108),(R Z7696 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5374 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z6480 u108 108),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R Z2267 u43 43),(R Z7132 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3445⟩,⟨⟨Z599,Z5657,Z599,Z599⟩,⟨(R u1 Z1666 1),Z6737,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7316 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3759⟩,⟨⟨Z780,Z5988,Z780,Z780⟩,⟨(R u99 Z1854 99),(R Z6847 u28 28),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u53 Z2735 53),Z7504,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4793 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z5256,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1125,(R Z6300 u80 80),Z1125,Z1125⟩,⟨(R Z2082 u120 120),(R Z7012 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7746 u28 28),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,(R Z6550 u28 28),Z1484,Z1484⟩,⟨(R Z2344 u110 110),(R Z7169 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3574⟩,⟨⟨(R Z647 u69 69),(R (R Z5714 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1734,Z6765,Z1734,Z1734⟩,⟨Z2596,Z7389,Z2596,Z2596⟩,Z3823⟩,⟨⟨Z859,(R Z6042 u80 80),Z859,Z859⟩,⟨(R Z1919 u69 69),(R Z6879 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2825,Z7534,Z2825,Z2825⟩,Z4862⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5300 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1161 71),Z6352,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,(R Z7053 u80 80),Z2147,Z2147⟩,⟨Z3333,(R Z7783 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z488,Z5535,Z488,Z488⟩,⟨Z1553,Z6656,Z1553,Z1553⟩,⟨(R u63 Z2409 63),(R Z7205 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3635⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5771 u56 56) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1756,(R (R Z6789 u80 80) u108 108),Z1756,Z1756⟩,⟨(R u99 Z2647 99),(R Z7422 u80 80),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3874⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z6112 u80 80),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1957,Z6898,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z7592 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4942 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5009 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z6188,Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z6949 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7641,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5353 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6420,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2254,Z7094,Z2254,Z2254⟩,⟨Z3412,Z7847,Z3412,Z3412⟩⟩,⟨⟨Z561,(R (R Z5605 u56 56) u120 120),Z561,Z561⟩,⟨Z1633,Z6714,Z1633,Z1633⟩,⟨(R Z2477 u64 64),(R Z7288 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3727⟩,⟨⟨(R u71 Z749 71),Z5950,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,(R Z6829 u28 28),Z1832,Z1832⟩,⟨Z2695,(R (R Z7484 u80 80) u108 108),Z2695,Z2695⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5198 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z6252,Z1108,Z1108⟩,⟨Z2057,(R Z6988 u108 108),Z2057,Z2057⟩,⟨(R u126 Z3195 126),(R Z7708 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5380 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u90 90) u91 91),Z6500,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2304,Z7140,Z2304,Z2304⟩,Z3469⟩,⟨⟨(R Z620 u5 5),Z5666,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u65 Z1695 65),Z6746,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7330,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨Z811,Z6012,Z811,Z811⟩,⟨Z1863,Z6854,Z1863,Z1863⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7512 u28 28),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,Z4813⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5265 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1129,(R (R Z6312 u28 28) u80 80),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7027 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3303 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z453,Z5511,Z453,Z453⟩,⟨Z1495,(R Z6562 u28 28),Z1495,Z1495⟩,⟨(R u62 Z2354 62),Z7177,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3591⟩,⟨⟨Z652,(R (R Z5729 u56 56) u120 120),Z652,Z652⟩,⟨Z1739,(R Z6769 u28 28),Z1739,Z1739⟩,⟨Z2605,(R Z7400 u80 80),Z2605,Z2605⟩,Z3837⟩,⟨⟨Z909,Z6052,Z909,Z909⟩,⟨(R (R Z1923 u69 69) u117 117),Z6885,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u63 (R u53 Z2840 53) 63),Z7558,(R u63 (R u53 Z2840 53) 63),(R u63 (R u53 Z2840 53) 63)⟩,(R (R Z4895 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5330 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z6362 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,Z7063,Z2161,Z2161⟩,⟨Z3351,(R Z7791 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z5548 u56 56) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6672,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2429,Z7222,Z2429,Z2429⟩,Z3665⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5786 u56 56) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1760,(R Z6796 u28 28),Z1760,Z1760⟩,⟨(R u99 Z2656 99),(R (R Z7440 u80 80) u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3878⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6124,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1966,Z6904,Z1966,Z1966⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4947 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32354 ok32354)
