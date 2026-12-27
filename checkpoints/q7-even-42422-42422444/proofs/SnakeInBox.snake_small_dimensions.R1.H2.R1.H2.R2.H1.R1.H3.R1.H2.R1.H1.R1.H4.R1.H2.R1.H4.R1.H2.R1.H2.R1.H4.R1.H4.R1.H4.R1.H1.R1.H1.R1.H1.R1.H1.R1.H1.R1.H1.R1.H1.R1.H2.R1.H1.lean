import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14477 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 141300197744825) (lf 1108019663920054450) (lf 101166076723236)) (node (lf 117108525670547) (lf 1712209) (lf 3178785) (lf 1044936280431722544)) (node (lf 1335331) (lf 141302345490593) (lf 123155772080156) (lf 1335331)) (node (lf 11879702699) (lf 136355080093924) (lf 139653681234026) (lf 11879702699))) (node (node (lf 9664798852) (lf 6778626117) (lf 136905775325369) (lf 122058139828318)) (node (lf 10671595675) (lf 12544308438262509879364) (lf 3490125) (lf 10671595675)) (node (lf 94569074278532) (lf 15504007331) (lf 123156845821996) (lf 94569074278532)) (node (lf 97318457409680) (lf 1071986469458690218) (lf 125358016593996) (lf 97318457409680))) (node (node (lf 918828892453707908) (lf 1486230763086635074) (lf 17181868268) (lf 101165137297428)) (node (lf 86321998758028) (lf 14967005387) (lf 3457383) (lf 86321998758028)) (node (lf 162734700625956) (lf 61029942616103) (lf 116560715481146) (lf 162734700625956)) (node (lf 16644571321) (lf 15906480301) (lf 136354743648356) (lf 16644571321))) (node (node (lf 11879456905) (lf 114362968260748) (lf 17249067257) (lf 127555698081896)) (node (lf 6509830173) (lf 12913288357932668928030) (lf 3219847) (lf 6509830173)) (node (lf 26941055082509) (lf 9076870068535266394310) (lf 126458065109076) (lf 26941055082509)) (node (lf 106115691405487) (lf 1007715) (lf 891794099207192596) (lf 106115691405487)))) (node (node (node (lf 1335443) (lf 869299194036617376) (lf 2040053) (lf 101166210940966)) (node (lf 116558232961156) (lf 123159329751244) (lf 3440941) (lf 1071965575314260038)) (node (lf 12013838499) (lf 1153045214564909264) (lf 139648446742556) (lf 12013838499)) (node (lf 11745452199) (lf 16644907236) (lf 112162668904506) (lf 11745452199))) (node (node (lf 1155085) (lf 1630279) (lf 9445854497302812360920) (lf 891817188951375934)) (node (lf 12550660251) (lf 134154915848402) (lf 3473749) (lf 12550660251)) (node (lf 125355869642884) (lf 107598678076773038304280644) (lf 139649520484396) (lf 125355869642884)) (node (lf 1466419) (lf 1941613) (lf 9150639015030982262860) (lf 1466419))) (node (node (lf 1695889) (lf 129206375243971) (lf 1720444884831944766) (lf 891813891221798932)) (node (lf 10805829787) (lf 14899888330) (lf 3482023) (lf 10805829787)) (node (lf 129204227498147) (lf 13208364209916567142438) (lf 139650460008506) (lf 129204227498147)) (node (lf 11585104751532957843482) (lf 140203773485287) (lf 134705744666728) (lf 11585104751532957843482))) (node (node (lf 14027202705) (lf 1695823) (lf 17249018049) (lf 828759099465662500)) (node (lf 106113677910173) (lf 140202833862863) (lf 3441021) (lf 106113677910173)) (node (lf 95119232770189) (lf 9076870068535266164902) (lf 139652204838996) (lf 95119232770189)) (node (lf 140200686117023) (lf 679987) (lf 91269532549158) (lf 140200686117023)))) (node (node (node (lf 1089541) (lf 1153027619828400288) (lf 16712130791) (lf 101166882029616)) (node (lf 1237138) (lf 123159329734800) (lf 3391803) (lf 130856380727406)) (node (lf 15235080355) (lf 7181475939) (lf 8486457122796149047324) (lf 15235080355)) (node (lf 16040452263) (lf 109412288176133265261609002) (lf 123158187999296) (lf 16040452263))) (node (node (lf 112710479126669) (lf 15436726471) (lf 1007723) (lf 127552476479556)) (node (lf 10478164982626875818004) (lf 22952001618) (lf 3490135) (lf 10478164982626875818004)) (node (lf 126455515504802) (lf 130307497681061) (lf 8412670155297269645356) (lf 126455515504802)) (node (lf 12550824083) (lf 7315693645) (lf 9150611997831264501844) (lf 12550824083))) (node (node (lf 113261375897744) (lf 15772246211) (lf 141304358756543) (lf 1044916484390289428)) (node (lf 10671579287) (lf 6510321749) (lf 3375481) (lf 10671579287)) (node (lf 1053937981860438178) (lf 135805726957799) (lf 123158993305676) (lf 1053937981860438178)) (node (lf 104466155454618) (lf 140203773485231) (lf 16443441336) (lf 104466155454618))) (node (node (lf 14161191059) (lf 14966989007) (lf 3514795) (lf 855785095410728998)) (node (lf 123705863938193) (lf 1144037465621381278) (lf 3383707) (lf 123705863938193)) (node (lf 130303739076749) (lf 7047274597) (lf 139653010145376) (lf 130303739076749)) (node (lf 1144019871287591070) (lf 2007251) (lf 14496743560) (lf 1144019871287591070)))) (node (node (node (lf 10000375941) (lf 14161633475) (lf 206716307144808) (lf 108864000294982)) (node (lf 2293792) (lf 14295916739) (lf 3547567) (lf 2293792)) (node (lf 1351717) (lf 15369789635) (lf 102266124582956) (lf 1351717)) (node (lf 106114751783085) (lf 130307900137643) (lf 116561923440716) (lf 106114751783085))) (node (node (lf 774704907479523460) (lf 7047094343) (lf 1711434936395595868) (lf 1071984263790706792)) (node (lf 88521223348365) (lf 136354476007636) (lf 3514795) (lf 88521223348365)) (node (lf 7046750245) (lf 1099005867797004452) (lf 128654404042796) (lf 7046750245)) (node (lf 20804255782) (lf 15906726093) (lf 125359358771296) (lf 20804255782))) (node (node (lf 10805715085) (lf 130306155323595) (lf 1153061708850118878) (lf 101166076837924)) (node (lf 14966579351) (lf 6241820701) (lf 3473785) (lf 14966579351)) (node (lf 1417261) (lf 128108608413863) (lf 136353133035596) (lf 1417261)) (node (lf 4362592315) (lf 1144045712696983726) (lf 101164466110476) (lf 4362592315))) (node (node (lf 12013756563) (lf 16040714443) (lf 3211535) (lf 1044936279760633894)) (node (lf 1008894837821505680) (lf 1585320401323032608) (lf 102265050841116) (lf 1008894837821505680)) (node (lf 1062944631225090188) (lf 8121032805) (lf 139653278580836) (lf 1062944631225090188)) (node (lf 175926223028256) (lf 2023603) (lf 891800696276959264) (lf 175926223028256))))) (node (node (node (node (lf 1204357) (lf 106115691323553) (lf 991349) (lf 1044925282631090212)) (node (lf 117108525670533) (lf 6510223437) (lf 3457321) (lf 891817192172601406)) (node (lf 2617548835) (lf 141302345441489) (lf 125354795368476) (lf 2617548835)) (node (lf 11879702695) (lf 136355080093924) (lf 2031736) (lf 11879702695))) (node (node (lf 9664798852) (lf 6778691653) (lf 141303956185305) (lf 127555697967208)) (node (lf 102814874558611) (lf 12544308438262509879316) (lf 3375445) (lf 102814874558611)) (node (lf 125355869642914) (lf 15772442819) (lf 125355869110316) (lf 125355869642914)) (node (lf 864788446912544912) (lf 1071986469458493610) (lf 9150611993433217990732) (lf 864788446912544912))) (node (node (lf 1216014783430770704) (lf 13893214411) (lf 2089087) (lf 118757323341844)) (node (lf 87971467526284) (lf 14967005339) (lf 3359083) (lf 87971467526284)) (node (lf 1400875) (lf 57731273252903) (lf 123157785346106) (lf 1400875)) (node (lf 16644571321) (lf 1067481769849749676) (lf 136354877866086) (lf 16644571321))) (node (node (lf 14026940553) (lf 1062963875027697804) (lf 17249067233) (lf 1044936279357980704)) (node (lf 53330676293661) (lf 15101321423) (lf 3375485) (lf 53330676293661)) (node (lf 11068532857727317475340) (lf 9076870068535266394278) (lf 128657088397396) (lf 11068532857727317475340)) (node (lf 106115691405471) (lf 1007699) (lf 936830095480979476) (lf 106115691405471)))) (node (node (node (lf 1597587) (lf 1153027620231119024) (lf 2007269) (lf 1044926382142717990)) (node (lf 116558702747780) (lf 1008921229322190992) (lf 3359031) (lf 118761215950928)) (node (lf 15235063971) (lf 1153045214564909216) (lf 105563585773596) (lf 15235063971)) (node (lf 12819226795) (lf 1925227) (lf 125356808634426) (lf 12819226795))) (node (node (lf 42334217805837) (lf 843847) (lf 9445854497302812360888) (lf 1044939576282251326)) (node (lf 12550627475) (lf 134154714497172) (lf 3490133) (lf 12550627475)) (node (lf 1368103) (lf 107598678076773038304280612) (lf 8412634126500250615852) (lf 1368103)) (node (lf 483379) (lf 7315742821) (lf 136353133035596) (lf 483379))) (node (node (lf 1433759) (lf 15772262603) (lf 14093884496544365527102) (lf 936849887495585812)) (node (lf 10805829783) (lf 14899888282) (lf 3359091) (lf 10805829783)) (node (lf 129205167038635) (lf 131407277777123) (lf 116561118134336) (lf 129205167038635)) (node (lf 105015911276699) (lf 131407411994831) (lf 936825696562053132) (lf 105015911276699))) (node (node (lf 10134659219) (lf 7449731147) (lf 17248821441) (lf 855785095276511268)) (node (lf 123705863954589) (lf 140202833862815) (lf 3473789) (lf 123705863954589)) (node (lf 130303739125901) (lf 9076870067985174806694) (lf 125359358771296) (lf 130303739125901)) (node (lf 140200551866543) (lf 13651140117477859147826) (lf 12349259912) (lf 140200551866543)))) (node (node (node (lf 9463472261) (lf 13624729795) (lf 17114783975) (lf 1044931879700856880)) (node (lf 1294487) (lf 1728595) (lf 3375425) (lf 1044957171689521246)) (node (lf 12013887651) (lf 7181492323) (lf 116558702215196) (lf 12013887651)) (node (lf 16040583343) (lf 109412288167125515646877738) (lf 9371981922920320254016) (lf 16040583343))) (node (node (lf 112711552868493) (lf 126457663250626) (lf 1007675) (lf 936857583271673926)) (node (lf 88521223397525) (lf 22951903302) (lf 3162463) (lf 88521223397525)) (node (lf 15436406946) (lf 130307766132901) (lf 8412724198492798189612) (lf 15436406946)) (node (lf 102266595197074) (lf 7315693613) (lf 9150639019429028773972) (lf 102266595197074))) (node (node (lf 2214731789) (lf 1053955576194228418) (lf 140204310388927) (lf 7674737328758622568468)) (node (lf 12819095707) (lf 6510321741) (lf 3408249) (lf 12819095707)) (node (lf 1053944579064430763) (lf 131407277777095) (lf 125358016593996) (lf 1053944579064430763)) (node (lf 104466155389082) (lf 140203773452495) (lf 134705745166440) (lf 104466155389082))) (node (node (lf 10403111059) (lf 16040730831) (lf 3547567) (lf 101166210383910)) (node (lf 123708011454621) (lf 53332689952801) (lf 3408255) (lf 123708011454621)) (node (lf 792728653582860428) (lf 8121032807) (lf 128658162139236) (lf 792728653582860428)) (node (lf 1144019321196232862) (lf 2007219) (lf 127553416265832) (lf 1144019321196232862)))) (node (node (node (lf 11074117765) (lf 15235375299) (lf 25233924212) (lf 111063023550538)) (node (lf 18790744084) (lf 14295916691) (lf 3457353) (lf 18790744084)) (node (lf 6778363941) (lf 15369789603) (lf 105564659515436) (lf 6778363941)) (node (lf 106114751766673) (lf 131407411962059) (lf 9150539935839179931724) (lf 106114751766673))) (node (node (lf 918820095555379332) (lf 7047094341) (lf 2105589) (lf 828752500785184780)) (node (lf 720662262378037388) (lf 16644776148) (lf 3391845) (lf 720662262378037388)) (node (lf 7046832167) (lf 1099008066820260004) (lf 139649520484396) (lf 7046832167)) (node (lf 1573049) (lf 15906726061) (lf 136354475212896) (lf 1573049))) (node (node (lf 11879456909) (lf 130305886871693) (lf 1153061708850118846) (lf 101166211055654)) (node (lf 14966841503) (lf 6241755165) (lf 3506553) (lf 14966841503)) (node (lf 26941055131685) (lf 131407143526599) (lf 139651667968076) (lf 26941055131685)) (node (lf 69823350956091) (lf 1076488969238724782) (lf 1044912088491556876) (lf 69823350956091))) (node (node (lf 14161240211) (lf 14966972615) (lf 3490073) (lf 1071957877524906022)) (node (lf 1008911880453079196) (lf 123710025179345) (lf 105563585773596) (lf 1008911880453079196)) (node (lf 1062946280693858444) (lf 860261) (lf 1884262) (lf 1062946280693858444)) (node (lf 175926222913568) (lf 1859795) (lf 1044923083607834656) (lf 175926222913568))))) (node (node (node (node (lf 1335429) (lf 141300197744817) (lf 958565) (lf 1071946880395362340)) (node (lf 85771907383428) (lf 123709085573325) (lf 3195179) (lf 1044939579503476798)) (node (lf 11208532131) (lf 123709622460577) (lf 1277980) (lf 11208532131)) (node (lf 12819243183) (lf 15638249700) (lf 2080894) (lf 12819243183))) (node (node (lf 1122436) (lf 55531042086981) (lf 141303956185273) (lf 130854232850542)) (node (lf 10537361555) (lf 102762974726246480931749908) (lf 3391829) (lf 10537361555)) (node (lf 1026915284114751620) (lf 15772442787) (lf 1409068) (lf 1026915284114751620)) (node (lf 105564995960976) (lf 1062978719843958954) (lf 126457528238156) (lf 105564995960976))) (node (node (lf 1302673) (lf 129206509478091) (lf 1720444884832075870) (lf 828750302298767380)) (node (lf 4228128799) (lf 14966939803) (lf 3391851) (lf 4228128799)) (node (lf 58827831877675) (lf 61029808136231) (lf 128655343566906) (lf 58827831877675)) (node (lf 11585104751532957909034) (lf 1957999) (lf 9372063010803357253738) (lf 11585104751532957909034))) (node (node (lf 11879587985) (lf 129756131049612) (lf 17249067201) (lf 828753601907441700)) (node (lf 6510092321) (lf 17114603743) (lf 3391869) (lf 6510092321)) (node (lf 97318390292621) (lf 8781695141208057757862) (lf 1736788) (lf 97318390292621)) (node (lf 140200686117051) (lf 811091) (lf 1044916486538067988) (lf 140200686117051)))) (node (node (node (lf 1597603) (lf 1153027620231119008) (lf 2007253) (lf 1071947979906990118)) (node (lf 10604437650) (lf 114912791199888) (lf 3522871) (lf 1044949475108126800)) (node (lf 11476983971) (lf 1153045214564843680) (lf 8486421093999130017820) (lf 11476983971)) (node (lf 16040452267) (lf 61030076604459) (lf 9371981919621785370682) (lf 16040452267))) (node (node (lf 9887652997286160605188) (lf 13826056386) (lf 9445854497302812229816) (lf 108860778528836)) (node (lf 837756402579759250) (lf 134154915848340) (lf 3539285) (lf 837756402579759250)) (node (lf 843815) (lf 107598678076773038304034852) (lf 8633995055385167888428) (lf 843815)) (node (lf 417811) (lf 7315742797) (lf 123159530176596) (lf 417811))) (node (node (lf 1695903) (lf 13893198019) (lf 141304358953183) (lf 891794094777991188)) (node (lf 12819112095) (lf 14899822746) (lf 3391859) (lf 12819112095)) (node (lf 102816082649251) (lf 128108608643271) (lf 1572928) (lf 102816082649251)) (node (lf 105015911211163) (lf 131407411994799) (lf 134702523645972) (lf 105015911211163))) (node (node (lf 10403094675) (lf 14027448523) (lf 1157564758855778496) (lf 1044936279626416164)) (node (lf 123708011454623) (lf 17114587343) (lf 3506557) (lf 123708011454623)) (node (lf 130304007577765) (lf 1908841) (lf 128657893703776) (lf 130304007577765)) (node (lf 140200551866527) (lf 2023669) (lf 10067443780) (lf 140200551866527)))) (node (node (node (lf 10000343173) (lf 14161600707) (lf 2039929) (lf 104465953783870)) (node (lf 18790744084) (lf 696403) (lf 3440961) (lf 1071984267011932264)) (node (lf 15235113123) (lf 15504023779) (lf 123155772080156) (lf 15235113123)) (node (lf 1450033) (lf 131407546245323) (lf 136352327729216) (lf 1450033))) (node (node (lf 112710479093893) (lf 5436399685) (lf 1007725) (lf 1044943974328762438)) (node (lf 88521223397517) (lf 136904298930389) (lf 3440993) (lf 88521223397517)) (node (lf 15436464295) (lf 1099008067021611234) (lf 8634103141776224976940) (lf 15436464295)) (node (lf 170428463464486) (lf 7315497005) (lf 136353669906516) (lf 170428463464486))) (node (node (lf 5436088337) (lf 59928820162629) (lf 140204310257855) (lf 8560181044298291658772)) (node (lf 14966579355) (lf 6510321693) (lf 3424633) (lf 14966579355)) (node (lf 1053944578930204834) (lf 135805324288199) (lf 126457528238156) (lf 1053944578930204834)) (node (lf 102816283967642) (lf 140203773452463) (lf 738667313829806092) (lf 102816283967642))) (node (node (lf 12013723795) (lf 13893198023) (lf 3383707) (lf 891813892429758502)) (node (lf 123708011454609) (lf 1585320401457348688) (lf 3506559) (lf 123708011454609)) (node (lf 1062946280693907620) (lf 860263) (lf 1867876) (lf 1062946280693907620)) (node (lf 1581121) (lf 2023651) (lf 101165808287776) (lf 1581121)))) (node (node (node (lf 11074183301) (lf 55531042021443) (lf 141303956299993) (lf 114361558433872)) (node (lf 1269787) (lf 1728707) (lf 3244363) (lf 1269787)) (node (lf 125905692565667) (lf 15772475619) (lf 112161729380396) (lf 125905692565667)) (node (lf 864788446912544912) (lf 131407411765419) (lf 123158993305676) (lf 864788446912544912))) (node (node (lf 918828891648401540) (lf 180326886932550) (lf 2105581) (lf 828755799320117260)) (node (lf 87971467575444) (lf 16644833497) (lf 3457381) (lf 87971467575444)) (node (lf 7046832165) (lf 1099008067021611172) (lf 105565599039546) (lf 7046832165)) (node (lf 16644571321) (lf 15906676941) (lf 126459138850916) (lf 16644571321))) (node (node (lf 14026940557) (lf 130306155323533) (lf 1153061708849987774) (lf 101166882144304)) (node (lf 1318945) (lf 1826911) (lf 3539321) (lf 1318945)) (node (lf 26941055131661) (lf 127008828350631) (lf 123159530176596) (lf 26941055131661)) (node (lf 8523358271) (lf 1144045712696787118) (lf 101165002981396) (lf 8523358271))) (node (node (lf 1220629) (lf 16040714439) (lf 3522841) (lf 828759099868315690)) (node (lf 1008911880453079184) (lf 123710025179297) (lf 112160655638556) (lf 1008911880453079184)) (node (lf 7449468967) (lf 991337) (lf 1917034) (lf 7449468967)) (node (lf 106115691389105) (lf 1859763) (lf 747687707224096804) (lf 106115691389105))))) (node (node (node (node (lf 1597573) (lf 141300197630113) (lf 958549) (lf 792724803009511462)) (node (lf 116558702747794) (lf 123709085556881) (lf 3391789) (lf 1044943977549987910)) (node (lf 11476967587) (lf 141302345375905) (lf 136349911810076) (lf 11476967587)) (node (lf 16040468655) (lf 16644907238) (lf 8486367067296275890234) (lf 16040468655))) (node (node (lf 1179785) (lf 55531042021381) (lf 136904835801273) (lf 104462732001342)) (node (lf 12550643867) (lf 119311307530389) (lf 3424597) (lf 12550643867)) (node (lf 125355399856260) (lf 1876069) (lf 136350985551916) (lf 125355399856260)) (node (lf 105564995944592) (lf 1071985919098699946) (lf 128656551526476) (lf 105564995944592))) (node (node (lf 1433745) (lf 13758980291) (lf 1720444884832075838) (lf 101165002424340)) (node (lf 6375612447) (lf 14161633435) (lf 3457387) (lf 6375612447)) (node (lf 10994736874783114616866) (lf 13208364209916567371846) (lf 1523770) (lf 10994736874783114616866)) (node (lf 11585104751532957909018) (lf 69826438324327) (lf 139654620758136) (lf 11585104751532957909018))) (node (node (lf 14027071633) (lf 129756332400780) (lf 17249018081) (lf 828755800930730020)) (node (lf 87046201075363972919820304) (lf 15101321375) (lf 3416479) (lf 87046201075363972919820304)) (node (lf 130304007577771) (lf 9076843046387410583718) (lf 136353669906516) (lf 130304007577771)) (node (lf 140200686117039) (lf 811059) (lf 90170020921380) (lf 140200686117039)))) (node (node (node (lf 106663500726404) (lf 1153027620231053472) (lf 17114800375) (lf 101166479376426)) (node (lf 10604437650) (lf 123159329751184) (lf 3359035) (lf 127557845844072)) (node (lf 12013854883) (lf 6913040483) (lf 112160655638556) (lf 12013854883)) (node (lf 12819226791) (lf 109412288176133265261609034) (lf 136351925076026) (lf 12819226791))) (node (node (lf 95118293082253) (lf 15436669122) (lf 1040507) (lf 114358336749636)) (node (lf 1286173) (lf 188022797254726) (lf 3359063) (lf 1286173)) (node (lf 11678310562) (lf 128108474425509) (lf 112161729380396) (lf 11678310562)) (node (lf 12550824099) (lf 7315742765) (lf 125358553464916) (lf 12550824099))) (node (node (lf 1695919) (lf 15772278987) (lf 141304358887647) (lf 936830091722784788)) (node (lf 14966595743) (lf 14094516378) (lf 3252619) (lf 14966595743)) (node (lf 837765199746654370) (lf 128108608643239) (lf 116561923440716) (lf 837765199746654370)) (node (lf 104466155454634) (lf 140203773485263) (lf 114359276576848) (lf 104466155454634))) (node (node (lf 12013707411) (lf 14027448519) (lf 3227907) (lf 828759099599880230)) (node (lf 106113677893777) (lf 17114587295) (lf 3359103) (lf 106113677893777)) (node (lf 130304007577741) (lf 66527500755045) (lf 1835104) (lf 130304007577741)) (node (lf 864796144299262110) (lf 2007267) (lf 114359276732496) (lf 864796144299262110)))) (node (node (node (lf 11074084997) (lf 15235342531) (lf 206716307144808) (lf 12349145156)) (node (lf 2293780) (lf 1745107) (lf 3522881) (lf 2293780)) (node (lf 8338730055520019054755) (lf 15772459235) (lf 9371981903129110954012) (lf 8338730055520019054755)) (node (lf 4362477613) (lf 131407546245291) (lf 8486457149184428113996) (lf 4362477613))) (node (node (lf 112711552966797) (lf 7047012421) (lf 1007709) (lf 1044949471886901328)) (node (lf 86322065875085) (lf 15034163412) (lf 3490145) (lf 86322065875085)) (node (lf 3288653861) (lf 9003074085041039229092) (lf 125355869110316) (lf 3288653861)) (node (lf 20804255794) (lf 15906726117) (lf 139652204838996) (lf 20804255794))) (node (node (lf 9731940489) (lf 100344827939109294114947140) (lf 140203773386943) (lf 8560226080294565445652)) (node (lf 12819095703) (lf 6241820749) (lf 3449251) (lf 12819095703)) (node (lf 1053944579064422562) (lf 135805324288167) (lf 1671244) (lf 1053944579064422562)) (node (lf 1564735) (lf 1144045712696983758) (lf 747674513084563468) (lf 1564735))) (node (node (lf 14161207443) (lf 14966972619) (lf 3195149) (lf 936849888703545382)) (node (lf 864779649745649808) (lf 1585320401457348640) (lf 94568469331996) (lf 864779649745649808)) (node (lf 1062946280693907596) (lf 8121032805) (lf 136354743648356) (lf 1062946280693907596)) (node (lf 175926223028272) (lf 2023635) (lf 87970057584672) (lf 175926223028272)))) (node (node (node (lf 738671712145571973) (lf 5704884293) (lf 136905775456473) (lf 14497022088)) (node (lf 102815008792731) (lf 1728659) (lf 3457357) (lf 102815008792731)) (node (lf 125905692565637) (lf 15504007363) (lf 116559775957036) (lf 125905692565637)) (node (lf 105564995961004) (lf 1071986469458690250) (lf 8634103159368411021388) (lf 105564995961004))) (node (node (lf 918828892453732493) (lf 1663051) (lf 2007277) (lf 828759097855049740)) (node (lf 87971467575436) (lf 136354476007636) (lf 3506533) (lf 87971467575436)) (node (lf 162734700544036) (lf 61029942616135) (lf 112162668904506) (lf 162734700544036)) (node (lf 2031801) (lf 15906676909) (lf 128658162139236) (lf 2031801))) (node (node (lf 10805715081) (lf 129756332400842) (lf 1153061708313116862) (lf 14497022102)) (node (lf 4362346525) (lf 8523620447) (lf 3187075) (lf 4362346525)) (node (lf 24741897609229) (lf 135805726941383) (lf 125358553464916) (lf 24741897609229)) (node (lf 8523341883) (lf 1144045712428351662) (lf 81372987818004) (lf 8523341883))) (node (node (lf 5704491029) (lf 16040845519) (lf 3391773) (lf 855785096081817648)) (node (lf 1008911880453062800) (lf 123710025113761) (lf 116558702215196) (lf 1008911880453062800)) (node (lf 7449600047) (lf 136904835916005) (lf 136355146301546) (lf 7449600047)) (node (lf 106115691389089) (lf 1728691) (lf 792723703497883684) (lf 106115691389089))))))
set_option maxRecDepth 524288 in
private def p14477 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xca23dfc0bf017a006401e47bd849609923ddc3c1006e05da3dcc41108d210aa31ec2d900fe1dea0b0c1610c791ede08d832c8f6b0b7416647b38f160bda3d8c3b904c91ebe1e2845e8f5b12ac15047ab85ae135a267c40303be133a3d4c31106551e9e04480c08f4b0a5c167434b869610023d1c43309311e860db841b0223044426e476f8ede0a82089c113022a100221dc43b035e1e7e200811503a9059600c805b02ca00f23cec0650f370334028479980ca1e5e06780508f2b09f41184793820e053a3c8c0cd030a080c0f744ef89de13423c7c1bb08591e3600e80888f1712dc21c4789831601423c3c3b9074109d6231845881a30344039808e842709d4109478581a607340c581ee8f07073436541a782de016c01e419f834e011c0cf4781806e030a3bfc5830efb0de42ba477b852a0a8a27ac2f7096e13d23bcc4690881022e03680ac810f022c00180868eef062c0f8477585c6094a3b9c2970551084e10982328ee3017401e476f895610e23b6c4a509760ca41f282a08ed70a5c15541c983b607223b4c0a701810e4e26584c707251d9e16e82ca8ecb0c5c1cf476381e608323b0c24b05911d7e05382ca8ebb102c390475b81060aaa3acc31b0632003a3abc29705911d561fb82c8892b12540fc475381e203ac028475185020374186474f82960e8226bc4d708351d3622a81d08e970c441c9448583160734242474980b201423a3c00302411d1618e839e8e87061c3a0c27307b51cfe1e082648e7b06140d0473b80da032405980ac8deb0edc37a407b815a01ec16447398342013c1464737808a068239ac06903411c7e192871e86bf09c4178435b86b60d7c20040bb802602ea0d1c1850345085e10b82150801081e10384408e67018401341a580d20692398c00901091cbe1dc83a48e5b000c011419d830e0672395c04b01ed1c4e0c280db0e25137e06d84de8e53023c005822c89e309fc278472784f608ca26fc19309bd1c9613d82308deb0c5c1d246eb84f608b2278c45709e11a76023804503dd05c60b884408403080422044f183260f7a276c1ef03261162275c3b9088113a622b819303e1139e1dd81768943128421c4475885e11d2272c42f0dd5133e217869c899310cc37a44b9803a04821c9c43107250e462188390871f10c41c742a5880e0a92151c407054511162178444838b10cc0e241c9886607220e3c433038d0a8620382a0888f10bc223444b885e112a196c40506590ca6202832886571014195449989ce1392243c4e7090d11fe273847e8003133c00044978932125a23ec49908f912de25c84b6896312e425844ab897212aa250c4b90941131e26484c689831324260449f8992127a24dc4c9093512f626484bc87d713c41f544c389e2130a21cc4ed087113962728438899713ac21c446f89d210e21f5c4cb07d500062378000889310bc22446c588121b1235bc0670d6d0cde205833688531024214433588160cd219ec40b06790ce620583388677102c19d42ad881a0ab2154c40d05510aae20682aa88571024215442d881210b235cc2130d711c8e23184408e430ef4220471f8646003a38ec46d08811c6e23586a08e330f0412f471780ce0a3a38ac2fd019e0bc200bc0170d65008613d836a8027004c010471380d209c40284711830a07ca387c05d01851c3603280f88e17060c02847098092013c0d0470780920692382c04500960682266c4e7099a0faa381c305051d1c0606c808e88f3041c0bb404388f2010a37fc1bf04191bf602586fc83f7065c0fd449189ce124237ec0450349125626a84948df7060c09744198832135e21c84d309ce1392241c4c9090501ae035809089ab135c26a44a589ce129237cc0f3041d112616f84488def0dbc35346f58356077c0e346e180b21b82277c4f109de1b52371c27300a1121606981f2828f051c02186e309091bce06b80928de30054012448f89e2123a377c067060a03f2376c04d03e5138600a84b288ef138423b46ab87d610e435584ca8dd7100c23ac4750da91ba607982108dcf09b402846e181721b82372c18f025d1b8e270847880af07cc0c282108043015c010408d80d60232262c4f30253139c26241238246001409446e1803200e236fc69b082d138e003800d024111d62778475091b138c21c447380c20682088c4730919043e087811108011b7620684408db70b5407082f68da71b4c24746d9809e0bc236bc10b001d124e0db8493091713c424546d5885e1122253c4d7094d11ee207845a88e311c423d46d389e21342257c4f1095d1b460e881d3035e0542367c03101e202fa366c0ef006202fa365c18b029d1b260c481508d8f0ee4125825e896b0bd4148c4d509ae12d2144c28900920a42362c46108551b0e203829505411b060e881d5020e1afe0c581508d7b119422046bb8092013407c4355869a0d54200410b8212042c20046b984ea08b226fc27f00a112ce02f802281ff137c25940fb81fe011407d46b785fe1ad6138828e8d6701840114307860e1102358c46b08811abe137822c8d5b0fc422046ab89e2138a354c10d029d1a9e201841906561a9626984bb89ce12ea351c3f10d430f04220469f880610bc1b3836b06da0f1434ec419088e1a6e268869989e213ba20dc40308350a6e14c829b001d1a5e21981ab03b2071220bc403082d) (ReplayFast.packedGroup 6 0x21742964425842e08ca211c225097d023605e80bf0032022201ac6db0ade15f40538035011a1d74230882f084a0dfc21183d70b0a20f4348408d806a10e4053808d104e0484445808d104e00d423480a702420234178804f009209dc36887bf059e07fc1fb82b7085910e620584610882218416e85250a7210c41688407014e10e43d984ab01ba02f403e881a90c3029c0aa82cc887310c421c444788361a6c223407780ee024240fc403103d10a615b842890bf029c42f42a3854621843d9488b8eee0ffc441c883059d1dde0ea877703a110ee00280090875221e053887e90bf0ffc14f86bf000a10ea417c3bd10bd00d62c1808d006a20bc29c88870a9e222c2be488d8ac6222e21884d68a9f0b4c168854e910f023401a856d086215742a882d7105e14e426b487f83ca21fa0f8c1f10da1171621784310b8921f613b82528b3b0b5c2ce4827814e209c166487b85a6166243ac28105ba0bd23c5c3150671127e10f82830542095c24f84a8896b12d420d46db811a159221dc08910f903060cb81f6806b1d741de80a70db61e2c22881d107fe0ff40d882cf087600d43e980c08f17029c36d8121077a0bc4138824304bd053608b814d00a1173e1168364811b21d444384610eba0a242078297025e029c17782ab10f602342b785390aae15f42a682d308620a0c2e7878a911309dc13c821a910f21d414b812f014e0bb417782ab059e0204041843b04a6003435f81a907f221ec40681d70f42160a442c4310831220e13b82f090fb21f40e880cd017922060d781d08147028c35f41af835e06c4007480d8da2074c023880d01fa02fa43fc1d107f221ea43ec0bd0182016407e487b88ca079436881d3089b063422d443b814e1d74123844d0876003a43cc46503ca1172154c2bd055121de15e82ac90eb0a5c09780a710330b3c13b812105e114e640c853890e703bc107485f866a217c19e436786ce0d8c13e822c8243012c06d86d08217042c0904871818202f440682430e91218603e80dd0179209e40888170db70ef443045a785be1b6a29cc5a7076a14e210dc46104351bde41384650ded21be2df83b30a7102c616a80b090db00d413346bf83aa1afc0e8486b8806135a434c28305e91066201841890cf0ff40e744fd89fa154416d850089fb0b4c16a84fc90cb154c16d850290c70a5c00e82aa8f5b0ecc24c44bf8f861eb425f483b844a1dba21cc3af08712056112876c8047001c01141559022055413c88148def07944044347815207b416583f708b90c3e18786f686270c4c1e383468f1703943c544b1896e12c4255829505be20ea430c0a705960fec1ff86c10675217e1fe86c08edf101c3b7459f814e167a3d3c0310f4d086e20784588083006c02042198432086a42ec3ab10b920661d783ad0a39205e40b8819101a029c3d3459f8d5a0b2a296c59f07660ec4296459f8a6a0ed42cf485d875e0eb4295485b814e0dac42cc3f70595205e004800b102d215e02e803a90ab0a7c05582ca90a709b4129480990121172428c41106d512560ec8494909f1184411436986d20cf2426c18102ad212e005800701112126204846708811d2e1d5874a908f0774223484588c61f12421c46508b1210625584be904f0794413483f86fe0c541b047ed86fe1fb21b0c41106c120f61e3857a90770a84157823505e920e60038126906f0fb42204835833605ea413c465104d1de6204877889df13bc20d434784560d1a419c4490b01125624a841a9063047c19d482f8806101c2b3482d81920142415c42f083120a62698416831310141c940b181c602c2086c10d0312055a413c45f08ba104c3ff4825808e01140ab80090159208e207845c872710c41d58392904315ec1e3858487270c441c9481f885e135a2a2c433086215123e3c42f086216021b7c36f0f8d05d61dd81748f3b06143ce481d83ba1b52274c0db09d1206e168877a8ecb0edc3b2442988c210a223dc46108f51aa60c486a8901b203440c803c82ab094c00682190ebe055240cc005000e205e0a8804f04a5205621e845908be0fdc0e682ca9027029c1664811814e203e16583ff03a92036023804902a20034129480b84fe0634028480987f2073a403c0f3061904be05387f8820b0414097480583ca116a401c183026920060048003024d1ffe13c818d073a0f6a3fec46308b91fee3fd85bf0762169a3fdc3ad075616823fcc29705951fde06a808a8dbf0c8400744458dbe1112364c10d0d910f6602f802681af035c0f843d787ae013c1ec4175829605d23fac027004a0124003822c8f8f0c3c3e384168fe71dac15d47f1816a00ea3c5c78b05f11fbe19a83fb05551fb618a833486070c0c220462f89de105a214c40f0851184e11c861287d7105c1f584d08c2708dc317432b86220eac195460b8c26182a1b4c389070e0c5419d436586d20fd41b247eb839606ca3f4c24b073d1f9e1e0803704cd1f9611a86168d8b103c36247b787661eda3f1c2d10f651f8611a86308fbf0efc2204613826e184a3eec0a701791f6e0f2820e8fb309f411947d7809a012407e410f821e04ba10dc21b08011f5605b808a8fa7007419d47d181ea0a1c18647cf84f20e6c10d82528f9b08fc16647cb8ea60c323e4c09d038d1f1e26984bb06511f1620984588f830ec43e047c386220ca23e0c22106ee)) (q (ReplayFast.packedGroup 6 0x219a2b9c3bb0e9d15b601b873e81470eac051456388d6201a2acc3bd067514d61dc87bc88c3118429a454f880a1eb229cc19b03320142263c463098d14d620784590326208a27ac41307aa116a279c74308bd13a603386e289cb03d426544cd830e1e62265c1e903ce0142263c2e50619131607182d505ed130e0178834894f0c6419a44a181e6030a24fc2d310d5127606180bf00da1e320e4c09d03910f8e14c82aa84af0a0c168849f04ae0f8c25041618cfa0584333449381b607420e4c1430391123616882f88603029418044878302054a23ac0090e8d1136201882a8317062c0ab42a9852e0aa2225c18f026110ee128876488730a7c052843910fa0b3a21cc2cb014a003a21bc0a105950f1e1e38600885b08e430c43c7878e1842145c2710515108e169828305f10f1e09b860887270b742224263806e098a149c2930c210e4603680be863f00bc05f4301853e0b2a149c13b0c110a1e20187aa84d70c5c1dd814b074209ac053880f09d2074a135c3170776052c1d081f1014e203c26f81d284b70eec35841f1805e066c0bb41af853a094a090c259088100d601a8121081a07c41ff875b014e06ba0fcc3110f81048601a81f9024200d2120c0a7059d07e60008297014e1afc00681f882430004053812f03a20754367812105c61e220fcc12f0eea0b3a0fbc0a703a106be1ff81af059d028e188838e806b0004051846b006a0fcc22083ff01e607e41e141558112030a051c035014610540aa40358146029c01a81d103aa075c0a18585083612342be40eb83ba07da051c0a301d60fcc12081f187861104000846b08c60ffc053875f059e0b9c171830104a602fc0f88007008e00f2120c3f307fe00040aa80f308d611040fcc0a70a720b3a0d6c0a7011905560d883ff0002029c3af82e7011e06f404682fd0cbd03ae0aa81b1035a029c07541e185ca1d7a0d6c00108ce21241fc83ff014e1d7c167825b017e0bf43c74189890e058a051c035014610b40aa85b50b8a06b42d4829505ae06220d6c0a703aa1b240a186bf022a00340e881d70b6a00043d982dd05c6094c167829307ee171c22583c5078e170c2d5836305ae0db421140a3806a028a090c09f024103ae00080f30119028e05180a703a207840f18001014e1b3c028824305c6204a051c0a30002029c3bb80eb011906262d9883b0b51055600083c3109105360f5844d039d0406143828500a100d60008463014e0b940e883471026167c0f581550d9e10ec0284001829a09ac01a814d0ae6000408083ff031104061c9814d006a1b6c01a83910871000608081f907260004080c101072610e40a680350a4606b412082d30aa505360a683ff0312053421b83ff014e1e943af82cf05de10e40d481ad101a075c3d041ad87f20fcc0d64189814e0622151c31f0dbd0536151856d029a0a8c0f68520829b0534151c39308720a8c05381d103aa029c01a87c3028611d4168856488eb075c23a448d89a6134409486990e961b5411f87b488eb110c21784050932132c27284f3098e0b7441987cd0e95000600080a70f4a07440ea877707e2048406682cd0f6602fc12d871c8727029c0e8840d052e04bc3d284550f3d089e1d58226854704042c08439020216dc16880a703aa050c2018431075611bc1c984a7047e0b3c409829305ba0a8a21cc0010b0510de08081f987fe1e92080c10103f209ae01a85b883f307e408080350b5e0b441358535072310c4201839084d707e401a81010b5e0b4413543918f86135a135c5bf0483100c21883af09ad07e60808035000217020f6c3ab02360de41134101910e04042d68295029a15b418883ab0862101420d84d709a60b5c26681ed0aa1053600085ba820300d43e18101029a0b442be8431080a135a0a6c00102020b44202857f052a10c4188876f0d5608940d4814d0ab107b60d4814c820307b421b854f014e05341ff875f05de06c4080808d0062019c0fc826683db00d43e180010b6a1014446414d814e10ec05186c103aa074435f86c903da001408a87a70299089e20b86a50f5108764398050835b029c249418990fe1e92051c0090145040607e808c800315bc0008439006a1e9414b85790db61312000c691000210e401a80a70f4a0fec1ff829703a20754364814303c6075c204846908820ea4053840507861b343c4824310260b7426f827b08ea21441688563107a112a000c4390b020c441d587c7080a029c3d2829307fe0a5c0ea86bf0ad2050c08082d10ede062424686ab044a087411384c3035a0e44000826b093a0902262c69108721e941ff8297053e029c35f800503a207840f181d703aa023404480dd10e2204c16e84f50da9112e1c884c508951f0e43783af075614da1c8c31107211e7e3cf86be8d2310e434887a48f67029c40b82cc8f4b029c40c875e8db70b442d741af848e06ba348c29710bd14e612d80be8873221c21c452d80be030a21cc439081e1024053852d09270a5c167875b048e06bc249452d88c2103c15b878e897f118423d827f1045124e21d86bf03aa074400280090316044c0f68051052e1e9a21dc2ed04860b320fcc43b0362023406e81a907fe0ea43af82dd05de03f402386d103ae07e420387e283f3152c24981f8887710ec35f42a5854a21043e144ab814e1e9221cc03508c210241e18440885b) (q (ReplayFast.packedGroup 6 0xb9434881af059921ae3aa827490d301ec16648678ac616343744861809a1b343e5485f87821af242ec413080e0fa2414c3c10ef11f863f0882890af0f0401b8178900f05740f486370a72201a420c3850d8920f618e83c9074d20ee0a588670ee11f4e05384ab04a22202278c7d30555073627881cd0d4913c61dc824b0ede0e8c18e84f090231d841b983fb0c211b6e13f82f08c23092c3b786db0599167e2ca8611001d0e6e17283fb07ea0b241cd82748733204c2cf8399102120d620782b510330b9440c827585ca09d2419c3b7088116a62d4887890630f243e2430b85ca118c185482f87761102374c46b0dd108260df820890570eec1d0482788160efc3584823881a1c8a3cfc0370f3d1a0e1d8868287d70a541f547ad8c720fec3b0431f81de0c7a31bc4cb02b918d631b87ad0c691fbe06c86f3109d07661de87ee82230764088463b8efe174a0adc15b0c7507ce0f7884303e5206e23184f48b2b0a7c14e800e8b1f16540ec858e8a0f0c5c28387c29033118c3fe830b0f9a0c2240bc045008e0b940f7845e82930eec1928149074120360a584e680f3034c0e580788fe30114026828e8d371b1c43a87608d2b106c34d88468cf3046c29443458d2a0d1433c449388b6124c22e47db80d20a3a1fec4650fb50d8e1fc83fd06c514be1d983b10a5d0dae395836a8e8b0f243a2458b819a0f821d6c3ad0aad16261d5844c8acf16241d8858a8a0f0f343a2407f8a0e01fc2b3450185a21402133c0130d92099a3e7c7cf05911f8e0ed84ee8ecf02743b3444983be1122190c31d06411f861d887e28f9b019c3e647d189d620323d6c2390fc110e60048438806b0c9c01a47a787de1e9a396c46b0e591c5613d8714880f118c3d6403b817200ea12bc40704ad135e20384d6854b0eac1524439800610e21a3c2ef068d1dce23587d08daf01643f84481803a1b5a170c773010d0816102844081ff0b8407f84808f4f0fd41fe87a6902b063c09a468385a60894341480f83b21fda406c6a100010d261ba8348900f03bc108415d88ca0572258c2d109610d2611583488fef06ac0db47e987821b723f1c2d710291f7e20587de8f9b09cc3b24265877a091c13247c98f92014417783e88f930bb41e788428d53046c2ba432187921d141d383bb0d51055e18e832102ad1f1e1da873e8f870e941cf818d07bd05760ae845c8f8307940ae88788e070edc38147bd85a621a23dac0a703e51ece14b824b02d31c4c1554151862e1dbc1de87030a6a041c00d816902a11eb620982e907a611620aec465041a082c249845a805300a40ae81608e57085c11644ed808e1caa237c41308b90f86276845c865311bc1f083288f570eec3bc47a98032215a01dc059003200ea3d3c217045d10de17384368c730ee43f441258012000c092460d8776052c0bc45fd8c7217f430647a583ca12fa3d0c3e10d4d025620b809508e2136a3cfc3c102f51e6e005800701091e662b2807f0a091e5e13b87968f1f10f4105476388d61d8a3c4c3bf06751dde0ef81ab0f411dd60a281c485430a5411282d705411dc61dd814b07491dbe125872e82a300e4023805d0d8e05423b6c05d0071098e1e082628ecb064c3cd474f851a1c6c1474703862e0cea371c06704e61c0a2c6c0690b19182e1ca84408b1b061c37141138226055a10ac21505550186030805086a3085c357434b86a20d2a2c3c58703b21632303c1dd0b0d174615c85d08c0b188c30481390c010a4e14986228bff1b2409d45fd8272181203cc079015904ee30585fd027617fc2fec60b027a04e4303413b827617f22cbc2d905b6165a369c41b0da61a5a3a6c00d001606ca3a5c431075a0b6c24c40ab801e02ac44041d584860b8c16441b1829606c405581d48e8f0efc4184743829605d40bc805b00751bbe18d811d0ab104be3b987e70ada09b401b83bf081604bc05380bf019e1bbc35e87148e7f0b5424c40a3847e028a10ec53904391cb6079830a8e3b0c741e483a08e270b3c3fb82c88d071db441444cd831e043a19bc3bf066d03e602f80f8892709fc26643738496204a088c373025a044420b41b581aa124a096c12d0369182e305860281cf0bcc073467184361c4c23d466f80361dc20e2c1df035607120e7c3bb0296074c0e783fd058a0e9219ec3bd067901c603680710595164e34183430ce1161e2c981df0b0d0f5e1eb83db04fe1172332c18d02ad17061378230826f17043368681026e19e22e0c5c1027a04e433745c18cd204ec33243e988ca132c22e42b387d20aca1b8c5c106e115de08d85768b830dcc1bc85bc86e317041b885c28def011c14646df8226053a36dc0d3039a01ea365c1130d951b3e20a83888d9b0114026828c838f06ac0e340d981b2024a364c063004d03f602f80cb01f91b0e18a837f066d1b0606580bc8d57024c04880450e5916fe1db85be8d4b092c167469185ca0b2a343c191026919f616c886a8ccf0ee43bc461184a20b222c0c581083501ce4408073001d0d161a283410d0d171e0e883f308820ee41e086d08b8b032403386e682a70324056411582a6053c08a839e8b7f0c5c1d04349825a0d222dcc84f037916de03e876a8b6b0fe41fb80a70e9a1d7a2d9c1ab0f9116be16984988b530fdc37b82c8836b06ac0da42af852a0aba2c0c4d3094a1b0a2bfc5730296) (ReplayFast.packedGroup 6 0x6fc10542198e9a086232ec46308b21d0418646358a8a106207ec3fb01fa0aaa13bc2770ed518be36680ac8a83119436e4495876a11321d6c1bf0bd500fe205870300d600fc1df86bd0afa0df420b84d90982150418a8788807f155c381803f0afa0eb42be8431093e15ba01fc03f00d60df420a81bf0ec61ba40eb86070ac60b7431784950b0915062c283130af5125607984c70c0e222a21ac525076a155a1b4c7a30a8100fe01f83bf082a0da201fc03f08060df420b84d3086a13f420c84310e0615f221ac4350ade141429287c70aad00fe31a846b0fbe105424a803f0e6606fc29285050aae00ac2ec44958c6a11ac2058415037e197435884950f1d1976013805f042109de3cd82768c6b1c0c035462d849618e43e1835b84e6097a1a5c2dd0ea1098e1a5835b0a1d06960d282c704c516f62008117053509c6139827108bd16961e883cf00a113d623281e709e904b609685a5076216f2075c29706da03aa227c24b0d4a0b341fd844f0c7118a61858629103118ae0f480ac8c4f1194025804d03d2223a0d1c1a308bd183623083da874b09e422c439f874a0e7c1e88792872f0e5c31345018a020064306428185021b1a314c3f70e761a42313c6cb08b51846172839b10e2184405d453b85ba0f143d64365882e134c2a7853a821b04341b2461d886e01420c6c7a703190c0e18182fb04b20b222d8c62b0c4e08dc31445a381a203643fc459b8b36168c2d8414f87721cbc0a7839e8b47087c11185a28b370884111859a874f0c8c1d3461991060b2a2d0c52f0a6e0ed42d04247848e0b3a30bc17302f60eec08942bf87121dfc15f44478e121f6a15fc2bf0d1d00c6018828e868709f442143418996111a0c6c6b903190cfe19f834106861a2219fc675067e19ea0c6c795074d053e0c6814e8c271bec372820e8a1f143c31a460780d21ce22dbc61d0c4608ec30b442d885a188a2d5c6190fca187227fc7250f2a086a276c2830b55131602786ec88471aec38b43af8422083438881850e6d0e1e041876a8653002c05642b98a120b642b4429187621132114c4230522106a0fdc4170373134c26a84bb0651051623184fe825f134c20185050e96155a058c4c50ece02c2075c41301bf165c200409985ca211204ac431075d01ae2be806b06fa105c2a684db08e2141406f809880df037c073406b8a9a03ac035837d082e137424b81450a4a01bc0fd406b8a9a01ac04a840b077e1c8c1be841709a212bc245869909da161418a881d0d2a0b741e281dd101e0acc2a381b9045204ac42d406b81d6105415c806a81d704bc2a68415038202541be841709ba125c26886990b6e067c2928145032e0304075868103ae16141c3881b0cba034436845b788160efc391858509da077418a8747004a185424ac6f30bd504be2a6809506fa105c26e8497086215bc072849503f6151c292812f075a16742ab40958aea02542db83ab0862159433e8504812b0df42db854d012a14120d6c439035916de1be841503820e2428a866082f305e4426817a8a5b009c00986f10a5903f604180810eb102ee1fb87fc812b037c2db809480d710540e0865f0c3e034403580fd0175144627e841889db1444423858481bb13b43a4406f81ba01ba2cec2d30831145604980d100d61b021d7c3af0e7d142e025886081cf142c072851480ab0154073459787f2165a21cc00b08710ca6202832884af087c12b4599886a1e82014c195005114061dd874281cf031c073436b87ee0daa13bc50104a6013404582768b2f0ffc2ce869086cb19941b2458b87a618da159c2b3036d0e462c587fc811b03cc1c884a080df029c3ee808d001201bc35f43a3808a0e8a289c2e5080e118c42283d50f951446410857c8197024c37980cb04191436209881889e714442cb850c888f13cc107438d84e209cc0f94363888e166416d8512836b0ffc1fc810f06c5051e1c68146815302a430382cd07fe06d2303c0a9059d161e30385868a23165c28845ad81da0b9a1b6c3f506d91676172859c828b15f4292854d028a151a2cec0790ff9157602e81768a1f184c316823b0c6510b6216861c89ff028417283e0894f102c1de86b0888f0b6416b850e828b0514369436d87f60b943e78274867b1f643938458866b0eb42be40c38036007406142e385c613fc16a855c83b7151c2c281db0a9907661b683bd03b20cf4040833485a30b4443d85ac85a30b442ce42e785ce0c3219ac36d094e102c19a83fb07ea111a286c2d70a1916be1d885ae84ef1fe413b8500874703a405087be822b04541d14501852e1c4a240c40d052e1002178c2f101aa0b3a223c48105550b8e16c8500849b0b8c16481d50ac60934127885283b7076c223448f806e02fa0e3c1df0d32123c36a82dd038e02743fc43cd88d61be21e5c3cb079a014244cc89908bd226e024804d01ed226606681ee82d70ff40b580bf112f027c29c480b81de03a440580a703a505ae0f2816f02d60ff405a81d2912b119407780e903fe12fc27a80508e7b1cf4106489385861d5a249c4650406124a448c0f305ca131c12c8756911f0bac1ed845e911b06fc3b1488b837e1ba2255c24b0955221e3a6872a86d70fec1ff836a8e1f1f2c3a9870f00a1220617285a8807f016c01f487f85ca0e6243ac44107e221c6172876090df1a842758034835f)))) (q (q (ReplayFast.packedGroup 6 0x3ac23283470b521b1c29a84eb05da01741f983ed029a01420e2c3b305c615a411181fa829f0b8c07584170832136c21984b70a86092c36385350d361db41fd8005029d02ae05580eb013a15f40f681c50a5107b623584eb07da0b9443c41c587660ae422440ab813a03ac2be8611057215242198364813b027405580eb078214140e2840d0d62162416a856e838b105c04e84d3075610bc20281c505c612620e2c0ab01d60f0410e86b0813b02742be40ab8a4a02740f6857c813b02ac075824b013a0fec3b881c50a8d027620b84d10d32134c24886a50ec2027416e84c90daa11140eb83c50afe151a055c1f501d602ac18e81f9052e0892055c0eb049607d41dc841709a21a64221862d07f60c8c192876105ba1b540eb82250f661ec4155801901550896171841709a610bc2a78524843b10540df80870f3217320fac0eb03ea0c7410e4221852e07e210ec3b90d620fc40fcc6390ec20f141c941c5882e134c24884cf038a0f140a1878683eb03ac1dc84430d620fbc31640eb864e03aa0e3c1f5092903ae2ab877d018204641d8841709a612ec110832c818300fc060857481bf103414b836d01bd03062ab837905220304221836309fa1034075821c81830a4416d822506f2015403583630a12105c0ee84d109ba071c24b84f9018207e427b429187620de411081fa844b015411282db09f5089602a806b07620de402a849503f6106408d82250866146c2a581f90a79087616d83b100aa00fc20a838104420dbc279851705ca1fe40de80d10cc107d60e78574839b1fdc2a3412d876e04b20ccc40d09d5057623585ac826f0734408412f88c6205a096c04f0a0d03fe17082ac80c30ca44294055825e00fc1be812d00c205740f281370f2210540cc81fd0336115c22981e9015e110c0fa84cb0b1a162c13483830d26198c34680c705e603fc02a413782ba04bc0cc845300c20df40968465082a04dc1e981bf100d0666097815d03ce07a4030803f06fa04b42328415033210e4047821d03360a443e282ed09950a460fe82e8843b04bc1be812d02ba07940f3806108ca04dc20987c505da132c261831f005e10fc1618616826f057440a8415007e0e0c0df813683330eec26186bd07da1f220aec061025e0df40968465082a197c0cc815d05221194162846f07a60bbc10e42c587b60f5c13c827f0ea905760308415025e0df409684650cbe066c0ae85a501d21bfa0aec3bb08ca20dc22d406180c200fc097837d025a119420a83a305d60f0c2a0844102ba115c1cb82c482bb11941e1844107da10540df815c85d700fc097837d025a018420a83c907a20da40df82ea872f06fc4334369882a0f44232865f034203bc37f42eb902a0e0c1b48473026d018601f812f08ca105403083c30a8211041f68275058b06fc2e84061825e119401f837d025a0e8c20a829103ce07940df82eb08aa0bb43e480ef0422018402d80bf05860b141b48745107a10fc1cb4369870619ea175c291025e11943798415037e00fc1be883105d30e0c3304291882a04bc01f837d08ca116c22f8413070606fc06c866083732164421412d825a14740dc82910a8a073c28841b9852204bc1f5812d0a3a11941dd81cf09fa100c20b84d303721b741b441b9880613f426982eb0d0613f42a8822503710a4601f812f07d604b423281e5029615f421884fd0ff61062096c51d052204b42a2827705d10bae3d1853e85d30d8c0e78418825b1054097851d039e04b41f58465007e0eec0ba83c906c60e0c17441cf8762155a096c12f07d60a4401f812d0ff6151420c827706c504b620a81cf03ae11941dd817501320d8c20b84d1091610541c1812d05d310642e48440825b04b42b341cf88ca117c17482eb0a72197a0a5c14b039e20221f5c51d007e0fac2d084fd0a4a112608d849487d704bc224803f0b421474292811b07d60d8c24a4449882a00fc1c1851d0a4a046c0df866c87d7103407542d188060faa148c881025d0816126861c83f314043b5412f825e16120bac40d04b504be01f84150efe1474097857d0aae105c26984bb03f104be2ab82d107760a4428e812f0a4210340ba82050892052c41d81d30afe09e444b417582ea112620b84d10d3215bc224854685230b4428e841709a612ec2ab851f081a096c0fc857c825f04bc2ab84fd0521148e2ab85218ade1a0c2b2412f8a42103412d857d025e105a290c3630522155a28fc7e10ac9147601f8574892b166420c43b58aaa08942b042d186fa161401f851f05a214742ab83b5082e134c297842f0b3a10bc2908777092a150a290c4fd0a9d147628e803f0a3e0ed4297842f0b3a148224ac2970746029c30c43b58af2154c2178495076a16742b544958a660b4c34442d18a3e00fc16885790ad2156c341857085a300fc28f82d10cfa0b4429b84950aa5147e28f803f082a148c33c81bf071219b2291c51f007e15e228fc51f082a14ac291803f082a14c408d81bf0d9e19b2298c40d0cc9148e20a85230a5706fc3b186e903ae13bc16e86070ac5148e01f85230a5e1a0228fc03f082e134c25d851f0a561edc2b282250aad14ae2a983b5089a154c16b855e8a3f14ac297844d0a3e0b5c28e452b8a6214ac16b86898b421132340c44d09ee0b6c28e467d8a5e1132332c66507521ac233dc8150c091996432844c8cbf) (q (ReplayFast.packedGroup 6 0xedc18b83c509de0e8421d82dd0286041c00786d310aa151a040c2970aea0a0401a80970a9a106c26984d109221a6424580810b0a20740ee82dd0ebe1fe42d98546810309344078546806f105401b80b10772020403685410fd2046a040c585012a02c420a80b7052e0204110875b0e3d02c601b82810ae9025609f8037812a05042c2812b0282025407e8559006e12ac089409582a202541de840d0d6205da04ac76b0afa14142b7807d06fa1034201841709a6136c23f8095096e149437781f70162153442f85a70b0905de0a8806a828310340368720827f025c2ba412b86fa105c26c84c1090615f41de803701fa156408c8177062615ec271813f028204ac0ca81970a9a11ac08b83cd106e075c34f4177806e14941be841709a612442be80010eea151a036c46500d600942ba806d02a102de2c181d9004a15d2036c46500d600940f885748033006403680b7010903e606680f881b3034406c8176823715d408d8123033e15340cb81c30cd10b463a9829b85ca09d40c987fc851703bc074805084cb04d4209810e8497119440241a5887a1cf40cc41818b261a120bcc2ff051505de03b82ca80771b8438c803a825b1824013812d00920114116800b011e196a096c12d0cee19d411a8672825b018c3044113849604b2040c0a5053e1a9201bc29b0f02123c036803705a20a6c3c0848f00da00dc0bc879f03020a6c247878100da099404081770816029c0d2811284cb0fd43c4829b04c90b460bc885685370a6c1df840b060e1f9a14dc1770fae1c5c3f341778ada1f9c136817701e61c5a0bbc17704cb00dc3c0848f00da05e6132829a82ef1e7c0bb848f006e07e4053817882ef0efc205820681031c0c040829a8253053409140338c220b941e0846307e20fb4165827508ba034c0c98129020200cc41284c700ca05da15fc3890c750ae60028730856315dc29342ad86fe1e2c154c7ed077e138c082c31506fe10441b38105009e0644116883e8537047c08e800e81cf0cbc40040e188d2083a037c0e701c201bc2c8429186fe0cda140c03500d509fe2fb82370bf1052e232814a83e30454125856d03e10936231887e825b1bd409687928493221c11640a986a61e52018c24b02a202a42b68030848f021c32240cf819a033c4274217842e0cf2122c2fd02a60b2a10ec72b06a20872121c04f0e0d089e40a868708f50896392879508b1008613f8020843b09ec186421581c612320fdc60d043505e61df870302f107160e2820c83f30efc18d811d067507de1fd8747053507d610985c104bd07c61de83170e06092c1cf41d5862e18e20e6c4050b5d0716386820a8383053430b4197832e149208dc11b0a4906ae3cd8214833310f41084081849215b2018c535010200c4363414989da16ea09bc54708661062094c1d500a1009601a8097064e0de420a81c100d60e2401286c90c4500961dc886d004a16da054c13707f602a208ac3b9022a1ab409b4115814e113a075c3010b3d00d61bb803481470fdc12640818772013c1228115077209141ad405780ae083201ac0eb006a103404083c10d62028a08bc22d0d5e09ec2b14081882a028c2358035012e1034075886f01020522051c415055200d2040c03501d6025c2a08891006a03ac04b840d08ca21bc0e281cd01460fdc3ad83f507f2066407780e9082a0aac04080b303560464094865f090e1c2c08b8247001d04a613882430173098405c82aa814711940cc841709a604a420a845b078a21dc14b80b30afa028c16741ed8f2e0e920e2c1cd082a07120e6c035081a025c075841708ca21bc0eb84d1091607320e7c2ed07a61f120e2c4650dfd00d620a8035064e06fc15f413784960902054c24b0c720dcc05486da824f092c05082cc806b03ac01a8097026e0b94093413788d60ee443a412781e611ac2b1877310ba0a141a0403581d61054193803508d60e2435081bf0ba500d604b80f308d6105409b8035024d04de04b846b01d610541dc84eb0d5a052409b83f303ed052623580f3024f06fc1d740eb864e01540758119024e05242a083bb0357089c2be4175801a20e2093c055024e052408c81cf0d4e0f9c1f280970232105c26984bb065615f426884af091605d42c282df056105d62b88777036e150c0eb814e8293148c093c055064e025c07980c3024e041c08c80eb039e105c187822709a615f425d83bb04b605d40a4832d03e20fc41da8437079505c6079830a829f0e1c3e9414d82e2127206ac0d50a1503ae0918054813b141416c8564812f0ddc04b8417013a03ac035850509b612dc308854d0ade0b54071828105f102ae0a1871c813b025c03580eb0b0a105c26886990a9a211c29d881c812f0ddc04e841709b611c43b5807d012d027605584310756053c0a6809d035622042b441ab813a02ac0a681ab05b20eac44241ab910214220a6c0ab029a0eac218814f85c610620a6c14d08d603ac055831107560e2c20b84d305ca04a43b9885d0c4e21a411f8243071e132c3d7414d8156027418884310ad215240d582d081570274055814d081a03ac1e0814e829b05342be414b83ca052a0a6c1c508ca053417180eb0ade105c26d84b709d60fc434d41c5813a1612055c0eb0156103404e857d0772053e35e8584829b027407586110b0902ae292809d015615f41d9814f038a) (ReplayFast.packedGroup 6 0xb940138765032609e40f7881301ed009e0668023004a0074172827507ee0fd416486910f0a009c02780f700d200cc41587bb02e605d4129403385ca007410d811a804f0b9413a83f70d220074231803300a1009600e802504861e72012c06505ca118c3fe845f07ee061c1648279004d008e00e82e508c6008c03287df033a068a011c01d05ca118c01182cd059203241fb845d07c20a6c13a8785014e1bd444d83da80470b94012801d08c6117c13a83f70d221e142df803300c2017c3ae802304a5018600e82e5004a086c0de8061060a187a034c0b501b9018617280250436118c3f983088067013c44d80a711310096205846304f2009430583da804f0b94416876501761a42012c04705ca11841e882130322064c3ff84631012007403585c30816118c22081bd004a009c1e3402580d60ccc2c78180803b0b942318881004a0074272884f0ffa0fdc348873b00660c2415582ba80670094172801d01e62204076886908c6139422f80f500a20f443fe83f70d22054c005825307da0964358401d85ca2204231830b003a00cc10d81b908be07a404587f280670074263802511020b942318033008a1dcc034883100c206ba034c2e5003a2204019804510d2011c01284c707b60e54031830b01b2208c15d8409109e08042f5403385ca0094265884f0412131c01981870e69007626382e508c602541e687fd08be061c034801c812b131c01282e5099601a43748095043606fa04ac095004a0b94265877306da2204229809700f61504240839501c5025e26380250996017405f8095058e0b943b9836d0602102441a8155080200143f54095898e0094265830b03ce118c17281e90e1e01a437483010eae0aec044878d084e001430985fe804b0b944408463009e01240268095098e09b41388273004a21a204ac463039e0134024804f00660b9444080f310d209b413c81ed0612117c1fb824503fe080c0048003089612cc23a83c680670b9444084630fbe025c04a80ab00660b24050804d04da093c13c80ad098e117c00480030dae080c0c5880102e5028617284631102025c04a80ab059200cc058882f07da117414d82750f9213941ce819b098e01742734095812e0b944408563014202540f380a30a721ba405b840f037d02de17280b70ac6025c050809503ce118c44080a30e1e14e437487d501e603040df40e38e9a094a060c463081220d40e040b782e20b942b18097014202540f384631102028c38785390dd21f54079830107e20fdc14b825b0492053415d80890cba05cc21380050219028e051838c80672204019885e81630b942318881012e02ac1648253001602b40a9804502ba21741a040ab87ee0a7c315845c812f0b942318691059a06e41f8829d0d4609e44178252812b118c1e682710a71020613d8342803314d414b876b00321a9203dc2bb06150186030807a80db04e42eb404186320cea01fc1e3041d00de19f8344806b0ac4336403181ea03b427a840700a100ae06d87b4804b07cc00ec3f70409003e007857d086200c419a837d006a15942ab82d70831003e01a802508160edc00786b10ade00c400e85850aca155c16b881f05ae160416f82550969003e00e8585085e00d42b280310aae0b5c007843509ad003e00e8585004a00c401f800f0a8e00ac2a682dd0fc500ae00e85850a9a0094018803f001e151c08e811f0b2a106c0ed84d3078a0b2c24881c90b7d007601283b708161c8c0128031007e04642ab8037001e10d429280410dea050c083801d0b2a0904282802b02c6122426a841a803b14940188435004a00fc08c8557003a006c1be8769082e1414269802b031101060128031007e00dc0078435006a15bc2b28557047e095a007c3170ee2047408f81b104a2003a01bc547086600d42b78025076e1594018855705ae00fc205837d006e105c26d84b700821af40fc811f0a9a0a1c12a821505ea141416e80ea8083151c2198557086a127a01bc0350aca00c42ab82d70b0100c6012840b077a00c403684408063010401b80310049010604080410a9902062538024808300dc01283170ede050c0ea83c50d2a1b4c2c28547022a184201bc37d004a0ef420580350aca01ac35884410ade01b42c284170962136a012c0350aca15d420d84d3094a0a840128556806b00dc2ab80810ade0b4c01a80c102320df402081c70ae90106040856f006e155c1be80350082105c26d84b70f7a141411480e30a9a0efc20686bd05be1612020c37d006e00d406085050aae02042b782d3086a1494020802b05120a0c2e58418806b0df401b8557010215bc1698095086a04dc01b8557010215bc1698095086a11342c280350aea103400083b708820a5c3af8451029d025601a8575077e105404a854d01021034035826b105e105c2a3846d09a60444248857b01561a5a04ac0350aea00dc2ab80810ade0b4c04a858508ca15043ef83a9076e000431a4095806e02042b78557082e136c25b82df0f7900d601a854d006e155c040856f05a6106c26984db096e039417b82dd052e1d7c2a384330399020601b80810b0a118c1b682e506fa105c26c84d10982122c257809503ae06dc15981a904561204209857a812b117c23783c5069215ea040c037010200fc431840d082a0254358833306fa168c0df8660812b1534035869503ba))) (q (ReplayFast.packedGroup 6 0x14b4008809f0efe0e240df8622802311ac07984a1011a02240028613010a14b4250884b00aa022c23580f3017e0354033803110a60bec07180a302b2004437486010bb2025443385f50c421894096816700a609a4063817d0206183c0a3861a8023021429684a110960154045811708d603cc05f80d5011a00c4044801101c60564057842700c217fc03685390b1a07f402982690bfa16c4016817f018a010a02ac08501e611ac07180550a5a1dfc1c4859b0c6101961a78357013100c6233830d006203b403240318e02002c01840ed884e17aa032c0650be500c6375803081d70e14112850e8033006408540e580320862071c0190251037e00c835081bb006410e40d98032048206bc0190491033e00c85bc819b00641aa40cb803206d2064c0190fa1030600c874e8177006436f40b78032133205ac019084902c600c86b0815b006408740a38032110204cc0190801021600c871a80cf006412d405f8a5a17aa021c477008500d635080198032102c20482be803310240df400f881e003c43c808b05fa079423d87a5004e0f6400c880b00d6103c04587c1084e143a00cc08b081e1f042138428801f0f6401a800f004e006439285aa806b022c00782fd003207fc25f84270e4a0262018c0a30a1d003e10d840f109e07fc04583d9001e0fa413e86e30b55003e10d84610032003c02483da8033033c27a80190436213c1e981ff00a21b1402f806706a616aa00cc4f5019e119400c81cf00a10066045800f01de0bf413b82b6801f119401a841309ea0c7441883c908b6079400c8049001e1024018824910a100c619082c104c9006620984650792116c0ff81e510620c7427a80190c6d003e01a841308ca0f2422d81ff0062003c15e828902921a2a014c1610052056c31f4035815a021405880b506e2003c23285d3105e048c01a40b5810a02b41c140b1837e021605684650116103c067808503ca1f04113845b09261694213814b00be025e091813a810b02c41e880cf081e022c05684650d0e124c2d284e900be02d4213813b07a2033c1e78749024620041dd80970366021428740b5815a2102058c47b015a07fc42040ad88161194419407381ae01ca055c75d0709028e21385aa81431634338409f856a022a038c7e9051100a60b0802902be19a200bc4690f72027c0388211100604b405086ab002e04e432c40a188d2032c2f540718f7211a41ec8071052610241ec80a102da081a050c4690f7201c4302409f88d2032c33040998e2e143a01fc04b03c6027c01f80bd017e171c0b281d2812f11e40bd40958a720662036c5db00da1752047c3bd04cd022e04580d90be1022e29680ff0de203643cc8642810b1024207821680ff11a43ae407b8a32077c294402b802a00aa038c8151006082a035c1ab045901a61a986eb04350086151802080cb17bc11d85ec80c72224129402585520092030c27f0bf501661f8836a803b013400e403380ea0242013c06702f1009618a82908047003c2c1401d809e0e3200cc7970642008200ac0150ed6009200ac2e500e2006404c801d0046165c0428087002a103414b802704c5008e00e8023003214342898027052e0aea00ec2e50032104c00e8757059a00cc0434027803202641ea82e508c620c42378413003a1a4406983e10202078401340258046006415d850c80470064231801d05ca026420383d5004a0144011841305a211bc3e6805f0b2e102439581bb0b55008e00c840701320f5401280510a1a20d426380630046109c02c80870f32177202cc0190132009420983d5098e040420382e508c620c40d7801d0067029c0a2402380461b12012c01908c6033c17382e508de034c16686cd0812048200cc019004700740dd40198046006417284c7004a07ec42083b71091008e00c80230fe60c2a012c2e504da09cc435402385ca00642638071004600943088033010e18bc3fc4033804600cc14b8086806700941cd80230b2e00cc204840f080100ce2318033004a0b9416483950046006426386110f520d1c2c6880d003a0e6c038807b010a13c408d403385ca0074012839b08c6086c13a845f07ee1a443c285bf1056046a012c019098e0c2c0198285004a0fdc1f683028067008c00c84c7006609d413980248067131c17283f70592009e3cd8852804b0a6c1ed82748047006418584c7003a0b94231802307ee0fb420785b5059209b41818837004a009c097828c804f006426382e507ee0b24136846308a61bdc1624025803a118c1db882f0235008e172846308ba007401180d3014e0f82011c46300320a6c172845d003a19741cc869d0536006426382e5059a1b9c13a8019098e09cc14d82e50cba049c146401985ca118c011801901e202cc34882cd07ee0a6c0f682d080330b940118071003a118c00c83910c520fdc122401985ca118c00c83f705921a4401283090b8a07ac22f87ff10110096172801907ee0b241098023004a138400e8305037a16aa00cc023003a0a6c13a889b010e037c00c83da804b20d40434023804600741728025109e1ff41fb869101a216e41b882e8804b008c012801d05ca03340138047009203c4033805f00b21a7442a808f006613fc1c2850e806700740de803304ea0fd4032857300d61dac0304065803a046a030c07f0c8100ce00e83db101a046a013c0cd003a) (q (ReplayFast.packedGroup 6 0x740688013001e004409883df0466074400dc03700361852009c6ab000900363ed855d051d001602f8005002617aa002c0050116003402f80870c82022c006805f0f310086010802900f619fa010c02900f619ac09e868480030004039401f80021bf200ec7ef0045006e00085868033119c0114017883e008a00ac41d004500462088022801f10ac011400d856a008a003c00103750016000879900290006011808b001a109c0008007010e0adc002800f0ca2177c3fa86c90c9a08e4327400f8046022c0068427084200040038087056e001400785e5046e08ec2f085e30b82037c01982ad0031003e01184270fea1b2400786550476194a007c237046a195a006c001000e021c04582b7000a191c2ee87f50d92192411a864a800f008c000808b056e0034234801101e614b400386e90ec6181c18680db0b5609ec39485ea800f003c011808b084e14542968007002e0aa400cc00d00020dec2a9855f043e17b200bc00706f61e2c2ba400f8046022c28a84270a5a17ca006c023001e005c234875d0aea003429240179052008a007c00f002e15d400c8023077a1b0c00d810480330094011401780021594003857b0002022c15b8005010e003c11580170c7a140c04783bd03ea178200bc0230456001423484a9094612b424d84af08fa08f4157834b0135003e1bd80230002022c15b8005013a159414a82230ef60a94254857d097a1eac3db8524801b008c045837b0d52048c2968603084e1802003c3750af50006011808b000e003439984270002027c234821101f2082a006c76b0046022c003800d00021e6c1178427013e16ac1c2807f0511001e00980230116000400383f70822108400b82ab057212e40998604800f0004003850f0d72003c03540078046000404f84230046000404f8779000e00740358469003e199c1de8035051e1f6c091804707fa0f7400c813a803f008c04f8288803b008c04f804f04de09cc00c8289004611a41de80350e12025a003c023013e000423480070d76007c00e820f00e2111a00fc0070a1e1ae4007c27b0ead001e00780068033008c09a80ad07f60d82007c0230002027c234828901b20a5c0b440018046022c04f8469003e00ac210852d0002013401f87f1000f035c2874001803e14b428a85f30a5a14542f68023011600ac296800f0002108404f8237047618cc35c80190016001c14c87570e4a008417840198d721bac3ab400f804611a436e809f0512008c000809f004d0006011800f011600ac210801f013e11a400c800101420a2407080350ed6079c09182a700a5000601180190a82022c015852d0842007c04f846901d6143c04080d702d6010c000401980461504045802b0842007c04f8469077e1d741db80fd0672000401880c300320a9c44980bc801f008c045802b0a5a108400f809f08d207fc077800f112a117427f86b50a1d003e011809f001e1daa015c023003e027c23486c508561ee41fb802b005a0324296802f00ae02e410985aa805f008c00f852d00561ee402682310b5500b6011801f08d210ac1fb82ab010620dc01680e9041a084406981a7017d00b6011802b003e11a421583f70556020c41b87b90d8a027c016820d0422015c35981a7017e121400b85ab031a0002016c023003e11a421583f705561b1404f800e8057008c00f8469085620dc362809f05121fc4013c25906be1d5a00fc023013e11a4006801f01560a2200fc023011614b4213800d0b561ae43928756802b03ec0378246801f0a5c05980ef0ff20b3c3cb804b0db1003604f800d01160a24414844708d2109c20882110512108c35b86e30e2e1b7406488430059003600f800d005e022c213800f004e00542d5401f8116109c01785ab0d720d64054800d013e11a4414825f04c200ec15583e300b201a435d80c900590036006802f0116109c23484110b5600f43f48211041a061400f82a70f56018406680410f3601e40154041817e072c06980510102131200fc4690116109c208802f001a16ac1ac834d007a0844155877900c20ffc0b68167003e033a01ec1a50db900361bf802f0116109c04f8469008e011402485ab01521ae4116806b001a1b74145803d012a018413080bf07861e0c1d3403d8092011402381c505160832017c08b084e11a41ec8733042100ae01582ce8043013c0568020805721f4165401b89c600ba009c2970de20aaa002c00500aa1e62002c07d0036004423580f309420c3402e872d0162018412e8013007a19bc0028023084e181c309813a803701f407980bd094211ac00d804700b600ac439401b80fa03cc05e84a10082006c06880130759006e07984a108d60184045852d01e6137c00884a108d607f421384210162006c09d8815016e063c06583fb01ba0d8200dc12300360ef401e404180fa022c07980bd002212842358763041e03440d081830162004c44684270842029c16180a500c60104198812280c702640d981090081018610880a300b605bc0d24055813e008a029c0ad0bfd00fe074803e80870f24209824a808317cc2f381390bd100c620780e500c500be1de8040804f1c5401385aa805b1c24262878e802b1ae43ab4011904e0044016801502de1de200ac3cd005a022c079852d010a027c0188011002a00bc03380c1035a1312016c011037e1ba40b780b08023) (ReplayFast.packedGroup 3 0x7000a01dc04980910096002403a8001000601940984003800a024c04880010116001403b8075002e0264009801f01ce0f1a000c0050122002c049804d00ea012c045801d00ee003c00a809900220c741ee85cf000a024400580030012024c025808b003a003c00080750de6013403b8015013200440ab8515062a006c00c843d00260d74006842c8037002c00180050012012c000804500ee1c1401c80bb024a0082008c0050122002c00180090126012c045801d001e000400a86f3009a01d4009813107be02d400d400f800a024403a800b0012024c026804b0de6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14477 : (runProg 6 (evenMask 217) (s14477,get4 s14477 0) p14477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h107 h109 h110 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z5360 u26 26) u56 56) u90 90) u100 100) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s14477 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1639,(R (R u121 Z2964 121) u125 125),(R (R Z6796 u4 4) u28 28)⟩,⟨Z473,Z2030,Z3469,(R Z7695 u28 28)⟩,⟨Z811,Z2490,(R (R Z4945 u26 26) u90 90),Z811⟩,⟨(R u71 Z1158 71),(R (R Z2713 u100 100) u120 120),(R (R Z5414 u26 26) u90 90),(R u71 Z1158 71)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u36 Z1724 36),Z3107,(R (R Z6845 u4 4) u28 28)⟩,⟨(R u109 Z629 109),(R Z2157 u44 44),Z3677,(R u109 Z629 109)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2548 121),(R (R Z5201 u26 26) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2767 u125 125),(R (R Z5740 u56 56) u120 120),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1893 u5 5) u45 45),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R Z7043 u11 11) u28 28)⟩,⟨(R (R Z703 u94 94) u110 110),(R u109 Z2332 109),Z3789,(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z2620,(R (R Z5330 u26 26) u90 90),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R u126 Z2818 126),(R (R Z5860 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1972 u98 98) u110 110),(R u126 Z3291 126),(R (R Z7255 u11 11) u28 28)⟩,⟨(R u12 Z771 12),(R Z2425 u45 45),Z3868,(R u12 Z771 12)⟩,⟨Z1088,Z2660,(R (R Z5377 u26 26) u90 90),Z1088⟩,⟨Z1581,(R u57 Z2942 57),(R Z6741 u4 4),Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1653 u94 94),(R u126 (R u121 Z2992 121) 126),(R (R Z6808 u4 4) u28 28)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R Z2077 u100 100) u120 120),Z3530,(R Z7753 u28 28)⟩,⟨(R u65 Z845 65),(R Z2501 u110 110),(R (R Z4951 u26 26) u90 90),(R u65 Z845 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5539 u56 56) u120 120),(R u71 Z1167 71)⟩⟩,⟨⟨Z247,Z1765,Z3118,(R Z6849 u4 4)⟩,⟨(R u109 Z641 109),(R (R Z2183 u98 98) u110 110),Z3712,(R u109 Z641 109)⟩,⟨(R (R Z916 u84 84) u90 90),Z2581,(R (R Z5207 u26 26) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1235,Z2772,Z5748,Z1235⟩⟩,⟨⟨(R u71 Z322 71),Z1903,(R (R Z3234 u59 59) u64 64),(R Z7130 u28 28)⟩,⟨(R u71 Z733 71),(R (R (R u109 Z2342 109) u110 110) u125 125),Z3830,(R u71 Z733 71)⟩,⟨Z1056,(R Z2638 u59 59),(R (R Z5339 u26 26) u90 90),Z1056⟩,⟨(R Z1471 u30 30),Z2862,Z5947,(R Z1471 u30 30)⟩⟩,⟨⟨(R u71 Z370 71),Z1977,(R u126 Z3303 126),(R Z7512 u28 28)⟩,⟨Z787,Z2435,Z3876,Z787⟩,⟨Z1108,Z2664,(R (R Z5381 u26 26) u90 90),Z1108⟩,⟨Z1589,(R u57 Z2947 57),(R (R Z6751 u4 4) u11 11),Z1589⟩⟩⟩,⟨⟨⟨Z35,(R Z1658 u94 94),(R u121 Z3046 121),(R (R Z6829 u4 4) u28 28)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z2082 u100 100) u120 120),Z3591,(R (R Z7765 u28 28) u44 44)⟩,⟨(R u65 Z853 65),(R u57 Z2512 57),Z5016,(R u65 Z853 65)⟩,⟨(R u71 Z1174 71),Z2741,(R (R Z5635 u56 56) u120 120),(R u71 Z1174 71)⟩⟩,⟨⟨Z288,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u62 (R u57 Z3129 57) 62),(R (R Z6861 u4 4) u98 98)⟩,⟨(R Z675 u30 30),(R (R (R u43 (R Z2212 u11 11) 43) u44 44) u59 59),Z3722,(R Z675 u30 30)⟩,⟨(R (R Z966 u67 67) u84 84),Z2593,Z5271,(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z1280 121),(R u62 Z2789 62),Z5777,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u109 Z1914 109),Z3247,(R Z7150 u98 98)⟩,⟨(R u71 Z742 71),(R u62 Z2360 62),Z3858,(R u71 Z742 71)⟩,⟨(R Z1072 u69 69),Z2644,(R (R Z5366 u26 26) u90 90),(R Z1072 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2866,(R (R Z6554 u28 28) u44 44),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R u71 Z2012 71),Z3337,(R Z7588 u28 28)⟩,⟨Z799,(R Z2452 u107 107),Z3881,Z799⟩,⟨Z1121,(R u20 Z2670 20),(R (R Z5402 u26 26) u90 90),Z1121⟩,⟨(R Z1604 u91 91),(R u121 Z2952 121),(R (R (R Z6760 u4 4) u11 11) u44 44),(R Z1604 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u65 Z1703 65),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z6841 u4 4) u28 28)⟩,⟨(R (R (R u12 (R (R Z571 u4 4) u11 11) 12) u28 28) u44 44),(R u121 Z2117 121),Z3620,(R (R (R u12 (R (R Z571 u4 4) u11 11) 12) u28 28) u44 44)⟩,⟨Z864,(R u121 Z2541 121),(R (R Z5194 u26 26) u90 90),Z864⟩,⟨Z1210,Z2755,(R (R Z5714 u56 56) u120 120),Z1210⟩⟩,⟨⟨(R Z294 u69 69),(R u36 Z1824 36),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6883 u4 4)⟩,⟨Z689,(R (R Z2291 u76 76) u107 107),Z3763,Z689⟩,⟨(R u20 Z974 20),(R Z2610 u98 98),(R (R Z5307 u56 56) u120 120),(R u20 Z974 20)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u126 Z2806 126),(R (R Z5840 u56 56) u120 120),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z362 71),Z1953,(R Z3258 u125 125),(R (R Z7205 u11 11) u28 28)⟩,⟨(R u71 Z749 71),(R u62 Z2367 62),Z3862,(R u71 Z749 71)⟩,⟨Z1076,Z2649,(R (R Z5371 u26 26) u90 90),Z1076⟩,⟨(R u27 Z1554 27),(R Z2873 u120 120),(R (R Z6721 u4 4) u28 28),(R u27 Z1554 27)⟩⟩,⟨⟨(R u65 Z430 65),(R u71 Z2019 71),Z3384,(R Z7595 u28 28)⟩,⟨(R Z806 u76 76),(R (R Z2480 u44 44) u64 64),(R (R Z4938 u26 26) u90 90),(R Z806 u76 76)⟩,⟨(R Z1127 u94 94),(R u20 Z2681 20),(R (R Z5407 u26 26) u90 90),(R Z1127 u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2957 121),(R Z6786 u4 4),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1640,(R u62 (R u57 Z2966 57) 62),(R Z6804 u4 4)⟩,⟨Z484,(R u36 Z2041 36),Z3512,(R Z7734 u28 28)⟩,⟨(R u1 Z814 1),Z2497,(R (R Z4946 u26 26) u90 90),(R u1 Z814 1)⟩,⟨(R u71 Z1161 71),(R (R Z2714 u84 84) u120 120),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u36 Z1726 36),Z3114,(R (R Z6846 u4 4) u28 28)⟩,⟨Z631,(R Z2159 u44 44),Z3707,Z631⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2550 121),(R (R Z5202 u26 26) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1232 u120 120),(R Z2769 u125 125),Z5741,(R Z1232 u120 120)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u109 Z1899 109),Z3211,(R (R Z7049 u11 11) u44 44)⟩,⟨(R (R Z704 u94 94) u110 110),(R u109 Z2334 109),Z3801,(R (R Z704 u94 94) u110 110)⟩,⟨Z1023,Z2623,(R (R Z5333 u26 26) u90 90),Z1023⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z2821 u120 120),(R (R Z5866 u56 56) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1974 u110 110),(R u126 Z3293 126),(R Z7451 u28 28)⟩,⟨Z774,(R u109 Z2429 109),Z3873,Z774⟩,⟨(R Z1101 u30 30),Z2661,(R (R Z5378 u26 26) u90 90),(R Z1101 u30 30)⟩,⟨Z1582,(R u57 Z2943 57),(R Z6743 u4 4),Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1654 u94 94),(R u126 (R u121 Z2996 121) 126),(R Z6816 u4 4)⟩,⟨(R (R Z492 u76 76) u90 90),(R Z2078 u100 100),Z3572,(R (R Z7759 u28 28) u44 44)⟩,⟨(R u65 Z847 65),(R Z2503 u110 110),(R (R Z4988 u56 56) u120 120),(R u65 Z847 65)⟩,⟨(R u71 Z1169 71),Z2719,(R (R Z5574 u56 56) u120 120),(R u71 Z1169 71)⟩⟩,⟨⟨Z267,(R u43 (R u36 Z1773 36) 43),Z3119,(R Z6854 u4 4)⟩,⟨(R u109 Z644 109),(R (R Z2187 u98 98) u110 110),Z3713,(R u109 Z644 109)⟩,⟨Z917,Z2582,Z5262,Z917⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u62 Z2777 62),(R (R Z5750 u56 56) u120 120),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u71 Z330 71),(R u109 Z1905 109),(R Z3235 u64 64),(R Z7132 u28 28)⟩,⟨(R u71 Z736 71),(R (R (R u109 Z2344 109) u110 110) u125 125),Z3833,(R u71 Z736 71)⟩,⟨Z1058,Z2640,(R (R Z5342 u26 26) u90 90),Z1058⟩,⟨Z1485,Z2863,Z6083,Z1485⟩⟩,⟨⟨(R u65 Z415 65),(R u7 Z1993 7),(R u126 Z3306 126),(R Z7522 u28 28)⟩,⟨Z788,Z2437,Z3877,Z788⟩,⟨Z1112,Z2665,(R (R Z5397 u26 26) u90 90),Z1112⟩,⟨Z1594,(R (R u57 Z2948 57) u59 59),(R (R (R Z6754 u4 4) u11 11) u28 28),Z1594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u65 Z1698 65),(R u121 Z3055 121),(R Z6837 u4 4)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z2083,Z3614,(R Z7766 u28 28)⟩,⟨(R u65 Z854 65),(R u57 Z2518 57),(R (R Z5018 u56 56) u120 120),(R u65 Z854 65)⟩,⟨(R u71 Z1175 71),Z2744,Z5646,(R u71 Z1175 71)⟩⟩,⟨⟨Z289,(R (R Z1817 u67 67) u107 107),(R u62 (R u57 Z3131 57) 62),(R Z6864 u4 4)⟩,⟨Z679,(R (R (R u43 (R Z2213 u11 11) 43) u44 44) u59 59),Z3750,Z679⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2599,Z5292,(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u62 Z2790 62),Z5784,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u7 Z336 7),(R Z1920 u69 69),Z3255,Z7153⟩,⟨(R u71 Z745 71),(R u62 Z2362 62),Z3859,(R u71 Z745 71)⟩,⟨(R Z1073 u69 69),Z2645,(R (R Z5367 u26 26) u90 90),(R Z1073 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),Z2868,(R Z6562 u28 28),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2013 71),Z3339,(R (R Z7589 u28 28) u98 98)⟩,⟨Z800,Z2463,Z3882,Z800⟩,⟨(R Z1123 u94 94),(R u20 Z2675 20),(R (R Z5404 u26 26) u90 90),(R Z1123 u94 94)⟩,⟨(R Z1605 u91 91),(R u121 Z2953 121),(R (R Z6762 u4 4) u11 11),(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u65 Z1704 65),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R Z6842 u4 4) u28 28)⟩,⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R u121 Z2119 121),Z3656,(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,⟨(R u20 Z877 20),(R u121 Z2542 121),(R (R Z5195 u26 26) u90 90),(R u20 Z877 20)⟩,⟨Z1222,Z2757,Z5715,Z1222⟩⟩,⟨⟨(R Z295 u69 69),(R u36 Z1830 36),(R u126 Z3200 126),(R Z6949 u28 28)⟩,⟨(R Z700 u110 110),(R (R (R Z2292 u76 76) u100 100) u107 107),Z3776,(R Z700 u110 110)⟩,⟨(R u20 Z977 20),(R Z2611 u98 98),(R (R Z5311 u56 56) u120 120),(R u20 Z977 20)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u126 Z2807 126),(R (R Z5850 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u71 Z363 71),Z1960,(R Z3259 u125 125),(R (R Z7217 u11 11) u28 28)⟩,⟨(R u71 Z751 71),(R u62 Z2368 62),Z3863,(R u71 Z751 71)⟩,⟨Z1077,Z2651,(R (R Z5372 u26 26) u90 90),Z1077⟩,⟨Z1557,(R Z2874 u120 120),(R Z6729 u4 4),Z1557⟩⟩,⟨⟨(R u65 Z431 65),(R u71 Z2021 71),Z3437,(R Z7596 u28 28)⟩,⟨(R Z807 u76 76),Z2485,(R (R Z4939 u26 26) u90 90),(R Z807 u76 76)⟩,⟨(R Z1128 u94 94),(R u36 (R u20 Z2682 20) 36),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R Z1128 u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2961 121),(R Z6791 u4 4),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1641,(R u62 (R u57 Z2970 57) 62),(R Z6805 u4 4)⟩,⟨(R (R Z487 u76 76) u90 90),Z2058,Z3519,(R Z7739 u28 28)⟩,⟨(R u65 Z840 65),Z2498,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R u65 Z840 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R u71 Z1163 71)⟩⟩,⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),Z1729,Z3115,(R (R Z6847 u4 4) u28 28)⟩,⟨(R u109 Z632 109),Z2161,Z3708,(R u109 Z632 109)⟩,⟨(R Z913 u84 84),(R u121 Z2551 121),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R Z913 u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z2770 u125 125),(R (R Z5744 u56 56) u120 120),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1900,(R (R Z3232 u59 59) u64 64),(R Z7072 u28 28)⟩,⟨(R u7 Z713 7),(R u109 Z2336 109),Z3803,(R u7 Z713 7)⟩,⟨Z1032,Z2632,(R (R Z5336 u26 26) u90 90),Z1032⟩,⟨(R Z1469 u30 30),Z2825,Z5871,(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1975 u98 98) u110 110),(R u126 Z3294 126),(R Z7491 u28 28)⟩,⟨(R u12 Z777 12),(R u109 Z2430 109),Z3874,(R u12 Z777 12)⟩,⟨Z1105,Z2662,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),Z1105⟩,⟨Z1583,(R u57 Z2945 57),(R Z6746 u4 4),Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1655 u94 94),(R u126 (R u121 Z2997 121) 126),(R Z6817 u4 4)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z2079 u100 100) u120 120),Z3579,(R Z7761 u28 28)⟩,⟨(R u65 Z849 65),(R Z2504 u110 110),Z5007,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),Z2735,Z5580,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z268 u5 5),(R (R (R Z1813 u67 67) u100 100) u107 107),Z3120,(R (R Z6856 u4 4) u98 98)⟩,⟨(R Z646 u69 69),(R (R Z2188 u98 98) u110 110),Z3715,(R Z646 u69 69)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2586,Z5264,(R u27 (R u20 Z926 20) 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u62 Z2780 62),(R (R Z5771 u56 56) u120 120),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u71 Z331 71),(R u109 Z1908 109),Z3243,(R Z7145 u98 98)⟩,⟨(R u71 Z739 71),(R (R (R u109 Z2345 109) u110 110) u125 125),Z3835,(R u71 Z739 71)⟩,⟨Z1060,Z2642,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),Z1060⟩,⟨Z1487,Z2864,(R Z6130 u28 28),Z1487⟩⟩,⟨⟨(R u65 Z418 65),(R u71 Z2007 71),(R Z3315 u120 120),(R Z7529 u28 28)⟩,⟨Z794,(R u109 Z2441 109),Z3878,Z794⟩,⟨Z1115,Z2666,(R (R Z5399 u26 26) u90 90),Z1115⟩,⟨Z1595,(R u121 Z2949 121),(R (R (R Z6756 u4 4) u11 11) u98 98),Z1595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u65 Z1700 65),Z3071,(R (R Z6839 u4 4) u28 28)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R u57 (R u43 Z2086 43) 57),Z3616,(R Z7768 u28 28)⟩,⟨(R u65 Z856 65),(R u121 Z2535 121),(R (R Z5039 u56 56) u120 120),(R u65 Z856 65)⟩,⟨Z1182,Z2748,(R (R Z5650 u56 56) u120 120),Z1182⟩⟩,⟨⟨Z291,(R u36 Z1819 36),(R u62 Z3181 62),(R Z6867 u4 4)⟩,⟨Z680,Z2280,Z3760,Z680⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z2607 u98 98),Z5299,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u62 Z2792 62),(R (R Z5786 u56 56) u120 120),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z343 7),Z1936,Z3256,Z7156⟩,⟨(R u71 Z746 71),(R u62 Z2364 62),Z3860,(R u71 Z746 71)⟩,⟨(R Z1074 u69 69),Z2647,(R (R Z5368 u26 26) u90 90),(R Z1074 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),Z2869,(R Z6717 u4 4),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R u71 Z2016 71),Z3341,(R Z7590 u28 28)⟩,⟨Z804,(R (R Z2475 u44 44) u64 64),Z3885,Z804⟩,⟨(R Z1124 u94 94),(R u36 (R u20 Z2676 20) 36),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R Z1124 u94 94)⟩,⟨Z1606,(R u121 Z2955 121),(R (R Z6783 u4 4) u28 28),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1720,Z3103,(R (R Z6843 u4 4) u28 28)⟩,⟨Z599,(R u121 (R u109 Z2126 109) 121),Z3665,Z599⟩,⟨Z897,(R u121 Z2544 121),(R (R Z5197 u26 26) u90 90),Z897⟩,⟨(R Z1229 u84 84),Z2761,(R (R Z5735 u56 56) u120 120),(R Z1229 u84 84)⟩⟩,⟨⟨(R Z296 u69 69),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R u126 Z3201 126),(R Z6972 u28 28)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z2293 u76 76) u100 100) u107 107),Z3780,(R (R Z701 u94 94) u110 110)⟩,⟨(R u20 Z983 20),(R Z2612 u98 98),(R (R Z5327 u26 26) u90 90),(R u20 Z983 20)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R u126 Z2815 126),(R (R Z5854 u56 56) u120 120),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R u71 Z364 71),Z1966,(R Z3260 u125 125),(R (R Z7238 u11 11) u28 28)⟩,⟨Z758,Z2401,Z3864,Z758⟩,⟨Z1079,Z2655,(R (R Z5375 u26 26) u90 90),Z1079⟩,⟨(R u27 Z1560 27),(R Z2875 u120 120),(R (R Z6738 u4 4) u28 28),(R u27 Z1560 27)⟩⟩,⟨⟨Z440,(R u71 Z2022 71),Z3439,(R Z7633 u28 28)⟩,⟨(R Z809 u76 76),Z2487,(R (R Z4941 u26 26) u90 90),(R Z809 u76 76)⟩,⟨(R u7 Z1148 7),(R u36 (R u20 Z2686 20) 36),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R u7 Z1148 7)⟩,⟨Z1637,(R u121 Z2962 121),(R Z6793 u4 4),Z1637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1652,(R u62 (R u57 Z2971 57) 62),(R Z6807 u4 4)⟩,⟨(R (R Z489 u76 76) u90 90),Z2071,Z3528,(R Z7752 u28 28)⟩,⟨(R u65 Z843 65),Z2500,(R (R Z4950 u26 26) u90 90),(R u65 Z843 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z2717 u84 84) u100 100) u120 120),Z5516,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),Z1732,Z3117,(R (R Z6848 u4 4) u98 98)⟩,⟨(R u109 Z635 109),Z2166,Z3710,(R u109 Z635 109)⟩,⟨(R (R Z914 u84 84) u90 90),Z2560,(R (R Z5206 u26 26) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z2771 u125 125),(R (R Z5747 u56 56) u120 120),(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u109 Z1902 109),(R (R Z3233 u59 59) u64 64),(R (R Z7129 u28 28) u98 98)⟩,⟨(R u7 Z714 7),(R u109 Z2339 109),Z3806,(R u7 Z714 7)⟩,⟨(R Z1046 u5 5),(R Z2634 u59 59),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R Z1046 u5 5)⟩,⟨(R Z1470 u30 30),Z2836,(R (R Z5872 u56 56) u120 120),(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1976 u98 98) u110 110),(R u126 Z3302 126),(R Z7502 u28 28)⟩,⟨Z782,(R u109 Z2431 109),Z3875,Z782⟩,⟨Z1106,Z2663,(R (R Z5380 u26 26) u90 90),Z1106⟩,⟨Z1588,(R u57 Z2946 57),(R (R Z6750 u4 4) u11 11),Z1588⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1656 u94 94),(R u121 Z3045 121),(R (R Z6819 u4 4) u28 28)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z2081 u100 100) u120 120),Z3589,(R (R Z7764 u28 28) u44 44)⟩,⟨(R u65 Z851 65),(R u57 Z2509 57),(R (R Z5009 u56 56) u120 120),(R u65 Z851 65)⟩,⟨(R u71 Z1172 71),Z2740,(R (R Z5584 u56 56) u120 120),(R u71 Z1172 71)⟩⟩,⟨⟨Z287,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u62 (R u57 Z3125 57) 62),(R (R Z6858 u4 4) u98 98)⟩,⟨Z652,(R (R (R u43 Z2210 43) u44 44) u59 59),Z3716,Z652⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2590,(R (R Z5265 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u121 Z1279 121),(R u62 Z2781 62),(R (R Z5776 u56 56) u120 120),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z332 71),(R u109 Z1911 109),Z3245,(R Z7147 u98 98)⟩,⟨(R u71 Z740 71),(R (R (R u109 Z2346 109) u110 110) u125 125),Z3854,(R u71 Z740 71)⟩,⟨(R Z1070 u69 69),Z2643,(R (R Z5363 u26 26) u90 90),(R Z1070 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2865,(R Z6213 u11 11),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2010 71),Z3321,(R Z7578 u28 28)⟩,⟨Z798,(R u109 Z2443 109),Z3880,Z798⟩,⟨Z1118,Z2668,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),Z1118⟩,⟨(R Z1600 u91 91),(R u121 Z2951 121),(R (R Z6759 u4 4) u11 11),(R Z1600 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u65 Z1701 65),(R (R (R Z3092 u44 44) u59 59) u64 64),(R (R (R Z6840 u4 4) u28 28) u98 98)⟩,⟨(R (R (R u12 (R (R Z570 u4 4) u11 11) 12) u28 28) u44 44),(R u121 (R u109 Z2115 109) 121),Z3619,(R (R (R u12 (R (R Z570 u4 4) u11 11) 12) u28 28) u44 44)⟩,⟨Z859,(R u121 Z2538 121),Z5050,Z859⟩,⟨(R u20 Z1193 20),Z2749,Z5712,(R u20 Z1193 20)⟩⟩,⟨⟨Z293,(R u36 Z1821 36),(R u62 Z3182 62),(R Z6876 u4 4)⟩,⟨Z683,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3762,Z683⟩,⟨(R u20 Z971 20),Z2608,(R (R Z5300 u56 56) u120 120),(R u20 Z971 20)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u126 Z2803 126),(R (R Z5787 u56 56) u120 120),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z361 71),Z1945,Z3257,Z7165⟩,⟨(R u71 Z748 71),(R u62 Z2365 62),Z3861,(R u71 Z748 71)⟩,⟨(R Z1075 u69 69),Z2648,(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),(R Z1075 u69 69)⟩,⟨Z1553,(R Z2872 u120 120),(R Z6718 u4 4),Z1553⟩⟩,⟨⟨(R u65 Z428 65),(R u71 Z2018 71),Z3373,(R Z7592 u28 28)⟩,⟨(R Z805 u76 76),(R (R Z2477 u44 44) u64 64),(R (R Z4921 u26 26) u90 90),(R Z805 u76 76)⟩,⟨(R Z1126 u94 94),(R u36 Z2680 36),(R (R Z5406 u26 26) u90 90),(R Z1126 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2956 121),(R (R Z6785 u4 4) u98 98),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u36 Z1723 36),Z3105,(R (R (R Z6844 u4 4) u28 28) u44 44)⟩,⟨Z628,(R u121 (R u109 Z2128 109) 121),Z3675,Z628⟩,⟨Z909,(R u121 Z2547 121),(R (R Z5198 u26 26) u90 90),Z909⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z2766 u125 125),Z5739,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R Z297 u69 69),Z1871,(R u126 Z3204 126),(R Z6982 u28 28)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2294 u76 76) u100 100),Z3782,(R (R Z702 u94 94) u110 110)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z2619,(R (R Z5329 u26 26) u90 90),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u126 Z2816 126),(R (R Z5857 u56 56) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1971 u98 98) u110 110),(R Z3261 u125 125),(R (R (R Z7253 u11 11) u28 28) u44 44)⟩,⟨(R u12 Z770 12),(R u43 Z2407 43),Z3866,(R u12 Z770 12)⟩,⟨Z1082,Z2656,(R (R Z5376 u26 26) u90 90),Z1082⟩,⟨(R u27 Z1566 27),(R Z2876 u120 120),(R (R Z6740 u4 4) u98 98),(R u27 Z1566 27)⟩⟩,⟨⟨(R u12 Z453 12),(R u71 Z2023 71),Z3452,(R Z7688 u28 28)⟩,⟨(R Z810 u76 76),Z2489,(R (R Z4942 u26 26) u90 90),(R Z810 u76 76)⟩,⟨(R u7 Z1149 7),Z2694,(R (R Z5413 u26 26) u90 90),(R u7 Z1149 7)⟩,⟨Z1638,(R u121 Z2963 121),(R Z6795 u4 4),Z1638⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14477 ok14477)
