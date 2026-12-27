import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33176 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060384779) (lf 7453178241490100633620) (lf 90117)) (node (lf 10671579287) (lf 139653278580747) (lf 10671579287) (lf 10671579287)) (node (lf 15638143175) (lf 16644915320) (lf 15638143175) (lf 15638143175)) (node (lf 663601) (lf 128657893621846) (lf 663601) (lf 663601))) (node (node (lf 684626317392527492) (lf 1138740) (lf 828759099868315690) (lf 684626317392527492)) (node (lf 126455515504774) (lf 1144026465739718680) (lf 126455515504774) (lf 126455515504774)) (node (lf 14966972615) (lf 1144019866924613684) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 1103473178103300116) (lf 2105565) (lf 2105565))) (node (node (lf 14026940553) (lf 5771788299) (lf 14026940553) (lf 14026940553)) (node (lf 102266595197074) (lf 837755298235498524) (lf 102266595197074) (lf 102266595197074)) (node (lf 1558295504352788506) (lf 1035951066443415606) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 1103478677137915946) (lf 3326231) (lf 3326231))) (node (node (lf 10268893321) (lf 1144019867529101376) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 15435874358) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272273) (lf 9371927879724791709760) (lf 15101272273) (lf 15101272273)) (node (lf 3162443) (lf 8559955857719852957704) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138823) (lf 837753097467133963) (lf 936849887495585812) (lf 1138823)) (node (lf 15100780689) (lf 11543969816) (lf 15100780689) (lf 15100780689)) (node (lf 1044953874094915720) (lf 15302230070) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2056419) (lf 1053968771675111520) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 14630871130) (lf 891817192172601406) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 9150593950447406153752) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107619411) (lf 136347495612468) (lf 6107619411) (lf 6107619411)) (node (lf 17114783935) (lf 134702523662358) (lf 17114783935) (lf 17114783935))) (node (node (lf 14161240211) (lf 13691314230) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1035913683047972892) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1026926280639512634) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 1130514568956166192) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 119852807913483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595545776) (lf 12885590080) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 126457528238164) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 5682263784414951669772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 1116976279532273688) (lf 936849887629803542) (lf 2483134469)) (node (lf 3422871587) (lf 125355869536280) (lf 3422871587) (lf 3422871587)) (node (lf 8634004080183119200394) (lf 15302492332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800631) (lf 1130500272620437512) (lf 8523800631) (lf 8523800631))) (node (node (lf 385031) (lf 11543150603) (lf 999913478834339920) (lf 385031)) (node (lf 1433647) (lf 15302098972) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 105558753935414) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 1130525562596212762) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657349) (lf 15703916555) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 12483657786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105784551419033653416149022) (lf 128655343403066) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 1130512370872401982) (lf 3391797) (lf 3391797))) (node (node (lf 8043618171440365453450) (lf 123151745466379) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 704596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 128657894506592) (lf 15504007367) (lf 15504007367)) (node (lf 3440993) (lf 7453160222693544607756) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 85767544340491) (lf 936849888569327652) (lf 73735)) (node (lf 125905692565667) (lf 1116976278525100056) (lf 125905692565667) (lf 125905692565667)) (node (lf 990904631520952460) (lf 136354744074360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303956185273) (lf 1103463281961631756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695903) (lf 15302230027) (lf 1695903) (lf 1695903)) (node (lf 1564847) (lf 85767678754844) (lf 1564847) (lf 1564847)) (node (lf 66526426865689) (lf 136353133035574) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326221) (lf 1103475378334548006) (lf 3326221) (lf 3326221))) (node (node (lf 711652314142883974) (lf 128655343173643) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705591) (lf 704564) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 125358017347648) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 1103496271471706186) (lf 3375425) (lf 3375425))) (node (node (lf 12684861589) (lf 128657491320922) (lf 12684861589) (lf 12684861589)) (node (lf 12027664488512300269574) (lf 15302606938) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126029114627145898) (lf 128657490919508) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 702645106632753163) (lf 7969741118750436147220) (lf 155659)) (node (lf 14966579351) (lf 85772107743256) (lf 14966579351) (lf 14966579351)) (node (lf 15638077637) (lf 11543412788) (lf 15638077637) (lf 15638077637)) (node (lf 811059) (lf 139653278580822) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 12482723851) (lf 999900283755282474) (lf 352267)) (node (lf 1342097980609806346) (lf 125354526801944) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6510223439) (lf 123158993305652) (lf 6510223439) (lf 6510223439)) (node (lf 1810621) (lf 134702523645972) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 15301246987) (lf 1204243) (lf 1204243)) (node (lf 169328347742228) (lf 8043645193033766928412) (lf 169328347742228) (lf 169328347742228)) (node (lf 121510733373595) (lf 15705342006) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 1130507971483648042) (lf 3162395) (lf 3162395))) (node (node (lf 10268876937) (lf 119860458373131) (lf 10268876937) (lf 10268876937)) (node (lf 106115691421881) (lf 105565599039546) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 1035953271506518080) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 828753600028393480) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 83571944095768) (lf 7674701299961603538964) (lf 1204363)) (node (lf 15101075609) (lf 10201235480) (lf 15101075609) (lf 15101075609)) (node (lf 12175256455500754599946) (lf 102266124795962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 1103463281693196296) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 1867911) (lf 999903583229689918) (lf 112711552966797)) (node (lf 97318390292621) (lf 1144039659879251992) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 864793387331960886) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 1103490770423824406) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801122323) (lf 9060401206) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814563866) (lf 981870486714236956) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008927827197264028) (lf 112162668970042) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3227943) (lf 1103503966308384816) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 15301959764) (lf 102815008792731) (lf 102815008792731)) (node (lf 6644342851) (lf 15302393920) (lf 6644342851) (lf 6644342851)) (node (lf 9003056068993060733092) (lf 119860458373206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391835) (lf 6493920523659648335884) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 7305766419586253045782) (lf 4630814725)) (node (lf 11476967587) (lf 981868287690702872) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301387) (lf 119858310889556) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114800375) (lf 1103489669972656136) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 102266124582923) (lf 1044957171689521246) (lf 1187979)) (node (lf 3154468903) (lf 139648446742556) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 125357210992694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 1103478676735262756) (lf 3514795) (lf 3514795))) (node (node (lf 83572884127876) (lf 864793387331960843) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953559213) (lf 1409110) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 1026940574290886714) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359031) (lf 1103509464806129726) (lf 3359031) (lf 3359031))) (node (node (lf 156132597514260) (lf 15704612950) (lf 156132597514260) (lf 156132597514260)) (node (lf 1459212463387459588) (lf 15435874388) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1908841) (lf 15705342156) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 828753600296828940) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 828759099599880230) (lf 1122439)) (node (lf 125355399856260) (lf 1026922979822878744) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 13690650676) (lf 5436465223) (lf 5436465223)) (node (lf 9445854497302812360888) (lf 1130496974353940492) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140957193) (lf 9060139060) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 128653329858588) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900407449987498008) (lf 126450682986550) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3260687) (lf 134702523793446) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1144016568389681163) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117051) (lf 15435874356) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556818512) (lf 1144026468424073280) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522881) (lf 1103509465611436106) (lf 3522881) (lf 3522881))) (node (node (lf 8117414155484147122316) (lf 128657893621771) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 139652607492186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114685647) (lf 1117015860944044116) (lf 17114685647) (lf 17114685647)) (node (lf 3187075) (lf 8560199054298754662412) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 10201686040) (lf 7010555462912068419604) (lf 548883)) (node (lf 15100797085) (lf 702645110390882328) (lf 15100797085) (lf 15100797085)) (node (lf 15637979273) (lf 136350985551924) (lf 15637979273) (lf 15637979273)) (node (lf 2056437) (lf 1035953273251348570) (lf 2056437) (lf 2056437))) (node (node (lf 1400971) (lf 12886040640) (lf 909828291610361904) (lf 1400971)) (node (lf 129204361732267) (lf 1143997876692221976) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206735) (lf 15301509172) (lf 15101206735) (lf 15101206735)) (node (lf 210015244697662) (lf 1103500665894404116) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10134659219) (lf 139647037456436) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 112160655720476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 136355146301494) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 1103500667370799146) (lf 3293467) (lf 3293467))) (node (node (lf 12416393353) (lf 15302492167) (lf 12416393353) (lf 12416393353)) (node (lf 12953575601) (lf 119859250413626) (lf 12953575601) (lf 12953575601)) (node (lf 15772459235) (lf 9371981922920320254016) (lf 15772459235) (lf 15772459235)) (node (lf 3342673) (lf 972878683709308936) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 83572212547608) (lf 8191327227616722354196) (lf 1597603)) (node (lf 1008911880251736216) (lf 15302066200) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 129206509478091) (lf 1116994973712973882) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007269) (lf 1103466580228128776) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980976582794) (lf 15435874315) (lf 999906881764573252) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 10469425180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 981886979388424246) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17249018049) (lf 1103503964563554326) (lf 17249018049) (lf 17249018049))) (node (node (lf 46730922074117) (lf 119852807667723) (lf 46730922074117) (lf 46730922074117)) (node (lf 103916399648923) (lf 1026940572277620764) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 1144026468021420090) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 134703329247300) (lf 3162411) (lf 3162411))) (node (node (lf 120409073885339) (lf 136347495596043) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 1671252) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482311) (lf 15705145430) (lf 57731273482311) (lf 57731273482311)) (node (lf 3162463) (lf 7305577262904345001996) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221568645) (lf 85765396856843) (lf 828753601236353050) (lf 13221568645)) (node (lf 12013854883) (lf 1116976278525083672) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849485) (lf 136350985551956) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 1130514566271811592) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 11543412747) (lf 8560262132181328658494) (lf 1695889)) (node (lf 11879702695) (lf 112161730035740) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1144019866924613686) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 1103490771363348516) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 102263910203450) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 1917100) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 9371954898024021098554) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359035) (lf 1130514570432561222) (lf 3359035) (lf 3359035))) (node (node (lf 10537361557) (lf 139647037456470) (lf 10537361557) (lf 10537361557)) (node (lf 15369609413) (lf 14630469718) (lf 15369609413) (lf 15369609413)) (node (lf 15638257893) (lf 123151745466452) (lf 15638257893) (lf 15638257893)) (node (lf 3482023) (lf 7305676342096147333132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 1116978477548142603) (lf 909828290939273254) (lf 1122313)) (node (lf 10846928735012479320070) (lf 9150449835259330035736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 15301263412) (lf 6375989319) (lf 6375989319)) (node (lf 2089211) (lf 1130507969470382092) (lf 2089211) (lf 2089211))) (node (node (lf 5435957257) (lf 102258474123275) (lf 5435957257) (lf 5435957257)) (node (lf 105564995960976) (lf 864776894657511452) (lf 105564995960976) (lf 105564995960976)) (node (lf 136904298930329) (lf 119852807929910) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195157) (lf 1103490771497566246) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 105562176667712) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200551866527) (lf 12482723894) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321437) (lf 1116998268757901376) (lf 15101321437) (lf 15101321437)) (node (lf 3227973) (lf 1103509466550960216) (lf 3227973) (lf 3227973))) (node (node (lf 6375596059) (lf 1144037459715145824) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 136354475212896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139653682086094) (lf 139653278580820) (lf 139653682086094) (lf 139653682086094)) (node (lf 3383707) (lf 6272568606372032331796) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 83572212269080) (lf 8560081965106489327636) (lf 1138821)) (node (lf 10537345169) (lf 8486204919017992585240) (lf 10537345169) (lf 10537345169)) (node (lf 15638143113) (lf 13691617334) (lf 15638143113) (lf 15638143113)) (node (lf 2056439) (lf 1117021365079048282) (lf 2056439) (lf 2056439))) (node (node (lf 9887580933094851559428) (lf 1138772) (lf 7969849220534656024624) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 128653061701656) (lf 129205167055019) (lf 129205167055019)) (node (lf 1008921229322190992) (lf 139646433132596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249067231) (lf 1130531059751780372) (lf 17249067231) (lf 17249067231))) (node (node (lf 10403111059) (lf 102263909990454) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261784) (lf 85767679016988) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224362949183415074970) (lf 864793388674187322) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 134702523875376) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 9060401236) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 15704997946) (lf 12953559217) (lf 12953559217)) (node (lf 15504007363) (lf 13690912852) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 8191246156226359771144) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 1008889885857349643) (lf 8560036930209727168534) (lf 1409359877)) (node (lf 1335331) (lf 94568200978456) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 13691617364) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147479) (lf 1103473177297993736) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 16644137080) (lf 1044943977549987910) (lf 647185)) (node (lf 792728653582860428) (lf 10469670940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 128655343173686) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 1130496975293464602) (lf 3187075) (lf 3187075))) (node (node (lf 83417800140907063963435012) (lf 15301263371) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 1144039660147687452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001951) (lf 1116994970223018042) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178801) (lf 134704134553680) (lf 3178801) (lf 3178801))) (node (node (lf 120409073868947) (lf 119855827861590) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1867980) (lf 14161600707) (lf 14161600707)) (node (lf 16577798375) (lf 125358956970074) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 999900282681540634) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 83568521297944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990906280989769924) (lf 15302230102) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 206716307046488) (lf 1130522262853320712) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1302663) (lf 119858310889483) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 1116987276057837596) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 123158993305654) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 1103500666968145956) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 981886979388424203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 12482723892) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479582) (lf 1117021362931564602) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522875) (lf 1130522267014070342) (lf 3522875) (lf 3522875))) (node (node (lf 103914386186389) (lf 1008926172627337306) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 1917014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442827) (lf 139646433149012) (lf 15772442827) (lf 15772442827)) (node (lf 3252619) (lf 936849886958714892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496369373188) (lf 1409035) (lf 1044936279760633894) (lf 1188963496369373188)) (node (lf 88859811120685952352403462) (lf 125358017019928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712335) (lf 125356808290356) (lf 1712335) (lf 1712335)) (node (lf 2105595) (lf 1130525561656688652) (lf 2105595) (lf 2105595))) (node (node (lf 11879456909) (lf 9060384820) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 1116978477548355612) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 1008926169741606966) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 1103496269055787046) (lf 3211543) (lf 3211543))) (node (node (lf 10268893333) (lf 125357211574336) (lf 10268893333) (lf 10268893333)) (node (lf 9371810785588751483038) (lf 704566) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321425) (lf 128655746056256) (lf 15101321425) (lf 15101321425)) (node (lf 3227975) (lf 6493920521460625080328) (lf 3227975) (lf 3227975))) (node (node (lf 1302683) (lf 136354743771256) (lf 1302683) (lf 1302683)) (node (lf 13356277897) (lf 16644866168) (lf 13356277897) (lf 13356277897)) (node (lf 139653413453998) (lf 1035947767908483158) (lf 139653413453998) (lf 139653413453998)) (node (lf 3539327) (lf 7453160227091591118868) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 9060401163) (lf 6494001592850987663380) (lf 155653)) (node (lf 12819095707) (lf 1144040758250029158) (lf 12819095707) (lf 12819095707)) (node (lf 14564253833) (lf 17047568510) (lf 14564253833) (lf 14564253833)) (node (lf 7047094321) (lf 1117015860944044118) (lf 7047094321) (lf 7047094321))) (node (node (lf 1138699) (lf 1105974) (lf 855785095679164458) (lf 1138699)) (node (lf 1035923583015338118) (lf 83568655761432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695943) (lf 13690896436) (lf 1695943) (lf 1695943)) (node (lf 2105533) (lf 1130494775867523092) (lf 2105533) (lf 2105533))) (node (node (lf 1450129) (lf 9328836660) (lf 1450129) (lf 1450129)) (node (lf 169328347856932) (lf 8043618171436002656284) (lf 169328347856932) (lf 169328347856932)) (node (lf 12765570287405265141786) (lf 1117015860944044086) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408153) (lf 1130500274902138922) (lf 3408153) (lf 3408153))) (node (node (lf 12416393367) (lf 13690896395) (lf 12416393367) (lf 12416393367)) (node (lf 21475369022) (lf 1916982) (lf 21475369022) (lf 21475369022)) (node (lf 17248821465) (lf 1026943873228472384) (lf 17248821465) (lf 17248821465)) (node (lf 3195211) (lf 828744803935240200) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 837753102903230488) (lf 972878684514615316) (lf 1204359)) (node (lf 15101075613) (lf 10200973336) (lf 15101075613) (lf 15101075613)) (node (lf 1044953874766020744) (lf 15704883254) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2056403) (lf 136355147186296) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 15033491552) (lf 909831590682116158) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1035953268822163480) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107586627) (lf 125358956036148) (lf 6107586627) (lf 6107586627)) (node (lf 140204310257855) (lf 138001058545686) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7748434236364146507923) (lf 9060384822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 128653330120732) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 8486367067296275890234) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 1103496269726875696) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 123154362794068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 12885606464) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 15705145428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178841) (lf 6051198665889813790732) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 1143997877296545816) (lf 972878684648833046) (lf 4630618117)) (node (lf 6644097059) (lf 1144008873553674264) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478226456714) (lf 15705145516) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798679) (lf 134702523547656) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 11543863348) (lf 1044949475108126800) (lf 647199)) (node (lf 3288719403) (lf 126454307012636) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 105558888153142) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 1103509462390210586) (lf 3293443) (lf 3293443))) (node (node (lf 702645114753925252) (lf 15704612918) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559227) (lf 12886310976) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424664121374) (lf 1116994970223034426) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 1130514569895690302) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539877081226) (lf 123154631229526) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 14630469716) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1117015866581385312) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 6272586616372495335436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 85771235786780) (lf 972878685588357156) (lf 188423)) (node (lf 125905692565637) (lf 837753099212242968) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989720716) (lf 136355146727544) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141303956054201) (lf 1130484879725854732) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695919) (lf 15704883339) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 981870486713958428) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 139651667968054) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 1130496976098770982) (lf 3162383) (lf 3162383))) (node (node (lf 711652314142883974) (lf 128655343837242) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 96111964126363120197550110) (lf 14630469684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 1035940077366984768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408193) (lf 1130517869235929162) (lf 3408193) (lf 3408193))) (node (node (lf 14832345237) (lf 1144034161180262490) (lf 14832345237) (lf 14832345237)) (node (lf 12027736546106338197510) (lf 126458467762266) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114685671) (lf 1117012562409111636) (lf 17114685671) (lf 17114685671)) (node (lf 3473785) (lf 7453376395475658784780) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 702645114081869848) (lf 8560036929110215540756) (lf 286731)) (node (lf 14966841503) (lf 774704908015468568) (lf 14966841503) (lf 14966841503)) (node (lf 14027366537) (lf 11543429172) (lf 14027366537) (lf 14027366537)) (node (lf 679987) (lf 1144040757645852758) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 12483387450) (lf 1044936280029069354) (lf 614411)) (node (lf 1342104577880973322) (lf 1035911484024717336) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1513262256791076880) (lf 15302492212) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153058959936684220) (lf 138001058529300) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1543675923) (lf 136348502523956) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1026926278626246684) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 136354743648310) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 1130512369530224682) (lf 3195163) (lf 3195163))) (node (node (lf 12416393365) (lf 119860458774618) (lf 12416393365) (lf 12416393365)) (node (lf 12953575613) (lf 13691732026) (lf 12953575613) (lf 12953575613)) (node (lf 6913024067) (lf 128658162843712) (lf 6913024067) (lf 6913024067)) (node (lf 3178833) (lf 855785093397463048) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 83568521052171) (lf 7969849205141493235732) (lf 1335435)) (node (lf 15101075601) (lf 10201251864) (lf 15101075601) (lf 15101075601)) (node (lf 1486230763019452426) (lf 981886984891613242) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1728691) (lf 1130484879457419272) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 1867787) (lf 1044939579503476798) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 1053968766843273240) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860928987282) (lf 112162668757046) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249067233) (lf 1130512368188047382) (lf 17249067233) (lf 17249067233))) (node (node (lf 29139004497941) (lf 5771804683) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 1008892084881113116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 981896881435787322) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 1130525564072607792) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 126452897726548) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 126456722931776) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 123158993305686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440987) (lf 828743704692031500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 94568469200907) (lf 7969849206241004863510) (lf 9463472261)) (node (lf 12013838499) (lf 125354526539800) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 123156845822036) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 1103490769484300296) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 105564659515403) (lf 7969885257028256448574) (lf 1187975)) (node (lf 4228243499) (lf 94568469397532) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 1035933474257109046) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3547567) (lf 134702523777060) (lf 3547567) (lf 3547567))) (node (node (lf 85771907383428) (lf 112162668757003) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 14631141466) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 1053962172055109690) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 1103500669115629636) (lf 3408183) (lf 3408183))) (node (node (lf 156132597514252) (lf 136348502523990) (lf 156132597514252) (lf 156132597514252)) (node (lf 178126521409540) (lf 1917012) (lf 178126521409540) (lf 178126521409540)) (node (lf 8121032807) (lf 136354744336504) (lf 8121032807) (lf 8121032807)) (node (lf 3309929) (lf 7453232280287582666764) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1237127) (lf 1008892084880637963) (lf 855785095410728998) (lf 1237127)) (node (lf 1026915284114751620) (lf 864774696976515096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 5637586996) (lf 6376005711) (lf 6376005711)) (node (lf 9445854497302812229816) (lf 1103478675124649996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3288473613) (lf 3624304651) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1116978477548339228) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900407449987481624) (lf 15704162358) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293455) (lf 138001058676774) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 112163071459339) (lf 1253401) (lf 1253401)) (node (lf 140200686117039) (lf 1916980) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315920) (lf 105558888316992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 1130525566220091472) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 13893165251) (lf 15302656096) (lf 13893165251) (lf 13893165251)) (node (lf 17114685615) (lf 126459138850900) (lf 17114685615) (lf 17114685615)) (node (lf 3219847) (lf 8560262104693537964044) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 94568200732683) (lf 7305703368091958116372) (lf 548899)) (node (lf 12953313433) (lf 702645110525100056) (lf 12953313433) (lf 12953313433)) (node (lf 15638143185) (lf 139649520484404) (lf 15638143185) (lf 15638143185)) (node (lf 2007267) (lf 128658163056730) (lf 2007267) (lf 2007267))) (node (node (lf 1663115) (lf 1671307) (lf 936849889374634032) (lf 1663115)) (node (lf 102815948431523) (lf 981868287690981400) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206733) (lf 126450682986548) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884563509310) (lf 1130522263658627092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403094675) (lf 139646432870411) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 981896879422521372) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675210) (lf 139653681233974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 1130522265135022122) (lf 3326235) (lf 3326235))) (node (node (lf 14563877001) (lf 15302492171) (lf 14563877001) (lf 14563877001)) (node (lf 141300197744817) (lf 123157785346106) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 1117021363334217792) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 999900281473581064) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 981868290710913048) (lf 828747003898052630) (lf 7158066364012550996100)) (node (lf 1008911880251736208) (lf 15704719384) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 120410282221763) (lf 1144016571477246010) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 1130488177992351752) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 1917067) (lf 936857586492899398) (lf 139275)) (node (lf 103915728511117) (lf 102265050841116) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531270608053633044) (lf 1008908577555300406) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 1130525562327777302) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801155093) (lf 119856096297014) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 1053962170041843740) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034719) (lf 102260353433658) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195179) (lf 134703463465030) (lf 3195179) (lf 3195179))) (node (node (lf 102815008776339) (lf 136348770959444) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 1671254) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 136353133035606) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211615) (lf 7453151215494289850380) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000375941) (lf 85771235524636) (lf 855785094605422618) (lf 10000375941)) (node (lf 15235080355) (lf 1143997876691959832) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 139649520484436) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264484952) (lf 1103496267042521096) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302667) (lf 11543863380) (lf 8191327254005001420868) (lf 1302667)) (node (lf 12819243183) (lf 94568469659676) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 13690896438) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 1103492970386636836) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 102263641784378) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 16644407416) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612319) (lf 128658162794554) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391803) (lf 1103496271203270726) (lf 3391803) (lf 3391803))) (node (node (lf 10537361549) (lf 139646433148939) (lf 10537361549) (lf 10537361549)) (node (lf 13758931077) (lf 15033172054) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 15301525588) (lf 16712016103) (lf 16712016103)) (node (lf 3359091) (lf 7453250294686092181516) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9739988966106397196292) (lf 1116978478823964700) (lf 936849888703545382) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 9371810764144247308312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 136347495350324) (lf 14027448523) (lf 14027448523)) (node (lf 2056427) (lf 1103490769752735756) (lf 2056427) (lf 2056427))) (node (node (lf 5436219409) (lf 105562176487476) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 112160655458332) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 15301525558) (lf 16711884953) (lf 16711884953)) (node (lf 3227925) (lf 1130512369261789222) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 105558888153099) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299262110) (lf 12885426230) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179345) (lf 1144019866924777536) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342661) (lf 1103509466953613406) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 1144037459110920203) (lf 4228112407) (lf 4228112407)) (node (lf 14027382981) (lf 139653010145376) (lf 14027382981) (lf 14027382981)) (node (lf 139653682086062) (lf 128658296324180) (lf 139653682086062) (lf 139653682086062)) (node (lf 3408255) (lf 828744804740546580) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 83571943850008) (lf 855785094202769428) (lf 1204357)) (node (lf 12953297049) (lf 1053928084912439320) (lf 12953297049) (lf 12953297049)) (node (lf 1044953874766020804) (lf 11543412790) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 2023651) (lf 128658163105888) (lf 2023651) (lf 2023651))) (node (node (lf 1206973497100812292) (lf 1106006) (lf 8191327243009885143088) (lf 1206973497100812292)) (node (lf 129205167022243) (lf 1116976278525362200) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 119852807929908) (lf 1728595) (lf 1728595)) (node (lf 17249067199) (lf 1130488178931875862) (lf 17249067199) (lf 17249067199))) (node (node (lf 12013723795) (lf 105562176487478) (lf 12013723795) (lf 12013723795)) (node (lf 16644513944) (lf 981870486714220572) (lf 16644513944) (lf 16644513944)) (node (lf 9224371956382669815962) (lf 864793388808405050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 1103489672657010736) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 5772050443) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526449) (lf 136351925076026) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 119860458373204) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 8191327221019652587528) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 1008889888743620632) (lf 855785094336987158) (lf 2483101701)) (node (lf 2617548835) (lf 864785696656195608) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 13691617366) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 1130494775062216712) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 17046757502) (lf 999910180299456586) (lf 253963)) (node (lf 846773498580123788) (lf 10469687324) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775720983) (lf 1116994970222805046) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 1130507970409906202) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 15301959734) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 1117021360918298652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701903) (lf 1144016568389894202) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 134704671424600) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 119852807929867) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 1917132) (lf 15235342531) (lf 15235342531)) (node (lf 15638257863) (lf 1117012568046501978) (lf 15638257863) (lf 15638257863)) (node (lf 3342687) (lf 8559955859918876213260) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 864776894657298443) (lf 1044936278955327514) (lf 13221666949)) (node (lf 1351717) (lf 83568655515672) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 139649520484438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303956300009) (lf 1103503963624030216) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433735) (lf 119858311290970) (lf 1433735) (lf 1433735)) (node (lf 1433771) (lf 85765531271196) (lf 1433771) (lf 1433771)) (node (lf 66526426882073) (lf 15302492214) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 1103503965503078436) (lf 3195149) (lf 3195149))) (node (node (lf 84023517438318590189256710) (lf 1008908580172857402) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211743) (lf 12885426228) (lf 35738356211743) (lf 35738356211743)) (node (lf 9371954918371161129118) (lf 1144042960695836730) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211583) (lf 1103503967784779846) (lf 3211583) (lf 3211583))) (node (node (lf 103914386186381) (lf 125358956036107) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 16643981398) (lf 1630279) (lf 1630279)) (node (lf 15772442795) (lf 1008926169741606996) (lf 15772442795) (lf 15772442795)) (node (lf 3375481) (lf 972878683977744396) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188963496839159814) (lf 1409163) (lf 7969849215037097885734) (lf 1188963496839159814)) (node (lf 95668720124038) (lf 1035940074682630168) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198023) (lf 105558888153140) (lf 13893198023) (lf 13893198023)) (node (lf 2056413) (lf 1103509461450686476) (lf 2056413) (lf 2056413))) (node (node (lf 14026940557) (lf 5637570571) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 1144000075715231772) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 125358956036150) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 1103500667102363686) (lf 3227927) (lf 3227927))) (node (node (lf 84122774184073) (lf 125357210992651) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287591070) (lf 14630469686) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17248821471) (lf 1116998268757917760) (lf 17248821471) (lf 17248821471)) (node (lf 3260743) (lf 828743704423596040) (lf 3260743) (lf 3260743))) (node (node (lf 1302679) (lf 136354743648267) (lf 1302679) (lf 1302679)) (node (lf 14564335815) (lf 17047519358) (lf 14564335815) (lf 14564335815)) (node (lf 1144042963649282222) (lf 128657490919510) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 83571943604235) (lf 7969669061156398088212) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 286725) (lf 136348502523915) (lf 828753600833699860) (lf 286725)) (node (lf 14966579355) (lf 136355146457208) (lf 14966579355) (lf 14966579355)) (node (lf 15637995657) (lf 139654620758136) (lf 15637995657) (lf 15637995657)) (node (lf 974931) (lf 126459138850902) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 442379) (lf 936849888971980842) (lf 106507)) (node (lf 1400875) (lf 981868287690965016) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 13690912820) (lf 1827023) (lf 1827023)) (node (lf 2007261) (lf 1130496974890811412) (lf 2007261) (lf 2007261))) (node (node (lf 1712273) (lf 119852807651339) (lf 1712273) (lf 1712273)) (node (lf 169328347856916) (lf 1026922980091314204) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610379350219) (lf 1144037459110920246) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490073) (lf 134702523826218) (lf 3490073) (lf 3490073))) (node (node (lf 14563877015) (lf 13691347028) (lf 14563877015) (lf 14563877015)) (node (lf 175926223028272) (lf 16643981366) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821457) (lf 1053965470992695360) (lf 17248821457) (lf 17248821457)) (node (lf 3244363) (lf 7305586267904576503816) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 112160386777099) (lf 999900282278887444) (lf 1335431)) (node (lf 12953264273) (lf 102264782405656) (lf 12953264273) (lf 12953264273)) (node (lf 1044953874766004360) (lf 139649520484406) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 2056371) (lf 1103458883646619656) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 15033171979) (lf 936853188446388286) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 128658162515992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107586579) (lf 1117015860944044084) (lf 6107586579) (lf 6107586579)) (node (lf 17114587327) (lf 1130507970141470742) (lf 17114587327) (lf 17114587327))) (node (node (lf 1220629) (lf 5637586955) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 1116978477548601372) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304989) (lf 1053947878403735610) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 1130517867491098672) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 123154631229524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 119859653066816) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 136353133035604) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3277145) (lf 6124985642184786214924) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 10470088732) (lf 999900282413105174) (lf 2483200005)) (node (lf 6644129827) (lf 83566508015640) (lf 6644129827) (lf 6644129827)) (node (lf 8634058124478159274122) (lf 136353133461624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 138001058430984) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 11543166987) (lf 999917876880851032) (lf 647215)) (node (lf 3288719399) (lf 15704752156) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 981890277923356726) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 1103473179177041956) (lf 3318163) (lf 3318163))) (node (node (lf 702645114753925252) (lf 136348502523958) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107373) (lf 1671340) (lf 12685107373) (lf 12685107373)) (node (lf 105785658223678075989245982) (lf 1144016568389910586) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506485) (lf 1130517868430622782) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 126452897726550) (lf 1286173) (lf 1286173)) (node (lf 1459212463387459588) (lf 15033172052) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15503777959) (lf 1144037464345657440) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 85770967367708) (lf 828755801064947750) (lf 319495)) (node (lf 94569074278532) (lf 837753099346460696) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 102258474139700) (lf 1695823) (lf 1695823)) (node (lf 136904835801273) (lf 1103472078054785036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7600842271574581133446) (lf 136350985707640) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 125354794975260) (lf 4362477615) (lf 4362477615)) (node (lf 12691792317210438565912) (lf 5772050486) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211535) (lf 1103478676869480486) (lf 3211535) (lf 3211535))) (node (node (lf 83573018345606) (lf 1116994970222805003) (lf 83573018345606) (lf 83573018345606)) (node (lf 106115691405487) (lf 15033172020) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315920) (lf 128656552230976) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440961) (lf 1103500669518282826) (lf 3440961) (lf 3440961))) (node (node (lf 12684861581) (lf 1144034160575987723) (lf 12684861581) (lf 12684861581)) (node (lf 12027736550504384708614) (lf 15705260122) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772475599) (lf 125359358738516) (lf 15772475599) (lf 15772475599)) (node (lf 3506553) (lf 7969903243938975268876) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 10201653272) (lf 828755799856988180) (lf 548875)) (node (lf 10671595673) (lf 702645108377616408) (lf 10671595673) (lf 10671595673)) (node (lf 15638143173) (lf 119858310889524) (lf 15638143173) (lf 15638143173)) (node (lf 1666396739890462770) (lf 1026943874973302874) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155211) (lf 12886007872) (lf 855785096081817648) (lf 1155211)) (node (lf 10994520702000933650442) (lf 128653061685272) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448525) (lf 5772050484) (lf 14027448525) (lf 14027448525)) (node (lf 2089087) (lf 1130507970007253012) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 136347495333899) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 9371810766343270563868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 139653278580790) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 1130514568553513002) (lf 3244315) (lf 3244315))) (node (node (lf 14563877013) (lf 123158993305611) (lf 14563877013) (lf 14563877013)) (node (lf 106115691389105) (lf 12482936890) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 1144039662563606592) (lf 6913024035) (lf 6913024035)) (node (lf 3211601) (lf 891813890416492552) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 83572212531224) (lf 8560145015501272629268) (lf 1335443)) (node (lf 864778000343957648) (lf 119856968712216) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12175256455500754599946) (lf 125356809224250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224480056518695862450) (lf 1103464381204840456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 1867915) (lf 936856486981271620) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 11544002588) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 102260219002934) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249067201) (lf 1130514567211335702) (lf 17249067201) (lf 17249067201))) (node (node (lf 46731190542357) (lf 9328836662) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 125354795253788) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 125358017298490) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 1103509463866605616) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 15704162315) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644359235) (lf 15705047104) (lf 6644359235) (lf 6644359235)) (node (lf 1099005867796758692) (lf 15302492246) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490139) (lf 7010429357724455305228) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 94568470110236) (lf 8191210135125922136086) (lf 10000343173)) (node (lf 15235063971) (lf 1035911484024455192) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849541) (lf 15302230100) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783975) (lf 1130512367248523272) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302673) (lf 13691617291) (lf 8191246185913173721150) (lf 1302673)) (node (lf 4228243495) (lf 94568469413916) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038389123694614) (lf 128655745876022) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 1103486373316771876) (lf 3178761) (lf 3178761))) (node (node (lf 85772108734596) (lf 102263641767994) (lf 85772108734596) (lf 85772108734596)) (node (lf 12684992669) (lf 15033794656) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 9150566947541339553850) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424567) (lf 1130525565414785092) (lf 3424567) (lf 3424567))) (node (node (lf 1279038238836817932) (lf 136347495612427) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543875) (lf 16643981396) (lf 15369543875) (lf 15369543875)) (node (lf 197920146923622) (lf 1144050658485190776) (lf 197920146923622) (lf 197920146923622)) (node (lf 3342697) (lf 828755799320117260) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1368199) (lf 125354794778635) (lf 882806693175001126) (lf 1368199)) (node (lf 125355869642884) (lf 864774697110732824) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 5771804724) (lf 5302214727) (lf 5302214727)) (node (lf 9187586568371679461560) (lf 1130500272888872972) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5435957261) (lf 9328574516) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 1144000075715215388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 136347495596086) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 1130507971215212582) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 105562176651328) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117023) (lf 16643981364) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556769360) (lf 125357211156544) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178821) (lf 1103509466014089296) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 126458870415456) (lf 15503777987) (lf 15503777987)) (node (lf 17114652879) (lf 15705342036) (lf 17114652879) (lf 17114652879)) (node (lf 3416479) (lf 5682272796012252938260) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568201674776) (lf 7453277320681902964756) (lf 77978150488493595035746308)) (node (lf 15100797081) (lf 8043483061248158040088) (lf 15100797081) (lf 15100797081)) (node (lf 14564335753) (lf 102266124582966) (lf 14564335753) (lf 14564335753)) (node (lf 2007251) (lf 1117018066544164954) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 1106004) (lf 972878686393663536) (lf 1155085)) (node (lf 129204227498147) (lf 1008889885857857560) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027432081) (lf 15704162356) (lf 14027432081) (lf 14027432081)) (node (lf 17249067255) (lf 1103503964429336596) (lf 17249067255) (lf 17249067255))) (node (node (lf 12013707411) (lf 102263641554998) (lf 12013707411) (lf 12013707411)) (node (lf 12886417560) (lf 1008918477186793500) (lf 12886417560) (lf 12886417560)) (node (lf 9224371956933029675162) (lf 1144050653250650166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 1130525563669954602) (lf 3375389) (lf 3375389))) (node (node (lf 14564139161) (lf 15705145355) (lf 14564139161) (lf 14564139161)) (node (lf 17248559295) (lf 15302344762) (lf 17248559295) (lf 17248559295)) (node (lf 15369789603) (lf 1144042961098489920) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 1044936277747367944) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 981868287690473483) (lf 828753600967917590) (lf 1089541)) (node (lf 1008911880251703440) (lf 136349643374616) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 129206375243971) (lf 981890283426496576) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523817079) (lf 1103472077786349576) (lf 8523817079) (lf 8523817079))) (node (node (lf 139271) (lf 16644104312) (lf 972886383511928902) (lf 139271)) (node (lf 103915460010125) (lf 105563585773596) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531272257522401300) (lf 125356808290358) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1157564758855778496) (lf 1103509462121775126) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 46732801187861) (lf 123151745204235) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 9150593952646429409308) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 981886979388637242) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 134703731900490) (lf 3244331) (lf 3244331))) (node (node (lf 120407194820755) (lf 139647037456468) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 14631403610) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 139651667968086) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244383) (lf 7674512144379207122956) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074117765) (lf 85770967105564) (lf 936849887898239002) (lf 11074117765)) (node (lf 12013887651) (lf 837753097467379736) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301325) (lf 119858310889558) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307161192) (lf 1130517864806744072) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433739) (lf 11543429131) (lf 8191327255104513048646) (lf 1433739)) (node (lf 1450159) (lf 981879287236476956) (lf 1450159) (lf 1450159)) (node (lf 48934106603545) (lf 13690912822) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 1130514568150859812) (lf 3293449) (lf 3293449))) (node (node (lf 47832446984211) (lf 102260353220619) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356244527) (lf 17047060606) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144037465621479630) (lf 1144039662160953402) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440955) (lf 1130517868967493702) (lf 3440955) (lf 3440955))) (node (node (lf 14832345243) (lf 139647305891926) (lf 14832345243) (lf 14832345243)) (node (lf 15369543813) (lf 1867862) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 15704178772) (lf 16712016101) (lf 16712016101)) (node (lf 3391859) (lf 8191120057635816423436) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9739988966106397196292) (lf 1144000076319801372) (lf 972878685722574886) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 112160387268632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448519) (lf 102260219002932) (lf 14027448519) (lf 14027448519)) (node (lf 2056411) (lf 1103492968776024076) (lf 2056411) (lf 2056411))) (node (node (lf 9731940489) (lf 105557411659787) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 85767544553500) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007576) (lf 136347495612470) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326229) (lf 1103492970520854566) (lf 3326229) (lf 3326229))) (node (node (lf 1261056275853262868) (lf 981890277923356683) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1144019871287689390) (lf 1671222) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101321433) (lf 981890277923536960) (lf 15101321433) (lf 15101321433)) (node (lf 3162439) (lf 5460866824533992112136) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 1144037459983581280) (lf 6375596055) (lf 6375596055)) (node (lf 14564253893) (lf 15436906598) (lf 14564253893) (lf 14564253893)) (node (lf 128658297176238) (lf 1008926169741606998) (lf 128658297176238) (lf 128658297176238)) (node (lf 3441023) (lf 7010438369321756573716) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 83572212285464) (lf 891813891221798932) (lf 1335429)) (node (lf 15100780697) (lf 9150287705672744402968) (lf 15100780697) (lf 15100780697)) (node (lf 972891882010476680) (lf 11543429174) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023635) (lf 1117018066946818144) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 704523) (lf 8560262124484747264048) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1143997876692238360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 15301525556) (lf 5839167571) (lf 5839167571)) (node (lf 141304358756543) (lf 1103472078725873686) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14161207443) (lf 105557411676171) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261784) (lf 1008892084881096732) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305051) (lf 8043645209526441345082) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 1103490772168654896) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 9328836692) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559289) (lf 139650460008506) (lf 17248559289) (lf 17248559289)) (node (lf 15772442819) (lf 123158993305684) (lf 15772442819) (lf 15772442819)) (node (lf 3359063) (lf 8560262102494514708488) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 125354527219736) (lf 891813891356016662) (lf 4630585349)) (node (lf 2885984291) (lf 94568201224216) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 119860459044954) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800679) (lf 1130496974085505032) (lf 8523800679) (lf 8523800679))) (node (node (lf 385035) (lf 17046683659) (lf 1044946176573243466) (lf 385035)) (node (lf 846771849111306380) (lf 119857237147676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254343) (lf 1144016568389681206) (lf 65426915254343) (lf 65426915254343)) (node (lf 3227907) (lf 1130512368456482842) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840614172431630340) (lf 126452897726518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150619963546) (lf 1409076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 981886979388653626) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 138003608961118) (lf 3309873) (lf 3309873))) (node (node (lf 8043492070650799079562) (lf 119856096297046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 16644669560) (lf 14161633475) (lf 14161633475)) (node (lf 15638257831) (lf 1144034165810774106) (lf 15638257831) (lf 15638257831)) (node (lf 3375457) (lf 6272568601973985820684) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 112160655245323) (lf 828753601907441700) (lf 13221798021)) (node (lf 1315079680977813508) (lf 125354526556184) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 936861435992506508) (lf 125359359361120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905775456441) (lf 1130525561388253192) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695879) (lf 123156845821963) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 837755296490618908) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 126457528238134) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 1130525563267301412) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279848181766) (lf 1008908580441292858) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 1671220) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 9372062984415078187066) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309887) (lf 1130525565549002822) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230797) (lf 125358956437594) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687883331) (lf 17046683734) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772246187) (lf 125358956036180) (lf 15772246187) (lf 15772246187)) (node (lf 3408249) (lf 999900281742016524) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10268778629) (lf 1105972) (lf 8191327237512327004198) (lf 10268778629)) (node (lf 1035923583015338118) (lf 128656551903256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 981890277923356724) (lf 14966972619) (lf 14966972619)) (node (lf 2056381) (lf 1103464382010146836) (lf 2056381) (lf 2056381))) (node (node (lf 1187977) (lf 9328820276) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 7084387479601361141788) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 1144034160575987766) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 1130525563401519142) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462613) (lf 128655745875979) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144019321196232862) (lf 15033172022) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101305049) (lf 1144019866924793920) (lf 15101305049) (lf 15101305049)) (node (lf 3293511) (lf 7010429355525432049672) (lf 3293511) (lf 3293511))) (node (node (lf 1564831) (lf 136354743804024) (lf 1564831) (lf 1564831)) (node (lf 15638077639) (lf 15705358438) (lf 15638077639) (lf 15638077639)) (node (lf 860241) (lf 1117012562409111638) (lf 860241) (lf 860241)) (node (lf 1105931) (lf 8191029990041315360788) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 548869) (lf 702645113813434392) (lf 7674593213570546450452) (lf 548869)) (node (lf 12819095703) (lf 1144050653854679160) (lf 12819095703) (lf 12819095703)) (node (lf 14564335813) (lf 11543167028) (lf 14564335813) (lf 14564335813)) (node (lf 974899) (lf 136354743648342) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 1138742) (lf 972878685991010346) (lf 221195)) (node (lf 10994520702000933650442) (lf 1008889885857841176) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 119860458373172) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 1103478675661520916) (lf 2007229) (lf 2007229))) (node (node (lf 14027202705) (lf 119856096297012) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 9371783744745506291740) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350171) (lf 126459138850870) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522841) (lf 138001058709546) (lf 3522841) (lf 3522841))) (node (node (lf 119309428007063) (lf 13690912779) (lf 119309428007063) (lf 119309428007063)) (node (lf 21475369008) (lf 17046683702) (lf 21475369008) (lf 21475369008)) (node (lf 9445746397716005191888) (lf 9371954901322555981888) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293515) (lf 8191029983444245594120) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 112160387719192) (lf 1044936278552674324) (lf 1597575)) (node (lf 15100747921) (lf 13691453464) (lf 15100747921) (lf 15100747921)) (node (lf 1663051) (lf 112162669690938) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1130480481410842632) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 15033524320) (lf 972881985465417790) (lf 112711552835717)) (node (lf 97318390292645) (lf 1117018062114979864) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 139653278580788) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099733975230) (lf 1103489670912180246) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46730922074131) (lf 9328820278) (lf 46730922074131) (lf 46730922074131)) (node (lf 1414164371814629402) (lf 1144000075715477532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 9150449853951027707962) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 1103500667773452336) (lf 3211559) (lf 3211559))) (node (node (lf 87421711769747) (lf 15301509131) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 123158187999296) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 139651667968084) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359067) (lf 6272559594774731063308) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 1044936278686892054) (lf 4630683653)) (node (lf 11208532131) (lf 837753097467363352) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 11543429204) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 1130507969201946632) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 11543863350) (lf 1044953873154637912) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 1008911876090232886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 1103475378200330276) (lf 3449251) (lf 3449251))) (node (node (lf 85772108734610) (lf 139647037456438) (lf 85772108734610) (lf 85772108734610)) (node (lf 12685107357) (lf 1409108) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195727) (lf 8265123232001670463546) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 1130525565012131902) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 15704178699) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125514752004) (lf 1867860) (lf 178125514752004) (lf 178125514752004)) (node (lf 9076843046387410583718) (lf 126459139686502) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539297) (lf 7453178237092054122508) (lf 3539297) (lf 3539297)))) (node (node (node (lf 581639) (lf 85767678558219) (lf 7969759143044550311974) (lf 581639)) (node (lf 125355869642914) (lf 8043618169236979400728) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 105557411676212) (lf 5436465227) (lf 5436465227)) (node (lf 9445854497302812360920) (lf 1130494775330652172) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187857) (lf 139649520484363) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430800) (lf 1035913683047710748) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12691900403601495457816) (lf 15301509174) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3244303) (lf 1130500274633703462) (lf 3244303) (lf 3244303))) (node (node (lf 86871620378758) (lf 1144016568994218042) (lf 86871620378758) (lf 86871620378758)) (node (lf 106115691405471) (lf 1867828) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556818520) (lf 1117004870659801152) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506497) (lf 1130525565817438282) (lf 3506497) (lf 3506497))) (node (node (lf 14832345229) (lf 1144034161448697946) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504854511622) (lf 136354072559706) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772475567) (lf 128657893621844) (lf 15772475567) (lf 15772475567)) (node (lf 3539321) (lf 8191264172823892541452) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 10200743947) (lf 828759098391920660) (lf 286739)) (node (lf 12953313437) (lf 6862891440528599253016) (lf 12953313437) (lf 12953313437)) (node (lf 14564237449) (lf 15302230068) (lf 14564237449) (lf 14564237449)) (node (lf 2023669) (lf 1053965472737525850) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 12885426187) (lf 891813893100847152) (lf 1269899)) (node (lf 102816082665643) (lf 1116976278525345816) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 119852807913524) (lf 123709085573325) (lf 123709085573325)) (node (lf 210015244697694) (lf 1103490770289606676) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1812127763) (lf 136348770959412) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 112160655704092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1144040757645852726) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 1130517867088445482) (lf 3277083) (lf 3277083))) (node (node (lf 119309428007061) (lf 123158993657952) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575609) (lf 12482953274) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 1053968769527627840) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 936849886690279432) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 83571944112152) (lf 8191246162823429537812) (lf 1597587)) (node (lf 1008893188419813520) (lf 123155503644696) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 120410416455883) (lf 128655344107578) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 1130485978969063432) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 972885284000301124) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 10469408796) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531272257522516036) (lf 102260353220662) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17249018081) (lf 1103500666028621846) (lf 17249018081) (lf 17249018081))) (node (node (lf 29138736029701) (lf 119855827861558) (lf 29138736029701) (lf 29138736029701)) (node (lf 105016045559963) (lf 1116978477548617756) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 128656552181818) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 138001461477438) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 136348502523988) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 139650862661696) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 126457528238166) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 7231790286609372577804) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 85770967089180) (lf 8191327228716233981974) (lf 11074084997)) (node (lf 11476983971) (lf 128653061423128) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 15704883284) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654621749478) (lf 1103492968507588616) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1433745) (lf 13691617419) (lf 8191327250706466537534) (lf 1433745)) (node (lf 11879702699) (lf 864785696924631068) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1116998268757737526) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1103489671851704356) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 102260219002891) (lf 1237015) (lf 1237015)) (node (lf 864795044787617948) (lf 1867948) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140202833862815) (lf 9371927876426256826426) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522871) (lf 1103509465208782916) (lf 3522871) (lf 3522871))) (node (node (lf 156132597465100) (lf 136348770959446) (lf 156132597465100) (lf 156132597465100)) (node (lf 125907840311491) (lf 17046683732) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 119852807929940) (lf 136904835916005) (lf 136904835916005)) (node (lf 3285391) (lf 7010528436916257636364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 128653329661963) (lf 891813892429758502) (lf 1630343)) (node (lf 56628540137507) (lf 1026926278357811224) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 119852807667764) (lf 6375989323) (lf 6375989323)) (node (lf 9445854496202495295672) (lf 134702523580428) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3288473609) (lf 102263641554996) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 837755296490635292) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272217) (lf 139646433132598) (lf 15101272217) (lf 15101272217)) (node (lf 3178773) (lf 1103489671985922086) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 105558753935371) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866543) (lf 17046683700) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212113) (lf 128655746039872) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195205) (lf 1103503968992739416) (lf 3195205) (lf 3195205))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 15503843527) (lf 15705309280) (lf 15503843527) (lf 15503843527)) (node (lf 17114652847) (lf 136354743648340) (lf 17114652847) (lf 17114652847)) (node (lf 3359103) (lf 6124994653782087483412) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 83571943833624) (lf 7674638249566820237332) (lf 1106053)) (node (lf 15101075615) (lf 1026906487148216344) (lf 15101075615) (lf 15101075615)) (node (lf 15638077577) (lf 105564659515446) (lf 15638077577) (lf 15638077577)) (node (lf 2007219) (lf 1144039664308437082) (lf 2007219) (lf 2007219))) (node (node (lf 9887580933094851559428) (lf 688139) (lf 999900284157935664) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 125354526818328) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206673) (lf 136347495596084) (lf 15101206673) (lf 15101206673)) (node (lf 141304358953151) (lf 1103509461987557396) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14161191059) (lf 102258474139659) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 125358017052700) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029609626) (lf 918839889582620730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 1103509463463952426) (lf 3391773) (lf 3391773))) (node (node (lf 7969822186296669536392) (lf 139651667968011) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559225) (lf 126456320278586) (lf 12953559225) (lf 12953559225)) (node (lf 15772475619) (lf 9372062987713613070400) (lf 15772475619) (lf 15772475619)) (node (lf 3424597) (lf 7969849198544423469064) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 981868290979348504) (lf 7969741119849947774998) (lf 872488965)) (node (lf 1008911880117485712) (lf 94568200962072) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 129207314784459) (lf 125357211877440) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147495) (lf 1130493675550572552) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 16643981323) (lf 999907981276201030) (lf 253969)) (node (lf 846773498580123812) (lf 13691486236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48934106587207) (lf 1035930175722176566) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 1130494776270176282) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 123154631229494) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816351084699) (lf 128658162548764) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 125356808503354) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 138002266783818) (lf 3309867) (lf 3309867))) (node (node (lf 120409073901723) (lf 139646433132555) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 15034056800) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238713586335814) (lf 1008926176989413466) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3277151) (lf 7969660049559096819724) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 85765531074571) (lf 972878684917268506) (lf 13221601413)) (node (lf 15235113123) (lf 864774695634255896) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 123156845822038) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161176) (lf 1103500665089097736) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 11543863382) (lf 8191327260602071187536) (lf 1695883)) (node (lf 11745452199) (lf 128654404452380) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 119860458373174) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 1103496268921569316) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 981886982408585274) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823350956091) (lf 442420) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 9371981919621785370682) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 1103500669249847366) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 1008926169741606923) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 15435874390) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 136347495612500) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424627) (lf 855785093665898508) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1188959098322862084) (lf 1144000075715018763) (lf 999900283486847014) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 1008918476918358040) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14966989007) (lf 102260353220660) (lf 14966989007) (lf 14966989007)) (node (lf 2056379) (lf 1130514566540247052) (lf 2056379) (lf 2056379))) (node (node (lf 1187981) (lf 13690634251) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 125354794991644) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 139646433148982) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1130514568285077542) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853246472) (lf 1008911876090232843) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1144019871287689374) (lf 688182) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 141302345490641) (lf 125357211172928) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 7453115184498247565320) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 15705341963) (lf 6375858207) (lf 6375858207)) (node (lf 15637995717) (lf 1917156) (lf 15637995717) (lf 15637995717)) (node (lf 139653681889454) (lf 125358956036182) (lf 139653681889454) (lf 139653681889454)) (node (lf 3506559) (lf 7305586274501646270484) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 837753102634795032) (lf 909828289731313684) (lf 1597573)) (node (lf 12953297041) (lf 9371648634557661675544) (lf 12953297041) (lf 12953297041)) (node (lf 1044949476048404616) (lf 119858310889526) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 2023603) (lf 1144039664711090272) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 14630469643) (lf 882809992917844030) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1026940572009185304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 126450683002932) (lf 6107603027) (lf 6107603027)) (node (lf 17114783967) (lf 1130496975025029142) (lf 17114783967) (lf 17114783967))) (node (node (lf 12013756563) (lf 105562444922934) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 125354795237404) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 8265006138411358617658) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 1103492971191943216) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 119855827861588) (lf 50031738707987) (lf 50031738707987)) (node (lf 17248559281) (lf 13691781184) (lf 17248559281) (lf 17248559281)) (node (lf 15772442787) (lf 15302492244) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 5534689831825006821388) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 125354527252504) (lf 909828289865531414) (lf 1409392645)) (node (lf 2886000675) (lf 94568201240600) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 123158993928288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800663) (lf 1103478674856214536) (lf 8523800663) (lf 8523800663))) (node (node (lf 647179) (lf 17046790270) (lf 972891881070067792) (lf 647179)) (node (lf 846773498580074636) (lf 123155772080156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106488855) (lf 112163071459382) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 1130514567479771162) (lf 3252619) (lf 3252619))) (node (node (lf 86321931657363) (lf 15704580150) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224218816401005428890) (lf 1409078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 125356808519738) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 134705745166440) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539944263818) (lf 123154362794070) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 17047322750) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 125359359623264) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408225) (lf 828744804203675660) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 85770967351324) (lf 855785095276511268) (lf 1105927)) (node (lf 160531180961796) (lf 128653061439512) (lf 160531180961796) (lf 160531180961796)) (node (lf 990906280989769868) (lf 15705342124) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 141303956185305) (lf 1103509461182251016) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1433759) (lf 123156846174304) (lf 1433759) (lf 1433759)) (node (lf 1433767) (lf 112160655441948) (lf 1433767) (lf 1433767)) (node (lf 53332287332377) (lf 15705145398) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 1103509463061299236) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 125356808290315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 688180) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144036915530023070) (lf 112163071623232) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3350935) (lf 1103509465343000646) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 128657490919435) (lf 10537312397) (lf 10537312397)) (node (lf 56630687948871) (lf 123159932829786) (lf 56630687948871) (lf 56630687948871)) (node (lf 129207851638955) (lf 1035947767908483156) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424633) (lf 1044936278015803404) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10268844169) (lf 425995) (lf 8560262118987189125158) (lf 10268844169)) (node (lf 126455045701766) (lf 1117004867975446552) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695947) (lf 125357210992692) (lf 1695947) (lf 1695947)) (node (lf 2105589) (lf 1103472078591655956) (lf 2105589) (lf 2105589))) (node (node (lf 11879456905) (lf 9060401204) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 918836589034422300) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 125359358738486) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 1103509463195516966) (lf 3293463) (lf 3293463))) (node (node (lf 119307280507029) (lf 1116998269764829248) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 1867830) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1026940574693539904) (lf 15101305041) (lf 15101305041)) (node (lf 3342663) (lf 7674512142180183867400) (lf 3342663) (lf 3342663))) (node (node (lf 1826975) (lf 139653278654590) (lf 1826975) (lf 1826975)) (node (lf 14027382921) (lf 136354877866086) (lf 14027382921) (lf 14027382921)) (node (lf 860209) (lf 125359358738518) (lf 860209) (lf 860209)) (node (lf 9060122635) (lf 6125012668180596998164) (lf 9060122635) (lf 9060122635)))))))
set_option maxRecDepth 524288 in
private def p33176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199418f522b82060bc2914c7910ebe1b828f8c05902911b7e39b87b90dbd325616882f09647023407c82b123e12ba63ef8764949f093c16b82a49437286c5278c95025a2ba250dca1b025604cc5914a1b951a04d450d46c38f721b0a913c2d104f54896035811102c9488e24f84e122fd1b263648798a42f0b448c451dfa292159a6cac6350ca92f663f987a98fda1ea23efc7e10fbd1bae37580c6973319cc33b8b990ce2300c5ec836117051e863d087c50fed2f663398677173219d45f2867118062f6431f853d0d261fcc3f68753242d1e563f687949ab70bdc1824d1386fe19cc33b8d1323be356a689c6710ce6344c1a983611b29344e33886731a260d5c66651df86ba32e2146c28d0e6a1f6439491df244316bc2f8521f8c7e14dc349521d85ee0c0a90dc08f0ce619dc15182a1005a037c8c151a583f246920e1c2010385486617d8361064d485e19382f716d5485623c85f68de31bc43f586cea42703f40c08080a2034404719521188f20392907c4850ab548361d58014a417481c1be519781ea465a904c6710ce617da903c0e10bed48160c8838f01fa08b2901c289018e46a439947318fd21cc2900c0f5010147fe07080e306f947f633a86731e1a44f478551fb8fb21ca2368c7d90da147e633a86731ca244f472651f780c6031c8e9815e8ea31fc43a851f5820a160411a51f381de03ac8e486c51c4d1b6e3f586daa3e3015405551ef8112019411f91df05121c9c8f6c7eb0e6547468e88728a3d701948ef51dd890247728e6c6e30fd21b628cbc08d009602aa392c67d0cf6012c02681e88d8b11cc8cb46b98e4a1cb435c86c50d9a1df48e646bf8d7e47a637380c6a3cf031c37186e70d721afc3668779239b473403b51e58fb21de28f1c72d0f721df28f0c06500ce3bca8efc23f04e5465e04686750ce6465a8eec6750ce2157a0e1c08f0385476e08791ce80e701cc0018158a3b3024c8ebc47301c9473e8e780c68df71f6437d51d58ce62eb28e9c6fb23a31f6437351cf8dd244c40ac473d8d8a1cf28e6c00707c5472e04380891d71472607980ef1ca9471e02a82648def1fa437b51c582d602028e1c073231b031c8c686cca3830b748dfc06d04f51c3e3e7870ea37b19dc33881fd06f9466e8cd8724a37707b40ac51a583a646928dcc7e90e4946d60348080a34f469c8da51b78fd61c2a8dac67d0cee19cc15d82bf01220b648d851b3857e46c612482a4a35f11f42af47758fd21dd28d6c46900ce07c406386e30dce1ae435f878b0ef2122c29683e0a3571c2c8d4c7eb0dc9469e0fe86770ce20b4c1c88378a34b19dc33a81bf811e06fa8d1c2032305468608881608dfb1bf43e7872aa33f0564039919d8dee466e3f486cca3331fac378426d8cee19cc048826ca32f112c2215129812644a28cac6c50e59464e39680c70d8a1baa0e1c6770cea070a136c2d90541099e133801d04d9464604781c2a31f08fc13841c38232070a39cc2e7018e1ce48c6c7e90dc5462e03682dd2313091c13d5187a1d6194a8c2c01f006209928c1c6770cea43be04781c286ef18d4877437586ee037c1ba474f81c20de2365c6cb0e9d45ae8b58750a3030944129862ca2ff12c48bec7990cae1b2636487e4a2f7027c2315179833607228afd15f0ea145de3ee87418fda1d02363c7df0d8e1d941c0517581c615728b9d12b00651f062b3849d0f8245c63cb84b0a2df1904349476187060c3c3b087498fe21d228b6c7950fda1efa3a1c74307061b1c3b247ef8fde45ae3f8873ea2d3054c18747d78fae18328b3c7190f2f1f843cb47a78f4e1fc438a47058d921c128b2c7ad0f8a1d5a8b1c7f10f4d45863d3915f8fe21f6a8aec6c70e9a0c3a263c4c722b71e4c3cec7f10f39456638c91578fc21d0a8aac25705b60a7a8a9c64709b2054c26450fd8c42184c87e515186961a2a8a7c2d90539129624f84a5078a00543b687e90d6d453628f843708b1452e329856522931f7c3f087c0a28f1aa43345145893a12ba8a1c24b049244ea155c24905560a728a0c369067544fe03480ff010116161db8584a27b024c23d83b7088919be357866e867f19dc1a2833ea27719dc19f5139819a03442ab51378ce21ab489ac3490d1544ce06880e1045d44c63e786fca25f08240b4512d81ae0374019512b84960934316512988fa1112893c6490aa9449607e81fb030208b2891c48501c94486291845ea05f11dc88f4ffda0623ff425f902ea23f07fc2ab511d8d6219ba88dc64b0cd94466017814aa22f03f40fd8181045d445607e8069032202023d8c7e90f61444e0bc8111028908de2918462846308dc0668230a22313b4337510f8c5e19ba886c62f0c9219aa885c0df0465356e33886730cee356a884c10307360bc2883c48b0eea1fa43c5510585aa17e22c2c09308f610fa2bbc5850afe1a2a2b7c5770ade1a2a880ce5109f239722acc093076244022aac55901c21552881c1ff0af211dc2ad5101888e11cc21f50ff8a4e0d3434546238c46185487ec34b21f7149c34550f985b60a8287bc24f053943d6311861521e7148c34550f18b8a0a0a248c491092e0392877c65521db1a44875c7db21d31fc43f750e78c72136c32b50e5824206f2871c2df04f5438631d8656a1bf195c3038302a1bb0bec1a983248507093c16b8282a1b714b486cc4a109f5) (ReplayFast.packedGroup 6 0x479e07c91aca37b19d433984458126111265cc30b197146b603682d101c9467e338867324ad3d5633886731ea93b560f780871da93d5616f85f680433bcc0104f4d861601ca7a2cf451ea23c2c233929b1ea93d1623684691e1a4a6c7b14ee7858e0b347734ef38cea19c49348ef29e4b19d43388ef3890a157a76ac10f061647da736c2cf24b5293e06386e50fd61ccc1434779818e1b8c3f486d901351b1603682808d7f00dc04d428d81a20bc20cfc0872479008604380610cea19cc010819f051a024c89e847f253e11147ae8f1507623d3401e86bf1ed61b1473c80e90ef20b0416f8efd047e0a1c03b86d10e691de623f92088d7f021c03080f108d2482416082e11e8e07bc8e6428d833e008404380610ce219cc35f84790ef20b0416f82db1dfa3c5411f828c8ef346b435f472981de11b48f346bf833e3d9c04380610ce219cc7b580f108ce1afc07182c105be0b8416d8efd1e8e3c5411f81ef1da91afe33886730d7e17da373c46700c20eac1f146bf833e3d9c7b591bd033e120c7ae83ab01ae119c078808700c219c433981ef0d7e3c5416580c70dce1f643bc83e30b5e17ca35fc0610ce619dc52782a51dfa092416692911db9067e3948487033e0b6c16f82d50582038c06a84f903e2008404386750ce63d1489e86c5088a0e8c8cf8e6d00c219c433985f10b5e1afc7928ef28d7f018423886bf23f939b607780e91cd947f6030877907c5467e27c81f1010e018494591fd01d200dc23891cc9e8b0b6c16f82c101c601847868ef71e4b08fc338867305191ca60cf82e10582038c06a84f90cea19cc39492851e863d1422283a325291ca60cf82df05aa0b0407180d509f207c404386750ce219cc394919f227a11141d192211e49473694780c69e4b07c404391cd1e4a3d54077847123cd47360f8808700c203c4235929524ee3bca8cfc0610ce219cc7b18ef701e211ac11f8ed5a442464a394c19f05b6036c27c81f10e51067e33886730bee067c27c92690ce219dc23f837d1e85067e3388673242a19c4339929d033e0b2c27c81f10042021c03086710ce63d8c078846b018e1b9437387eb0fb21ccc3bc85f71ec611ac06e919e833f13e40f880870cea19cc0cf8ed5012611fc0138444a33f120c7a8828700c208e4009823f07c6467c77b4ed589f207c4043819f253e1ca694991fc833f3d8c2358ed4804306740cf80210e520b849068f468e5349a43388677241a0df47a3402183360674043806100421ca4243927f05820b8493c927501d200dc8e68096a35b11e490447298042021c33d86750ce61ca4049847f088611141d183b108c6025493f82c105c249e48d69284a4ff19cc9418729804213e493486710cee3d0c170837c804313e433a86730cee0c8c39480250042009c06d80dd054a49fa906c0870ce219cc33b83231e2a024452782db253e0a9477e8f67047209241668edd0076483490a8f6aa41b0184338867301e2119c8c980c70b5e1b942fd87eb09061aec9068f5ca53b11fc2fb528388fe49ca394c4f9033a021c33886730cee0c8c94e92830122293c16d82a504724a7c7a8872908ea17da94fc677012219cc16d82a5006219d423f84448e53018433886731ea23d8c77b848301e211ac1668728a53b0c8c27c819b033a021c934806108e24a4c243810508f24a6c786928b012603a401b80e501320b048e6529388e213e404392690cf619d43398ed5012611fc221844500620e8c1d88463252603dc94a80e505b63c3a76ac0610ce619dc7868f630122293c16d80f11da94a6e23c92998ce219cc94bc2db0bed4a5604391ad81e246b2949c6730cee0b0416380e5054a03e47814ed5854a3bdc12482cd1daa4a46063803b251f1b9c3688076a51b0c8c6a552799e8e3d1473884f924f14a2e78a8e691e1e13e43628f0c9d573aac7858f41021e0c8c0d246ed8dda031a944ceb309f23ab2943c7d90d794a1633a86731e823d1c89e84f91e854a0e8fe84f91e294a0606680df05dd49fe2228f0ca4fb1b443c751e780c2479a93dc6e3018d49e63628f42a4ef08fc8c952758cea19cc23784711e8644f47a052738ce217da8c9d19304e549c61a9835d173949be06f85f68e53031c37387d90e5209cc2d785fa8fab1fb43ea860ca37b46f47a3526586ae2dc26c0c6750ce219dc932835306ba353a662c6750ce219dc6628d8106c23472936c1531a8949ae1918362a4d3038406f920880f7018403d526780c200f403a519f8b5e09f2039c06100e61ee43968271001e00148cf407380c21b5437f8072a3a3474413b52658cea19c433b8cfd06ae32c2931c6fb0e1946a600a80c723521aea8d8c091236149161249244a4c301ac104816298eb04b40958c748ee31f643b8525f84920aea0b2c06b02c949760fd81628eff1d7c3bf525b811a19cc33b82a905414966328831aa4af0b542fb525583be444a8e6d1cd018d494e0b5831aa4a30154156924f84920992926c6e5018d46ae19180c723560682925c39b063d49260488a4ea48f2ba41c352458ce619dc04882a70545490e03080e9012e01d4920c6d10db948fe0878158a47b0c8c143523b894214b427e521780da485a91cc2d306f148be06f922ea46f022414352358cfa19cc33b82bf057a48ce16782a4949f19cc33b8a4ea4631fcc3a9c7ed0ea548be06682f0a45b)) (q (ReplayFast.packedGroup 6 0x84c8d6846507de1c423c3c10305a20bba39bc10305a21ccc178470b8206031c924806d004238f439b804b0e151cde0639249242e040c168867d0f6e031c924839b1e0d1c460c882cb03de031c92491cb0cea19c41148555247a1cdc3dc87110f0e4a9c2148eaa8f6f0af4176475b83f60392399c02107363912385c08103223c1a374c24704d114fe06680d10abd031e0638b988387024487c40c78386031c7a18ef31e8e13e479780211c8e34ac29f867d0cea0adc5a5453f81fa01a404886730cee0644695853f01011b961918d1319f114fe00e804b246a0a8a150c0910cfa19cc33b91b30541031e0e180210cfa19cc33b80c701220b6c15082a5003a009412482bf0dca14fc7288cfd1e6d1b9633980c705b619c4903453f8cfa070c33980c701220b6c33b82a1054a092415f80f7004a007477381ef010e4a3c0728479090a120c8f0853f0dca33f49538cc48dcb008488091c924fd14fe0108e411a8e3caa063c6730ce2031c143c0e124dd031e0e18ee703de021c01086e91ca23bdc7868065047e0c8c063804b222a3cda063cf0d1e4219f433d86750ce219dc15d8e7701d630ac1438c330e661fac37280c70a7e3d9c8818d808dd3070c65c86e90f6e30bc0258e37064619d433891031dce07bc33e867709f23bf4032870b0fd61c9c3ad89631a4a3cf48c78d2b06ba0adc6194d25864633e633986771a49258e03486750ce2440c77381ef0cfa19e41bf83a124d606440b389628e17021c3858733254530be33a867122060084880928a8f6f0c8c0e1867d0ce619dc15d8c2e8dd319d433891031dce07bc0108e3d1e063b8c78a806508de13e466286e900964452374c0211c7a064433a867122063c5408280871cd203ac06386e90f9e1edc67c822f0ac216042a08f1309720ffc7854cf98e4a445265cc1c319f232e477183231c4e012c88a8eea9c4f19f433d86770576360622f8c269973070c67c8f2500ca3b9c0f78cb91b020c8c11f8e551ed6119c7134e559972012c27c8e37a22a3312713c0871e5603cc5274d81809601a478a8d4789f2331467ec191240132e633e867b0576117c65c832319f934ae0279114998b19f433c83a1198933f633b8c26997319d433886771e2a13e465c4cf99dce07bc04380211c76395471e8e4100ca03cc2338323047e293a57ec19107360c520e1c1c301c2467a533c10708ea03923c1c47701c9070e33b87830ce6024416782a51cda19ec6c0845f14ce121424181c31d823af475d8eb715fa3a6c18584c519a9070e3c18a670906121433d8e6d1b02117c33b867301220b3c152867503863d0c7a38f4115fa13e475284c51b51299e33982cf24e5070e04381c31b0219cc3c18091059e19dc1528e6d248a0a148f092a11e8a299c57e8cf91dee3ab47a88f631cee3d9c166830b021e131407691f699f34a848cf80d123c2021c33d8e6d1b02117c33b867301220b3c1528239004a007492282850cfa19d4695810f1a8e13e40408cf903120c2c0f48e831cce071c5894cf98cea19c467e8cf1098a12ec29b8f5909de33e26a3cf6b1eba3b7473c83ab008203b404d8015250e1b72695c67b08be19d43388677251232e66958dbd06c2335a57ec02d004a05a2533c0211c76395471b8e27059a010407687788f071e0c0e1ca671d764a840e14a67a54249d24b1c4f925120c2c77e494395de0d7457e478397321e0c4a18a6700de0f6c24191dd1b020b5433d86751a8e03fc072808d08be258c942898a92c719cc33b832312c5299e33a92a114ce3d0c7a08f471d4a131427c8bd094cf4a8433b832314ce4a2465c8ef71ea23d9c18584c5195d299e33a8677198a32c469e8e9f073608a453381531d4532e63398677251213e465c8efc9d3f19d433b8cb124f23bf41858eb29a8f008433a86771c7638bc72391012505250e16a80210ce638f47848f0d1dc63a7c03480ff0616351c241894301c9351e74f867525423c2c78a84c509f233c23c1d19f00421e0c8fe8e328f0712140108d470f0647f472e4d47804247f472847839e1e3bb48e587830fd61ddc6a391fd830201ac6a7c1630036484a6a3c4f90906478424284651b0201ac010867b0cea19c433c86771c8e393419183ab1a9e47f46a3925b0b0d47f629b83e08f0713e424184650f0647f42148f40a3fb1214399870b06464a8a0bdc17b01013c3e0108e3d01fe01ac16a81811e1e039401481629e1f3c346c08f0f08ce3b8c03280211c7a3bb48e58485090647f406380ed1cd2012c90051fd9e1a3c2c1d58eb91e2a13e423391cb23fa1b92776d29505960b247765295a52a3c22953c4f91e794a9616a82f0a5470a1c007823f034a3bdc27c8efca54312148cf4f55890a3d5294dcb4316820d5c5aa5299811247da010c02117314a561668ee2a527040c07252918eea1b326c0c479233d070e0f981f71d66070c7604cc59b023312947c46525314a3633a867317c94a2e33a86730cee4a32941c323061632c2010c6730cea00845f2527f9b021ce293cc6750ce219dc6a78d470a6e34f2214c3ab085149de02d8144a4eb07bc0f88f46a3a3474406352698592463a92dc18502cd495e3bb92218fd61e0a906c091059e0392221c09308851b8e03080c70dc61fa43668077000a464a904c103045d399e7718e6d1ccd47f63f587830851474e06391d302b5) (ReplayFast.packedGroup 6 0x43de36786c104bd09d687b82749e4b08fc1648f24a33f01ac10380e4a32700dc03a4efd8af208d23e7c0591dfa1f3a8c7c037231301d48aad2410131453e0e38098a28f16442d24f2f859208fc08581591e5e1be2176c2d505d9450e16a82ee8eb701ac3ad514187220b4c915513f89ee0692897c32305961c243989123001e48da891c32303de068288ec2d305e10d9e1b380e4a2371784126859104d143f610590fca23317e42fb91118b2e1782886c3a507c13946103806b1ca1439624290e4a20312041f850fd85c2448a87cc5910bc143de8f183e6a1e3165c2e350e58d4a3d42871c70903451b7e01b80e90dbd40fe17b8324a05f48748b583249fd3033c06683729ed73f8c2d98fe89ecf064418a4f6386061d043b183809ebb16ec1f842798dfa09e27acd13100293d5615a868a8ebf1e0437686cd0efe01dc00383e08e4f09cc393872f0e421dfc3af83c907ca134c2e64f5185c217e27a3c4ad02753d168a182649e870b841b94f41875e0fc279ec23f0e6248dc19083729e6f160c3454f2fa3da0a22795c6cd1e4b1cc41444f21809e46d275dcebb0e693c561d283e29e2711d41f84f0f890603923c5c78b09153c3602a80f7056a07940554f0b8d4a1572784c6a505c20dea135c02d04d53c1e1e890fd0b493c0e10381669dfb00b40a54ef78da201ea779c0fb08a602ba36fc0990dbe0a221dac76907050ece1da83b30c593bb60f887809dcf198418b4ee385c21a6c1bd4edd8d5244326a3c23d1a8e0a2276ac0fd1d83062402691b48acb1f0c2b24ebd8222058a75dd1fb1d65299e13b87f1a3c60f8a3f6c01f22311de604287788fd701948c944a580ca4742251c4a309491ca604587288d73019c35c47e981e2122a214c08b08511f861668ed48fb3021492147d780de299a35fc0850d7d1f4e16491ee8fa3008488047cf80b209923e6c67722811f2e035912e8f9318bc888407780c201da03cc06100f101d603080748343021c0d0427180ca09c204dc08501350a2604482888347021c0d141a5810e06921f2c06707c90f8e03383e28857022c21543e180ce0f821f4c06707d10f9e03383e684eb019413a427980ca09e2139c06504e509de032827682bf018c0af415b80c6056a0aec06302b9056603181588133021404c442d811610b20bdc06b02f51ede0c187b68f8b1f843eb479f8fc21e7a3a6c7e10e991c5e3f687168d7b1f6435e46f38fb21bca3c0c7e924f51ade3f486b68ed71fa43c047698ed61da23acc76b0eb11d1e3b587468e3b1dac38e47078ed61c1a3e1c7c50f851eb63e287ac8f331f143cc471b8f8a1c6a3ddc7d10f9118363f8860c8ebf1d7c3e647b98ebe1eea3c8c75f0f211dce3af87728f4b1ee43e5476f8f9e1e9235dc7eb0d751c863f5876e8d831fac390460d8fa6183200ac6c100291af635e80148d771aec00a46b78d6e005275bc32303de0b2c1b14eb380ca49a2756c10f00c646ea755c0f5009646d2752c1fd24093a8e04891549d3f02448a74e9b8c5e451a337c62f0cdd3a16317911a855702441554e838c5e447221fc093087d02be04680ae8b4f18c42d34e7980da43c2220c093088109fe036827e84fb01b413e42a581220a9214ec09105390a7e048829e9ce3024487b42a381220a8a19dc67706751a9e33886a68ccf18bc33345158cea14522f0c6730bc1145e33a85168a3319d428c45138cea144a0b4c06b02d102b604680ac8157023405540b1811a02c20b1c06b02c5169631885a48b5b18c42d645a98c6216a22d5c6310b5519a631786688cdb18bc336466b8c5e19aa1a0c67706810cf633b833c867319dc19c4e6d811e43920dec08f037906ee04781ba8383023c0e0451b8cea146a372c0910dc9399e01091f8850701b41414e5d8042397272cc0211cb139360108e4c9c8300847204e3b804238ea717c0211c5d38ae0108e2a9c6700847194e478042391a72ac6ab0d15394617092109c8b01ac025921282c301ac0fd818302c138f60fd8e3780d605e48d04e278b3a00ca6c0c1fb02cf01ac0b34d4f80d607ec0c081609a8f1c8c39a4d2580d607ec0c08d4e9a27012c07a8069238933f60f78065061648fa67cc579205d0a2e044828a998b077c029814c997307fc2ba822e986715d411843f180de0fc2617c575173307fc2ae475d8f721d723c4d071061640fa039c1f300e51e1e3af87888e5b013c89f417b809a05ea384c7e90e11025e04280eb0082025a391c7d90e46097a361c0150d861cb213dc06d005a09ea388c2bd01f20bc2385c02f07b11b96339867724650206040819917310a060108e44810302045cc40c780da4622040c2811e5e0a0406386e50042391c07e924900da19f433d81911a56020415b804d00961c940288e8d0e1639c2372c0211c8e03f4924806d0cfa485c3c382bd009602040c88f2e85031c4414086e48f6f01b492e42818f6e031c03680fd0cf20a0433e83a10322020400e90e28f6f1c4419180c70cea19dc3db8b9092c7091c39b47b780423d54880473785be46fa388c0c724920a040368f07004238f407e867d0cf606446958081056e0134025872500a23a14734870b88c2071c56842818e161b9406392490e6e1e1c036867d242e0af402581030102064479b80c700da492438587370cfa485c3c382bd0096484c0818081244e08e41688281011a))) (q (q (ReplayFast.packedGroup 6 0x64047852103d2086c0a44927a2860e8247ec8fd13b214dc4f348fd8a5a14f44fa48df82a64112467c80b119e035c0698557011e237c42688db033614b482c48cf8d62202c47e86690cd6249c467845b81260234209840d08b5249e28f88ce92330c0431648fd81ae034c049808f0c3a19242ae851a91c7024c0468926918f02340148019011e05240f448c38a4e117a45cc7dd21c1206699c88c711a60bec31d88b911be08a440c481d8a3a207245cc0930122137432b87dd119e22e43ea85890bc2238a45cc093011e126c24f926911b5202e40588b911fa222a40cc8c3102a0bec01480190122023c469814902660c1439f87491032235a47ec8fd118e4cf448c49278926117a48cc2fb0c76234c426891909a6235a48cc8c3026a241e18289038e8e1f9c32b48fd873623b61a48899811a024415d488185ea04ac182486385ea0c12413c36106ed208e3ee874124392076049808f0a92145a405d3390626202c1a58223103a2204189834b044602340148019011e05240f485270a42228417a8827104625444ae885382660c1499f8830904f214c41388a690a7356c44c81331021209e429882702662612429c8110e8a1e6439f87490122023c40c899d1063137c416c49f0961207604680290032023c48c881d11da24dc17b882d060a1d143cc8149124e07a426f85210962127c499482d8266249a40cc2fb1205202e189880b1062246440e88ed124e0bdc18287450f324d1c496480b9016214c40c81351059214e096812b11f9202e40588530266218a418c83100520c4c00c814326720244047882d12a223f417d83050e7e1d244ce89038c8e054c483830e90632124418888a906f26f40b8830b201120c601483130032050c06a802b237e4ce44188903106d26f67be81712055240e17d8091011e240c182873f13aa241c0a9830b137a066c7ff49079fe20c8c7f64903811e241c481819b02a63fb24eac2fb0e921d44193819b137a20ee3239168906f0bec0478819106e0c140cd873f1fda3ffc3a8830b064d20c601483130032050c06a80c9236a4ce40698093011e4d2428b85190a56126c418854906fa204417d93451206275418283610e8a3fd47be879902e212c2418c2fb1076220418287450f324b5c25884df106120ee41d934513854d2606980c90a3a08ba9a3c49d09aa12c29a2c64702a6135409684c922b612c29a1c4b126830c1499fc7470f354cf610d831aa67700640158264a673034c0148168a66f0d240468019012200ac89b9335a4660af2999c2bb01aa0324178523f88da48fa998c019005609a2365c63b0d9545768ae87f4a6531d1c99446cb861e195c36587e6a65f00dc03a92410d7d1d8631d82fb06a61d82996c6c909614cae06a80c905dd4ca63f38654a33b499c8ce8158a64f0b4498f532580ae02ba991c25504ae18b2990c7a90f7e159a98fc24704f94c762ae931b819a126298cc10709314c5e08791d2a62b022c2378780a6270b340fb91e8a62318f4348530f82064c360fe80e4a617040c984c1ff01c94c1e16782a7260b092414e530383fa0b4c1c883729e4303f47905301806e1f6297fcfb702e23e7a97ecbd909f94bee18a866aa5f3041407b8fb4a5ef00dc04c526382da498a97ac5c504f93d1e0238f46a5e7024416c80e4a5e312b427246f1895a1bc403a52ef8216043c7d046f18de204ea976c57103ce08ca975c11f21dd474e03191d2a4c7042c0e381ed0342498c0ad52e985d60d2405082baa5cf0b0c11e8288a5cb0804971c11902d14b86101833505b20dca96fc0f9015d4b768ab8764a5b7078c34552d989e219ba96bc49d09a212c296ac53725a7487c968c5670f861fda967c6b10d15051e0a6801b028d4b3616c837a85570b6c15552cb890a17e2964c0fb09314b1e35892c5862619aa961c6672583186c2d352bf8a62159a281c53d0a054af624e8795095d4aee1ab8328a57306c40f452b78d66161a95ac75522ae356a959c297067d45fe269917ea563147c21b8512a55f14840d88514a55b165401944ff8a6213fa8b8c087011649e424f91710f554aae31a8656a5530b641bc478d8e421e32953c7dd0cad4a8e2ca859300654a8626e84af0786118c243856ca52b0d14345528f95d20e0a945c22104220392944c13503994a1e1a88382a50b1d4438a5283852e0ce293fc2f706551a8e351833aa4f7021c04281ca865b0bec1b0832ca4f3127c280527380ca1df48f2919523d2002c139526f811a03dc072526b80360992934c51f0a31497602b80aca4b7110c22283b1046d491602c8268a4871b6c3bb523f875648f61f19235a52201da3c1c1ff020a1e0a919c63104d1489e01e921381de01da3bcc0eb00861de2903c04b0159481608c8d4ea403023c2a6854901ca008c0de51f98b2e17da8f7ce830cde08ca8f1c1f3061605628f0c11303f207440dd51dd81da010c04d51d1837606fc0908512a39707943454ebb859208fc191830b1d7547260fe8234a38b041c17751bb807601da713c59f1c4d46ce27b8556a35711dc2ae51a1805e045408b85c387e217062e085c30c590eee357868a87730eec1dc862ca147022416591aa949f02241658323149d33f68cd82728dfb0c2c67e86fd04e11fc63f8827288ab11540f380ac9e5f0c2c79747898f12428a1ccc39f07321a2a75dcebb246d) (ReplayFast.packedGroup 6 0x4f3e089814aa79b135c54153cb83f208ca9e4d2310d214f1e258860b06094f1629b9186994313742688ca0a14707bc8514a4f83de293a003c0f1000d4c4e0329312a63b11dc98e5201840a4802797c1f31e5d1bf616686fca343120c8d05373821a4dca9e1c04101354dc603293708d77019435d49e783e2279a46dc51f11b54f060768098a5db07fc976530f85a64c3a9a2c49d2689140e2508502a31f03b48c7419f8596067a9c7c46d08514dfe29093c0a5eb119c9c745f385a217ca2adc2050ab54a7e102937ea47b149c91e510985aa4422471c52311c53c2616f92f49d7f0d748b74eb984163c2222ac0f708a91afe07486be8f9b0d0c3e647c98d5e1f22726c08701163afc044929f1d71070633a8677038200bc33981bf01c2111410180808fa30364034806f1c9a19d406e86710fa2157c72e4cfd840a33f29b0c6a926c13a8e2ed8ea29ce30b5c73853c18362145a9dfc1b1277b1454315913aa777021c044927ea77312149dbc2db01c94ed68ac8304a767073409a89aca76349e44d653af8c3e0ce29d6c6c921cd4eae2e58654a75304cc9a353a78c7e1a3a9d2c2d10d894e8e016801b04d14e86123827ea73f16442d3539d81de1ae29cdc3a507c94e6607d80b0a13711fc16d85dd0be91ae684d86b8a72f1aac353539580b2052a67ec12119f94e4e11d82cd04e1481e07a9206a723166c01951878c6a461c347538f874e10b29c6c37d06f60d0c89d52e384064b8a2f9c5bd0d89156e23e850f0ab517c62f880e30be54e2e14b82b6a713015c055478d808603b423483a50f1a44343bb91e50e421e3c1e284df09151e3602180ed09aa13641e2878d091546a6043810f03da46a26f4c4d509b2136c6f449bf845e24cc11649a3937e268c26b8998937f137426989be8e471c8c36e538783a602b29c2c49f095d4e0e34790eb0cad4e068ca8272a6ff143c0de4845912a211409a887ca6fb12ac316537b826a26629bcc30b12514d360fa84c502b53b9e9a686cc873b0e74773537786fe0c629bac51f08bd1aee044823f0d754dce01f81c702754dc604282c501d61bb23e8c52b01ba03640358069004e008c33a8e2f237a460c26287d113714dbe2c785a4a6db15043dc8700a6d70d7498853698c72195a9b3c65522ee0c129b2c0ef058a1e048e986cd000601d29b1c23f0fd547ae16491eaa6c31924333535f9206356a9aec023002e05ac0a442438fba1d0443142418486090430640098ef6479489891e90012056a9adc58f0b4d4d661668f4ca6af1d04184534d8ffa1e0298bc6350d1d48f60548462a2b70e3c11a50d783da4c5a869c7dd0e820c0a7ccc0d901963e6284dc013000a48f27ccc16b04693a6e3248e9a9ec700f403a8157878e1c84367415582aa13cc0ab456ba48602621efc153209d05560aa848700de01a41ef842284df0bd47b1415582aa09bc2b583dd0d52199c1efc5d511510f7606e80d90ab909be06e80d926ad055e44d915b114505569ac856b00d63e64827815506264ce20aac56b00de3e6486a806d20fa01ac82790d711363e1c06d80d900be1ff4441815702aa0c2c867837b0c921aa4333934d0ba6102484d88af21a60b14077826f07be0f7401e91a89f371c841e24f999136228c26888949f0f01bc03580691f363e1c25f8f98a6b315ac9ac90c500de42dc0359045097e226a9acc0dd01b24d64354855ca6b3037406c866b26af19242ae5355846a0d2c1174f939f2641140b69024a3f3037406d806f00da192c8fc85c68acb15943fb535387024d463b487f8a69f1d04182456b89e6133c406889b114622542b587bf0f2a446c43e534d81b6032c1784807909e201a4a6c94d11de04cc40f534b8a421a2a9a4d33f1ab54d0e185881aa673203444d815311054cd6037806d22d3163c2e3515b9106203443e8895226b127488d915b22a5446e09992d6a2231a1c99a40078da61dec1f0800700e91ae635c82729fff189c31582589ff30d1419d4ff587c603141394ff18ee21e127f6c0d1019e1a942fd4f7d889e3c4e1d8843e99fb14348774a17a30246fa4fac34721f5279e27c81a493b30efc31649d58a1e16124dec11d02d1057e0f9815e931f11fc2ec83bf0881217e42f898f142e04cc58f498f825604d4544485f94962b940968c90900f201c4148135102d213e4c7884f0266217a4c7c12d025623e24c5c06d04fa00ac07249858f4e072a4aec67706861a2a4a8c6370ca524ce3599134921f1084789842491fb1814303934291cb07f497942ab855643e246dc43708c1233e2c788ce88631a04218845e89f714c427d48d7869a02a415d43cd879a0f54019470b80361c2a469c35d070522ce0498091222122b6049808d0032024415e911b1165222e0498091115a43e4459484d8c9620663588668902b33f403b445b9116202c99c888708b61acc111881911ae2054472866a902b213404980290032023c278814511a6205424e812d02a64d147f68ff90a5613e42be851711b5239606b80d50c9619242fc48df825a4d1a40cc81911c9116e40c845b11c9233e2e885a490e7243c09a887288b7235c40586b1119e237c295893711fa1924334866b08b624ca49bc093011e148428b4933931e14b44c5492d85921e0246fc8cf1016221c99c80d701a624b42ab821b11be204222dc52708b524b61a5808d0052)) (q (ReplayFast.packedGroup 6 0x138454c4a6b9ad6136c5354d7b950a136c6e74a719af613545384dd59baa136c546552f83621462a96c0cf019a0dea9b2c2d306f5426616d833c9f2f42648258f9720f640ac03181f502da4d92a95d3510d2154a632595288f3f12843cf55298d5e13b4a93c5d30ccd4bf631f853d09424bf434752c58d5e13c49625491893e5242a92c4f10629523e24f948ea7230dbc16d83388b3316649c847a18c7e054c75f87a10991323626b8ca11919548e26b84dd1b9d548626b84dd188d547e31c863b19e154760b5831c8f8b0bd432087c4a54f18ec953551b89c2134c54a479f8c8e1e7aa8cd33f09651e7e0a9879eaa2f087c072551589421e7e3cf84fcaa2718fc250853d25fa1a4aa14c2f52851544617a86470f89543e968869284d70164135550d8c7e190460e550b9d7e1fbe3f7946eaa13033c9fe55078d5227d2a82c38325bb4b7418255038e821c0aa80c6a9090a4f423cfc79f099153fe23f89d9088950ae246942a9e1f01bc78754ad8c9252b2a7ec52d0acd53ee1dc83f0a68304cc9a04a1785be285aa7cc5a500ba0992a7bc4f329eb17549b050eda1da195aa79c4850aad53c608e8164a9df1e7c86d54ed88fa110aa75d1990eed53a627983131d05539e29b9356a9cb148496754e389e60c52a70c05703d1454e250852d22a5537e1e685a4a97b52f428c52cda96644ec966833aa9bb44ec16c94db83fa0deaa6cc02d006212aaa39c13328e5529e01894a6a9af03442ae54d588fa1102418c1331061534e2709486a9a31adc3b683c6a99f163c2d454cd8a561a9a8bec4d31b551c3e31d917d270900563878014a99707a407b80aea9930f3c2d550df895e1e6c3cc87470fca437aa63c63b0c6e33a29f0c527014a4f82a62c6410d21530e293801f014a0f5ca2154a7805a12aca5354c1a9660ce2a5fc53722694256082917a80e7410c83a8f91212a408c85382cd061605b407780729c1718d470554bd88fa1572a5dcc870a5a3212a5cc33b067a0244a5954b7811e024419e54b5890a447aa59c2fd05fe00caa58c08f011a07a270ece1d295552be0f480f70469510ea218460a95b1aa497d54ab8d5a0da435354a987621102a53c6310cee0bf42ca862ca3b7018c8ed54a58b9e19b22b2c53709ae159498b54a385e60c0aa50c19906754d4e9a98690a74f14f49d3549f8c6227d2a4ed41f06ba4d4a8c3c53709ae461aa4dc1990a0152662798e848f8313443e054818a6e159a3cfc79f0f554f561a193d50d5a52028b0d1610cb150f6298943c9c1718dc31c8e0aa92f18a419c53b5a3be195a0e6c2f502564ed40e65495824a218aa49c4d71ba952462508c468d8f1b1c32a548f8942375aa46c6890a4a06f489d4dfd893a37f28bdc52722f5522e09984b093eb19dc4fa52a785ea1f5495354898a7a37faa43c133281d52162968e08a90703dc0554a53825a294aa40c369275d12d69a084b4a8ff14dc347547d836e0dc428a861d0d4d4f6612d83c327b151ee17a86450c194ab62d685a707ae4ab2a12d4251bc951e626b8c8ca7db4fb496b54778a2218b2a3ac0df0459434e86990e0a8e74d049d4470782a61e6c3838174a8e3134c679546f85ea0c0a9dfc521068e4efa4ecc3bd13b151b61a192cea8d7134c26e8dfea8d318543455467893612caa32c4dd28c704d4a07546180aa02b2a2fc4d316212c6626b8b18a8a70bd4a294d9989ae3662a2ec2e3056d516e26e940ea8b311cc2c3540f91fa503aa04c35d2811515e43191770ca5515609a88fd2889514e12d83029c3b187c3e647c18a6e1f02703ce071c3951461db847b08810ed61da87f8a75f4ebc353544f89a62caaa26c33f0672080c0de50d385ea434aa25c0a7057551268b392d6a52b19dc94a5447873646d41405445a2c2195aa21c44508e6118aa20c0e106f545262b391490ca550fe0178444a87b14dc6fb543b86924b3a9f5c35327d550e635493d0a86f066c93f5435859e0a92a19c02d005e0a940718444a82f037c0709416a863080c1bc542f833249faa16c02f003e0522a15c49501c950a60998304877718bc1dd542785c60e1a923d2470cad509626b8dd2a84704cc9114e0789a2381aa10c7410c160c0aa0fc64106ba1a42a0ec20d01c94a8629387dd0fca1e543e192a0a2d745ac81f541b86ae36548af903ea83311fc16d9416877f0efc1d885a484af095c12485a6a82f0a940188444a7cf4f9c3fa4e0189a638024a8c5cb12a150563f78690a8270f44467541187861692a07c657278f1f743a08795278d503612d83c30b55502e8698658a8131d0c43153d586d24f529b7c5cf26dd4d5e31e868e943f04d40998a1ea4c713149315161a6ae1f7227dc49f09f618d48b05407826a218c96e8386a80b0e1c5748654a2ff12748bf5403803e09a28b0d1610ca9500601280db05494ffe17582bea7ab1ab49ea52cf8c5e4b3a9fec0df04694fee8a48658a7f349fc8b5921ca7ef15b43008386a5a714dc268835725a54fd609a92d6a7e7124c2768586a2ff04d48bf53f187a216aa8bfc63922fd4fbe02e84628487090c87053ed8f361d1c43153eba51e43829f4c3d704c616aa9f3c7df1b294f960fc80e4a7c7455c43153e187ae118a9efc5b3230d4f7616782f0a7b7208c32b53d9896a4f5e99f8308a7ab1a9c326909aa7a7033c06682a5005a06ea9e8c6490d4d) (q (ReplayFast.packedGroup 6 0x556e8ac8d5aaab30b6c9c8833d023e06f2aabc22b2a9d4a3e9478654aaab04ac4835553885e144aaa8c3a126170b54985554f86da0dac07252dda5ba523aaa6d0231f2205b4821554b857e0af417482a4a7ff14c48b75263813a4ffa82bd0b520863f6c7c890572046498c8625549811a024c2305547811e024c28c55458c3a187c091554381ea02baaa0c1fd255154fe2ca82610b4d095e12b82a4aa7b07e48774d97835e04fc0f44d159a2a365aa9dc033035a52e2a9cc357282a4872a9bc4e31b3954d604780912275538e04994e2aa67082c19d4c89835e32229c1c5910b4e4e0ca98c05d0b494f0602193c0a9f318a412594f8aa47080408c8162aa17080c877526b805a49aaa71c3b10065536e085815aa93f0b6415251a3806200b433a90ef2346038486bd1bd01010ef61de843e8e871d0c18141a7834e07ec0914d5d898a435a68acd5d06a63452a47c3570705507629084a9035e5074a6a8518a83b14843f78515088206bc8964dfda91e37f46f14ddb83561452667cddb199d4f9e01c8074a4cb2e1c5ce8353175d48c6918926516e54e0e2c885e1249e169a779c0571de517ee06780d10bf548c61ae8361171143b631a90ec9a4f18d49c14ccf9a4e0d846674df586ae1a4c918832893e312bc9c2849d1be9278e4f889e30a5a2742536c9b509a22742535ca6b14d94f260f4820d21dd4f1605488c2a77b0d5c9e48328a66b0d5c1ae8caea4e30c041d9517780b6052268ccb5f09a62d82660cd1906c233026edc35d06ae32ea6dec525077536ce08a81170c5936a633494e30ccd35c609987c09acf03440708234980b0864a0e495b8a4e11823f7c5210a25193e90e835722d516e64ad853712a513ee4118d9487bb1fbca0f43678b220f742d382610b4a01742f083b106ce11fc049834d0c6219cc27d85210c9e1a2c35a85b90a42164431886730c96179c99a862d0066045408f81e90a2a07fc93745b986ce16442f083dd0b4a169c02e826109f614841d8864f08fe024c2fc80db01be00cc0d78c0489f70ec423f8dbd087d0f761ee83670b22178423f85a309f64dbc2dc80270ce618c41a686b50d16149c2c885e10a4210fc0178261077a246227dc5910bc211fc2fc826304c20d9c2c885e108fe024c06d80df05aa13ec290843d006606bc2548c058aba145227dc34d0576235c2c885e1084e009c339843f005e0ef427d4a7186ae4c4227dc2610b9218c4180862d0c6613ec32d81e71ea913ee46b825b14e213ec5f38c051ace2e145f885312a1513ee32a87dd0e824874a378cb3196232f427d8cac94e32db45b28b6316de13ec5af436787ba29c41b34c8989521452538c8d705aa088417843dd869a0af415b809d25490d9e01386730c620d34292868b077616442f0847f04b6098413183670b4a0ec421f864f07ba2d745cf8b7524e209ba327c47f01261874254803301b64cd42fc43dd869a16442f0847f004e149433983bb0c621a2c130826306ce16941d8843f07ba16bc2f391bf062e17fc83c87d321150d9e23f809306ce10f432784a90066036c2e885f88c9f10f423f80930b2218c433983dd0bce16e4316830100464a2a1eec52508fe024c2fc80db006606bc2bd851486cf11fc2c886310ce610fc01783bd060218b42dc864e804f0d3414b8367004e06c429093bd1d720cf2013c591052e178423f8ddb087e009c049834d07ba36a46b843dd8b220a5c2f0847f1bb610fc1d885a5004e024c53885d1069a17e47a880cf07ba0cf2538ca7106ce18c42c882970bc211fc6ed843f07620d34339868b0d6a4dbc8828f511b660aea538cddb14e2164414b85e108fe10fc318834d0a4a19cc1dd868b0d56009c0498dbb067a06646444ddb86ce0a5c6dec8d705aa48aa538c591052e178423f8093087e009c5388dbd05aa4a2a6e6d3e7262d36f614b85910bc211fc21f834d14e2009c04982bb1b6636ee170928a9b67074c19e4a718b220a5c2f0847f087e009c6d98a709b6f1a843164db3869a36a604e8d7b82060aea538c3670b220a5c2f0847f01260d345388d718bd603941b88d7a94e319441a686310d6a4a541ee833d05c2536a1eec34d03520774072839385aa0aea1b3c591052e178404986311ae20f741c982970b22178423f8a71069a024c3398367087e009c6ed8365067a06640d480e505d20aec0ee943b191336ec6d992fd1b990e4e31882970b22178423f8a710726187c049852727d2235c21a9137296644142e8933486cf322414b85910bc211fc04984270c6210fc01383b10b4a0a5c1a68a711bb60d9419e81a901ca179c70585c90ca61f743d481991ae20d9c28092790942374427f8dd886cf36dc6de93c51b510d961b28366991318c46b882970b22178423f8a710726024c1ee8c8927d210d44d194b287bb29c41a681b10a424ef419e913707ba43f2644c6311ae20a5c2c885e108fe29c41c982f3069a024c21f8027076216ac2d2825b0b92233c6ed8e0b0caa45dc6444ddb8bd60da40728d7b83520cf2646d5231bea134c6ed4c898ca20c0c6468c889ae319cc29289328727024c1a6833f067206a40d8836501ca009c21f949f0726235a538c34d013a0bac15d4a6d94e235c2535ca6b09a629ac2708a6c952735ec26984e11525375600b802700d201bc1ec841c9b9f129c2204d6b8902108a54ccdd509a6) (ReplayFast.packedGroup 6 0x12748a287d5078616242d5883c8483090413c853b099e228c9b488bb0a6e133c8ef481b8592351a402c771078d14ee12082790a762744267897125561f9c3b48875070514ee120827911fe194427a84cf1332503c9bd821b10c909e644d88a304f2242c488853702a909e629d827904820eb4451806f00da01ac402864705ea054c40d81550a6e26d424e813322363fcc7fb8fef0f26199430685890b6a171c501481b84f220140a980dd01b21574451806b2ae2494c822480584f205ac81888a3128e055229dd35d04f1130e31f915d243d09e613c824109e622d213cc8051145090606e80d90aba0eb4451806b00d2241c120819704f2130c29d88059082210c0aa453b89b25532261c06b00d2065c4e5882f0cd61ac47cc427980d601a40cb8279105e138caa6427980d601a40cb84d72a9a210c8624241920e037406c855d114601bc036806b117614ec31a880525561f6c87489150a6e487c7c390d520fa413c7fe881b059a130c9ef810b03e605b40ac824104f1245629d88bb100a4aac3ee87950c6a228c06e80d90aba032c47f8d2713c6266448d882f026608bc9af84b1038a126c48a491b93324aac3f387690fca1f0c3ee879500de01a42b6940f090e4dec20e88650786086c25789710936523c48a4805934614ee45188bb0a76226c29b84d102aa26ba29dc8bb120e037406c855d075a228c035880511fe272c0aa853b13322484417813312363fea490c80301b60364065806d00d601a496382f106f621d47cb491b81b2032c036882f046a04cc1c7902b26f24022402c8a300de01b4035805f0a6e05547c390d520fa413c7fe8805007205b408589af098618fc29b85670f7e1ef43ca90e90482451490f83a51eb2478a483c90713a2244409283ad1146008c00b8a6d136a052c0a492d70f361e643a387e513a2037406c855d01b6356c4b3834726d2281c0aa92c713c60dec95781b10c560cea483c0dd01b215744518023002e052444d853702aa27ac0c590c4875b55d41d689a3075a27ac4e548f3a6a2523a1d6c61b114623cc1d681551216241c4a289af0ace1efc3a0879528de246c8a246a38c3e18740d892af068e1a8a48dc3c304b616ac4fc490791e60eb40aa89ca875b0eb447989071146036c06c806f00da246c4e586490c960dec4a389c513a20d7449090a7219641ec32e85b321a124861d680d9019613cc11a491b923623cc45a491b91461924ab94907914625fc0aa8649130214dc4b848f3875a241c47986330c3625c448d90d304b6195c3ee879512da45141e185ab12f1245643292af12a5241e31988a30cae1f9c3b483870fca1f0c300856c90eb25c41ae892890ab032c06c8234903701b4035907d0616413a3f8c5dd088116c63a985348997066c91d43ad875a228cabb863313464ed21d6c87d114655dc1d684cb0b62226a2dcc13510c516c631984d70cae1f742d885b911291b2e9ea85128b731e5496b821b108916c62d884d709c620ba2d8c52b0c66195c3ee87410f2a16e436587f110ea206c42a89150b6121d640388628fe324a4417886505ea16c2365c6330c3e036401181bd0f9a1b2c17b87f1105e16c443247f18a5a1fc449745b98d5a0d2c2dc8875125214b449748758d5a18cc1a585b90fe220bc4dc942313311fc6296815310651b2e4a9852d12ad16e630787d1269514d617b832689970eb40fa887d114655dc31989e30996274436585b905ee1fc442184e30a6a241a3f8c2f709ee18cc0b589a30cae241c3ee810b29b64dec3a986f9236e068c90c89288d97228c26589e30a5621f4abb86330c3a4abc432894705ea4dec4d189068b63138caaa44cb914614dcabb84d710fa186c9b487dd0e821e542658967243a096c4da9145078616ac4ff44cbaaee228c26b93690fba1e5429b89e30a5621f430e92af10ea132c96b89b4899704d44da43ad91460eb4ab9957710fa0eb426589288a6b04cc4cc44cb93a2278c29586330c3a0bd44d186570d961f741b087410b724abc432937b10c50eb644d864d10fa228cabb863309ae14d42d8893d05ea4da436587db0e920c441d6849d13550eb6166879d0996090430683ad0fe116c6451852d2aee135c295887d0c6655e432b87db0e921e7426585b105ea0c442da92a68b6318cc26b86570fb61e7426587dd0f2a01b4035892f122a24842d89036924318cc9fa45b180da01ac30685b1207224fc209840d229a24829fac5b50c19245630e82f7122a4abc42a93f5124555e624e8894aaef55d445a5031914655c406e80d90aba272c4f589af0046005c420814909ea04cc8185575914655d40aa49e39146278c29b85311371210e4218537105d55d6324889b2ae714dc45d5571940e14dc4e54947925214dc4a3556f8ea60c92ab6c4dd276955ae037806d20de131483b532da65a194aa97c2fb06a60c3295ed2bd0fb94a0e1a2928293d7268c4d784d113d51b0e11d86c327254fce29193f2800f11a4003495b8152256aa0cc5212a5d4f0e2ee9418a7170d149c540eb81d64f0a976c0f725d94f4635493d09913148464451a38cee468a8e7c063239d20de0b68836a5b70d2c96d4f3d85923cf2004c063001155a60229567874a12b41e4556580ea0014139556385d60ba40725341a7520bdc9a053d185c24f42ab0c19b09f9557e09a8d5aaabb04149085179a2f2))))) (q (q (q (ReplayFast.packedGroup 6 0x18c4ab355b5a44210aaad9c05b0295559e1d89566ab6318bc18fc31f1d1156be5118a29026a2822ad6c62f2b5a2f142698bf0ab5b18bc26884d7179954965e38bf909a62f52758c4bf09723ac27adcea91eae3a3c7ad8dfea603120c1f84f2f889651426bec62f062e3cfa590d1d300122bb600883e095cf199ca92866894a70cfc101833894332864590813315cd287e50f8a5315d935cea7c826699670d5c1ae8cb29a8b05b47974d3b8ae604140ca839703fe08d267bc11f037533be6778d3b06a635ca4e1cd4519ee0d4c6be444d889a141480449a59fb64c047c8499d933a134c26e89c2933b267426b89a493c3563c4f055ab893a134c25855a981260244047833d06821a243158518a2bf43848af90dc93531384a07483f907e13844d455a78a4a3952429c2f710a543c68788ebe940b459428049fd93fa563c50255a582da406a96ec2f725b9568e1e89548ab43157428e8518ab3f0244047959aab3b024404783450679566e1a1833cab330bc415c5597806200bc1805401857a0afca00920c9d7700bc25392691d76144aacac34505520b4c89d820301c939563388e54ab270d14ac982932981564e01981b92971151e21785470a255646017829705fe43e419f847f037210faac7c091012643e2ac6c297068a4e2cac5c2bd01f202b2a95c3572a56523aa9ac47f1ea1291629592b0941b291452c81351419533609a8ab088b7185c343802b0122006404695352222116a6ffcbc10c5e2f6ca6684dd1bfd56262d785d6ab07143c88f558181e203bc79154cda99a560c10e9580ab0f18ec994946eab0b113c92e55838c623272ac0cbc1026a2aeaabfc7750f4555f694885b0a7031df411d82c5270155ee11d9579858a09caabbd29100f155d62b08498aae71dd43b6557188d2441e88385b0aacf113c1ec54af8842108ca57955188a64972aa1c3f307fa3d3a2b5c0ed0ad616c2a99c103057d37fe3188dfea4cf03c4933528f8c764a3a575cb2502662baaa80c163005a09f2a72c14f032d21ce09286850d0e18bca58887313652a5e2708a96a99b18bc5158bc109c22f6aa57c0fb01ea108aa54c0472acd51de342861501ae551c2ab4f5b897e12ec7ad545da0f2411c18590aaa8b307e49044e1d83fe07e470e53f586d25404a1c83430d5a55429efc35321ba0e04142945ca05f0bdc81753b586d20e829cec293067d4dee07e822ea61712149855379886e4dfa9afc2052a653e16030806300ce3e12012c0310056009400e834729814d761239244a62f14c498b514b8c7214b48a553518a3a14940de534f8d120aea7f8c3a708563fc41e352c98096550a938d0d707620202387c4dd0e1d131e8a2849d098d494e33b9477227548ee14b833d067218a408f929f0bc1486636d80eaa3af044c08b85149b23024416d955c9a470b3413b4a678b660b345334ccb9b22348c1b08ccaa39b0e6c9524157807a0e9c0ab91cb81d201da8c0c5f10bea457624286a6a2b70b6c152511b8d5a553c35350f1a6a2234a86ac1050b0d43462fb90f10bf141f61048441005e05a283dcbf90e47172c5fa404180821c8c075415b821e056a827cdb3028540e608781a2a06f05ac0b15031a6460a72815c203066a4742804c47d1e253ff627b81bc9fef4c8c74f4fef838238ca7cbc5b30d713e1e1d5846d07c53d6623994a89d7708140dd4d478412059a64ac089010e3f0a568cfad1f3e3e847d28ebb1f4d29b6018802f24e1281e3b986e09407013c2d2826893ff0d346de49f98b1e173c2d342d7849e0b5c8df49e381fe32524e8c1fb295d271607e8234937311ec1db83f0936b00344d5c0130fd5268e16a828d2209267e1d894d4930310dc934497f8a3a152428a497985be1b124b8c133269d25b62a394590a25259e1a185150a3211f41d883652971255e2dc8ad08d931b249b4495388fa10fa3d9c541034646dc3d949478ce64b3a49fc43d0a2524f62e28420925f0174a71492188964b2248dc4d3257a4aaa48ac2c52739244614c828f16a1241e0fc808f020a475a477c1f9037521ee0f391ca90eb075c0de485580c24732427d18104fd20f6048808d057221ea419c1f50976536a414c47122191ffe23484bf22191bc604882d701c916c623683ab07c114e608c929e875300e4378432783da056a187c39507161a2a13cc5dd252d04c607d8473089602b400f843e824f16c43b14015913609041d68015024e05543548edd0a561a9c06c80cb22b5049e42a88a3110604c40938153002a0904036827906d20c6c122d0750616429a098c4d709b22102093c01500d60c6c82140159106191c12083ad1146036c06c805f099e13d40aa86a90a5614e429686a706a220a40a9830f0ffe23e424e883306e623bc41e82fb0e961f543a9879525ae4514098812d024e0ea419383250346091400a4833875a03640658874861f20a40a986a9075a055429586a706a2228c296864705ea0c3c3a587410f2a446c4cf8863075a1aa40aa852b0d4e0364065884f1066253443ad4ab046920ce29087d101b60364190837306964b3a414c155114614b43e8883310aa20a41a594e490cb210c6ad48299052205c40393ec90874cfc96b483d8d5a1a9ca55835111de0bec187481f86a2533213cc817108209e440f453ba87213d213cc2f709ae18e49b487dd0e821e5490e882904b6) (ReplayFast.packedGroup 6 0x94c7ba92ff07f610047da8fbb232a570a8e2c00b0949465616a802300520004949513f8e1a47ec11f830b04e144267d581830002059a214c4650906121423f8fb11f723ecc27c842894cf4be407249e78d3e18b23c3c02300520004073820901ca11e47da4727854a3fe414f40c1858200b48df80c08e27279c7d940c1804600a47d282cd058a3eb47d480c1261d1bfe35293150952157a060cfa5059a3eb4160800101820df423f8fb309063ec41d584851f720b247d382cd1f5a03140848321066a3e8427c89e70e261e1c21640c188fe3ecc2418fb1075612147dc82c91f4e0b147d482cd1f5a030405e82c1021200b42f4829f054a0a9c19083351f463e8411d89e70e1a1af401d95ca8dfb1a842ed862c864f00c498042779f563eb40f98f9f03de3e8408c80010306058a13ac2d52421003e8848faa801300241f04001801e3ed4000846b2ba909463c8848a8003003c7da8209000209447d281eb0e4e07e40fe8f751f423eb404382cd0dc5082607895ca8003572c000825125de3e92000c5af04ea3edcae383270002082213ac2751f6207ac1fa8faf007a215404595d084eb533c0078fb508d209447d2872703f207fc0fe8f751f423ee47d680f1098a1f82007d5cb227e533c0078fbb04ea104cae3427584a23e9418595cd0dfe46541288fa5061607ac06f935927263acc0778fa31f4e3ea415391c4801f09447d281fb03f207f47cf8fa11f5a0c2c00795cd0dfa44c400286d300f1003e1288fa5001e07ec7cf81ff1f7207f47d6827504ee3ec213ac30b0b661314533801304e94bbe166913e864f09447d281ff1f7201ec36686d10dee4c4c7d6820704063e7c7d084bb25de0c9a104d5c704a23e9403281eb2386021c7d0820104060822ae9d3230549003e05c81ff1f7211c47d8800f0d9a01ec13bc3fb2b8d08266aa8fac801f46e438480c504a23e94ae985af23d609cc13b8fa70472003c1048f9f061644fe0fe8fac841307ac07080df040208247d08fb908de3ecc1db85dd054a1114190913eaba7574caeac1ff1f71574e23795d193723ecaae7c0ef2b9557360fd81f91f3e3ab47d055cb84a63dd28e6c5bf04f9094606f91bf048e093c7d38251019a07e40fe8fa106823eb47d58323239a0ae45a055c9a7363ebaae3c1fb25fd57161fd8fb4a99f07ec7cf519b85ae02247d34f59854e0bba6c6c0f110a92bf60818fa88f6f081c0b4425d88ce0e9c215425384a63ec4393825d1f7657147db8f591f6a102c7d58d2b222a007400d87b71f3e12fc13f94cf17a9094e393848304a63c22393cfa504ba3eec57e8fa90e4e3ec41ff8d8c8e4f466c12e8fbb2b8a3edc7ac8fb508163ebc1d285b3058a03f48da8f21006a3e8c11d8726ab8b09747dd84152b8a3ed212ec4051f62568412e95c6ab433eac8848fa8aa03058c7cf5205898a16a23bec1f503e23e7c7d092050efa3dd21f3c7751cf20a0c7d885af07cd4c5610586a50bba56842af518ba3163e8a07fc1011f6a03fc7d484051a3d498603480ff01c946b604482cb23d10ebe05c80c308d2119c2358fb11f663ee404989b926160ebc7d4457388f21a942b9855ca35302e406192f9020611a4233846b1f523ec47d98fb9075e26e27a6c18524c1347e3018fba8efb019c7d480f3007601dc366877d1f4a0b14242847f1f723ecc98a81f503e2347a3becfa901e600ec03b86cd0eea1df42d7848508fe3ee47d985b1098a12e47cf8fb7030a54023bec6e708fe3eca360c0fd25f23dd401d93628b5305a47cf42538056091c7d186c1049e101412983f90b521df48d68faf00923e9c11c825f0e3e1cc40fe81f91f5a067c7d0477d85722d3a360c253049e096c07f82b9080a0fe42d48b4e84bb3d347d282c500ce10642088fb71f5e0e947d58d2b222a3e8c01a841704763ed423480f30ffe46a43bb877d1f4247b4360919504e20c2c7d6825d071e4b847d34f4d85be16f413e801d1e99571e6928f9eab8b2bf4ae1c6031f514d8e078807695fb2bf47d54f598b920f6c24384cf1eb2106a8cdc1911f553d660288f4da22a3eaa6f2c08926c5355e7d392e11f41347e68f8f9e95a3111c7ac48158a1e44f22e0cfb50b5e0b1400586e308d211ac7d883af1f71002e000800b10290ebe2d781ff090201bc2e28fa5058a222c568878301ca3ed407e8f750b820ebc7d945c18116119c37143af81fa3dd42e28fa50b5e07fc7318e611aae3eb42e08f9f075e0c2c7d78d232336489a6abc0fd0b7607fc24086a5185e1574212822702ce0eba568c5bb1f7617bc0ff84810aba15e46c643af875e17147318e61089a3794a6a89d50bba355c5684de580de16ec7dd888b26163ea42238d8d8c063ed26abc1ff05c21a94187837a8b8305a44de811b0b8135567cf92ff1e9914d67d581830a69347e9728fa08a6b07ac0b3425d847a097491b92b50a69345627084e31bc9343e1ab8b8c9997332c6ab83531a1d333e6868d8d06a63552663ccc719920d846904cc786ba0d5c65a4cb799960d741ab8cb695a7333c68a4acb998e0d8468f4a53868a294a51bca1f1521282e5058a3715a604cc5654a37825604b46044a0b947a282c09a8a369bb714846ed55c19c92559c72746e98c621ba2adfc4f51e7556de0ef95b6ab7b51945f555bb897e37faadcc05d07b14cbe074932eab6f014c0a5556780ae)) (q (ReplayFast.packedGroup 6 0x12147d98fb901160eac1be800b000207d47cf825301fe3dd42d8877f0dae40dc03d432785c611fc7d984851f720eac0458067041211940058001048e093c7d18fa705860c9c1bed1e923ca48141f0432781c600043be427b864e473213ac00b000212fc2d44273ab9e002c00086d104e5068624395cf0b8105467cf81f31aa9041e2c885aa801f003c7d48fbb1f56104c7db81052b9e11e40a882751f4e1b3439881a11f4a0b7c083427584a63dd40058001099e09ce03d816b02c64bfa0d0c00b000246e475981611f3e0c2c7d682e1071e3cf20a8c2531eea041423c800101220b6c6c8875b00de3e7c7d884131f6e4bfc25f807b252216c47d9909b0bba16bc56895c8820f000403685bd0de24c7c7d392e71f4503fe00580010972058c0c28fb68183041c13a400b9cc63984017800b1f6205447d0811f02420304232847108da11a47dc8fb31f6a143c22285d90c5a1a7c88140c180163ec407f8fa50052008c0d08fb926163ea41298f75122a16bc8848f9f0182018c1be838904f609cc3af81f321ca3eb21c4c3e92b9e0e221f4c37d01fe3e948848f9f0182042417082db1f5a3e9c0f9830b25310df60d08fb906fa573c13d838985aa3ea21bec00b1f6244247cf84bf1f6e06847dc837d03e60d8c7d6437d86fa3eb4170827306fa3eb40d08fb9071203fc7d281511f4244247cf8063018237943f58fa704760cd49708fa3260e0dfc39c8fa8871316bc872437d80163ec48848f9f097e3edc07f8fa500c60304185837d04e647a436891fb07d216cc7dd85c307110fa606080ff094a3e921c4c4191ee90df61be808905b63e9a1bec0ff1f4a44247cf8063018247a48fd82db1d663e9a1b1c4850d4a30ba16cc47d2b0509ee01180290002039c10480e508ee3ed20d0c1a101fe3e920d0c1a11f5244247cf81f500163ec426281511f420304084800105aa1e1c13991d323ee05ac1858fad0722040c1b981ad045909ce0a88fa1005e00b4044808b1f4e09ec7d941a1ab96573c8848f9f03ea002c7d884c502a23e84060802f005a06842d98fbb04e602240458fa71f660b6c13dc47f0bba0a940dc844484e744247cf80c103ea3eac0058fb1098a04248e991f702d64bfc1858fad071e48b20d0d273136a0fa20a8c00b1f6244247cf80630182021c0f680ff1f4a0d8c7d482732b9e16bc0a88fb9098a11c4376877f13560fa20a8c1511f5a00a41b18fa90342008c00095cf05b206640058fb1005e006c352837d08da3ecc13c827a86fb05447d686a500520d8c7d481a100460004ae782d901ca44247cf81ed010e018c0608109249a46dc1be8321034a13dc29f415186c63ea407f8fa522123e7c185815086c7008c014800105aa1e1c94982d9a2123e7c0f6808700163ec403180c108ca11fc24286ed1f663ee43bf836284e744247cf81ed010e002c7d8806301823ea4ae782d90dda1dfc139847f090a3ecc7dc8363875613141f042739f52573c8848f9f03da0304043806305b249348f680ff1f4a09cc7d5830b1f5a06841b18fa701fe3e9411f80c1000248dc190838f06e50d8e0058fb122123e7c00081991f52068413980ff1f4a0c2c7d68fab06c63ee4262802900460394ae781ed0182021c03182d90dda1ee492691b7021200bc1c4868d0a8a13dc27c8fb30bba11121c4c0010bf60df42ee83210e250d8e014802301ca00bc00d86a51fda3ae41be838929661bfc89d42d9a2123e7c07f8fa504e60c2c7d68fa9034206640058fb1005e006c011802900021194238846d01ca3ee47d986a51fda177413dc37d29664e32139cfa90342002c7d88023005200041398fa902a23eb4ae791091f3e07b4043800b1f62030408491f7098a05668728fb882a30684ae780ff1f4a44247cf81ed010e002c7d88063018200b4000827b249a1f840ac81512442131425f8fa706423ee47db8429054a17747d983ab085a13dc2ba855684f7002c7d8802300520004139c46508d2299a0d0d5cf01fe3e948848f9f03da002c7d880c1021200bc00080e305c20b6c7d68fa706160c8c89f8159034a11c423684f71f723ecc22285eb0abd05460058fb122123e7c04381ed021203048fb84bf1f6e13147dc91cf02d6018c375875d249a46dc1b18151034105660058fb122123e7c04381ed021203048fb84bf1f6e13147dc91cf02d6018c375875d249a46dc8918eb702a307141bf8c3281ff0b7c13d400b81fe3dd48ca85af02b244247cf80c107de3e941858fad1f56002c05b81ed02a23e841c792e11f4e08fc13991b905a71b3403d400b87de3e9401491091f3e05641858fad018246542d78f0901fe3dd416980011f56002c7d4838d0fae3ed41048de51f4e4b847d080870dc5002e07f8f751e1246542d780c12b9e002c37142d385a60b647d48fa72b9e37921f7c5c5232903fe0ac91091f3e00b407f8fad06161cdc7d240ffa32a008c014800107de03fc17080e49e1311940ac91091f3e008c014802d00023c247d2830b1f5a0b848d480e4a32b00bc9804159890644240ac91310da6094c7ba91951f524c5497f83f5244e3eba98ad5cf00f5170e2e18076a5df484c2e1c00504e105668848f9f005e398c730815903da3e8408f81210b8505669778fad22123e7c0848023005205641298f7525fe0fec2008fb51f764c3cae152efa2123e7c08481f302b2) (ReplayFast.packedGroup 6 0x6ca0e4f4d8a3a52327a1c0ef247d3cf62a9947c9e2b4db4a6d4f0f8bc2120c9db4f0b81ee4972784c0f7270d3ae602c917282b707b40ad4eb78a1e44a2759c52309260f4422c4e79882e104491e42dd85ba1b12731c49d254139860ed9374861b1d341864e038a6e43c2286c62b0c3a52ac28687cc9bf31634a6847878d5a1e1a6f2c337289652ca6ecd1df26d1375e124915a9ba3192c8b4896326b5363631c956c9aaf10947a084229aab174c4264d3b8a463952691c3c3119d347e318868a998703bc8e14c9388f20312647c12d275a56aa619cae9291d30be2e99498963704d40e444618a3e10cc1e7846095fb17a4072855322352a766ec84e115392b8e2f08aa185b617e254dc08924052a2e0818234950f054c2e147878f0e1a9a533c3690f0e52aa50cca19168d29363568343276928662688b48940f134496a49b580860f1450380989357056431389809317208c955487589ae4da23fec357243d1fae24e8639265905462c88159020e236c1248055055a05423f0c5bd12f11f5e1e885ac8f0f1ab498583a08efb033ca3a475f94321d7c096813514991d7e545812b19251d7632686a68e6f3d0c353472b8eee1b3c1f080b900e91ca608683a88e270b346c646ff81c24c6a378c05900aa07a2375d2350b611b8e1a282972b22009ca2646c1822606f235cc11303f206f2352c0f70bf7014c05645c3825605d4a8188628b834cd466144fd8a624c8427e45a98bc20af423f8f7c8a97152c6ed45458c1e186449944a5866a33f2237c297068a0af2216c059009e065a1f4c6390c6e37e21f3c3e7163604ac64743e7825a04cc571427b9bd209ec27084e31ba10ebe239844b08850d8e049847d261109ee6f4827b1c050a7e249823684f737a426f8dd684ef4104810816d1f1d09d60fc937a84e309c45508a8f09a22a6a139d54d04e63fcc0b98f8284e705c40b78f7a84e3094ca8d8a8684a713749e641a185ea55520cec29b079a451a0afc2970bc1056621b85e082a302ac06780fb229a0a7a07fc0fb01550316170930c801f044c43a400b80ae538a001c5f10bf211fc2f04001800600040818fa9058e3eb41618fa7058a3e9406291091f3e002c7d8800f0d9a0f9c13a84c51f6e0d8c7dc400f8002040c7d48003058e3eb41628fa50d82462a005c00305863e9c1628e791f49000e00080cb00060ebc97c4003800244241298f7500164be40818fa900063eac1c792ff02d648b468f400b8006002c1c78faa8017000c8848f9f0016003c0fa8eb91f71003e00080e704a63dd4030878105a5002e04480871aad000e0008afd0002039c1298f7500c244247cf8fad03e6002c8f491fb0f021b340018fa506164bba001c2531eea000c01d8fa3048e000406791be800744247cf8fad03e6094c7ba80610002039c00587810d9a000a005d1091f3e3eb48cd8fa506162212002c57505b1000e1298f750002039c03b40018002000c7d8806f22123e7c0f981ed03ea3eb47d08fb9011e43f2000c00f1f4e024400280031f6201bcad0827b1f4a0b141298f752b9e0184000800b23d2022c7d9847b276d003e00295a104f63e9416282531eea573c030808923d2002e1298f752b42002c7da86d1001e3ebc0018fb107ea09ca007c03d26c5002e00280031f6201bcad0827b1f4a0b141298f752b9e018400084751116039416d8fa70112002c8f486d1244e0fcc7d7400b80063ec403784750002222c07282e104ed00160058fb92b4209ec7d282c52b9e094c7ba9109000a05447d680031f6201bc44590fc8017568413d8fa5058a573c1298f75221200140a88fad00063ec4037800108d611bc7da8fb305c24762002c0031f6257141298f750186000c7d895a104f63e942338fb3034226e2001c00b000200140618002800b09ec7d280051f6a003c1298f752b420b14ae786b8800705a4001400f8b66003a001c0051f6a568413d8fa5058a094c7ba95cf00023e7c7d580ff0b5e11e435c872908e23ecc7dc857902b20fa41858d230e5646e489886cd02be000c9094159800a3ed42bc84bf19f20b647db85051a7606540f48cb881ff00147da95a104f63e9416282531eea573c00785b30e523ecc84d8fa723d646e4366807b244e4bfc2038fae800b0f6cad0827b1f4a0b141298f752b9e000407f84690d7216bc0ce8fa701220b6c072806b1f3e05643fe80610f0247a442a875f0d9a47ec002807b02a609c20acc1f302b23eb20cec27b1f4a094c7ba95a1058a11a4ae786b90b5e0f6c07f800b047e12947d682e10a8a05647cf919f011e024c7d08fb303e20eac7dc8f4d04e61cd43c29237033a10b20acc1f502b1151613d8fa5047e022423482531eea568416295cf00c2002c000878123d21d7c36691fb00f609c40b581532a01129613d8fa5047e022423482531eea568416295cf00c2002c00084a50f0247a436691fb00f609c40b5830b2a0112960f984a484f70b7c13d45358af20b62193c03b00ee1b3439892e684fb06140b1427b84f63ed403680011116484213dd5a105c609ecae18fba84f716f413d8fb12b42000413e8327131509ee2df827a894b14d47cf448785ae485c15e4429847600ec87b936287df0b5478743e99e163eb2028c05123690e261678f5886fb11fc16a9260841311a478a40ff9f623e94162806704121194005800108fe))) (q (q (ReplayFast.packedGroup 6 0x36c457806d0ba622d202fc0dd00be4d84037405f8196017c8fc831881bb22bc06dc8a900da036c2ea88b481b701b445a80dd0b5e036c9b085f889930bd4a394359a1964132120c4d71bb1055617a916e81b30d3426440cb86b2017c0ca821d075a090418b805f01ba0364065862f26c2175433081550a561cdc4fa84991ba9132605482be86b70d74503435980da220c45a8845111a21f4a0488bb29ee22a209cc0b700e904be26986c925f101be18b805e80db2c3402fc8951bf2017c485805f025e205c03688a309de1c4a036c06d00be23fa036c49d09ba4da43ee87950962451402387e50f86158402f812f01b2032c035806f0ada1d8493386cf233208cc0e2918f0272042c0868fbf03a640ca02fc12f1bf22234035806900be0d6c0928137025201b44518015032e133c26485832532195c92387e50fce1f0c3b4856d070611ac07981f7058e0d643b08ee700e90d66035806900be200c49491d306b23e0a2c1cdf911690d661c1838706b2330a264c8b500df4a64ab6406d826e0494036806b0b06133c2778841105e18e49b4849d0fce1da4264852b0ec22004037956b206901be3fd806f00d61f44238903d26860e0a400c0ef248d1f4603a86d126260e0a3b0c06f00d601a47c184c51f19132626793690fce1da43ed879d0c7213241c193430aea55aa2c1d293108220bc31c84d326d21f9c3b4806d00d601a4923838305c60d44039435b825e37e4011801706b6160ca2d88a30e2620bc0a484d320451c4e03593068b0737e4097835b00d601a401189cb1082065c54295b7038a08744f589a486b7133ca0789cb108213bc45192d70f361d1c4318944825f37e444680d9019601bc03580690046005c0b5812f029209cc7cc822d0aea0d6c48589cb02663fcc80e84c520490d6e0358069002e05ac011814904e6133c1ad948711d10d6e0358069002e05ac011814904e615f42c184cf0fa243843ee8741285223fc0a98ea11fe61d844a683470d1504be0b5888d01b201bc036806b00d2008c00b89af11f20524400827323ea09dc4cc90e70fba1f9c3a087690706248c431815306b604bc81e8f83206a11a438949af9bf226ba122c24520854c1e10e8a849bf337e476e92ff89e613b400a4df99bf2174c06d80dd0bf137e63e48e9b0481162e2c58df8a5f3134c8a252efa196412a973c62b24c20a6c89d52cd80b65382950c677052e4acc19e861704163b8c3454a6786860da4a5b8a66a53318e431d8928965718dc31d8b80942f14f4298819b16551896314861f0c4a18ac50b85c6a52701a40358196a063178416d9030a4e73c0ca1c522987a216928edc5d50b59315e2ca82470b4d312ea908c5709a6312a59bcb3728c637b2590d2070a461162006c08f27c90026590800d00113f1e042808b1f8d433e04391daa19b18b4285847d077909ee1a283388137119c2459229013509c613d82709abb021c6ae50cba19a131425d90caa19b433425f90cea1d712fc87543c9895a011c1e452638cea18b4930c4a9094e00ca2ccc6270b31495e26984dd17a549360fe8232a29f00fc8a7513f8baa44fa921c1ff0b0d48ee2c885e715c548b6355939709c6161a910d3952b6616aa908c45724b9481623f815ea407015413451f7831e051a8f6c23f05920a228f3d5a51f15477e1a2829705751fc623f87f0a1d73ec492191dc9ddb02449dc4cf7810e3bb2583c4bb02b5291e101833319ed250e4a18a47160d387ea448e1e9047208c3294ce586d229861a1833894b74384875941e94b329646728a6109a6296a672c4d509c233d252cca5919ca136c67651cfa59a0dd28e6d30b0d4d472e1ba90a4a36f2df45c284dd16ed46a6886803d2aed3f4604480851fa1467e9c792570b610ed61da9310a09312e425d9048a337117c9c48458a32b02a4a21519384b648728c8c47f1e25049e0cc8126a3174cfc4165173840a06fa8b2d16509fd45be31d9366a27f0f448a346098a56159a2dbc6090b6d448e2e8935aa2131efc3b18383103e159a093c1270705440e1e88106a1ef11fc21f4c9986a60beca824b2783fa1cda574c08d05710de61708378946f0e0c5748d94943f287c51b8b2702563262542c017004601a45425067aa3e4d9a81bc18303f62baa7ddc1351f7531d6a9f94de961b194418b4afb98ca2bbc09a8cac9287291c4a14a858296065a523cafb148e2c32524c23d0476419a523c36115e10f9e1f38a85026a2922507cc75141e291a575d0d5045929469a4882c943b2874575812d0256325a50eca8f143a04d452845998246166257dc35706a62bea7f6c4e12a6d3eeeaad8b1a941f3eec5808133141d3eee09a812b14c53ee69f1871885970b341659064999f263c2894307a67e0c1a663ccc7199d1ede08d87b699270d848b744e3820a324a129c4e304a515ce10585729f6f18fca3f4ebb88663aea7dac34524753bf60ff8efc92db14744b64f59805a3d627d9c34b24c5151629185449f6311a4886437d81260df213ec1fb04f9151e28e85469f5f02348f34fad8ce627fa7d5c0e923253ea606994769f4f00dc8e5492188e6248213cc47f04f120ce0b78832905312e44144fa58d5e4fca352c1df0d491ae60e886b8992b021464a4201840246427d1c0fb2aa13e861b795589f3f0d1ca9d4d5d88e235727bac3492a9520de03888369eb3) (ReplayFast.packedGroup 6 0x470e30e9396925348f449493c4834f05940b3811b034d374653c8dad22a636e23fdc0e91ba106ce40e87fa805300a40d94023926e008a8a7c67500d5452e076914ea0fb03a497b4ff789ae452a47cc59311f13f1e30f93428b0714842c14761868a1d8275dc51f1d753bf60828efc9eb300bc7ac45938b264c2a392c0871f8d1b967fb87248cfb19f415f86e505793fde00d81c10cfa19ec33b8675009601348154d9180c2470a361c0650d852536aa3894c86630cc46c84ae78d5e2b9a37ec6710df930160468c049ba3010c8c447b383e21eca699c5cf1ba11bae01e86ea833b02440ce41a18c760682394c1730e5109b61368ff6963b11f483e43a982e60ea2542d59d150926bea5b89ae963318eca2b4a65963a137458c4a6394c6134c2708a6494c7298c26d8d32a79b09c486353438c564d0c4bf53c98d561524593cb27272d4ee61b49180a76f0f0c40353b58a42160c05185670a56008a5fecbf70b962ff4a098bbaa75b1a0c15b47fb8a921fea96fc2b125bd4e4e2e58ac2a71b19340a1538996ca1374a3c51b78ca246da9c3d47119cd4db631c863b19e54d7e81d81711f153b8e1018ee2a6b318ec31b8d069ad34874a378cb499971374a4941b7836e332c28b862b26bd332e0db851883670d14017801b135e23fc14781b301c932de65b8cca8c4b185c3124d01a8d65092674cd0109ba33a2698cd6906a634c2932d23124c947661a191d8999f147466752a3a5460ada9a4c0f705754d0e2a48a47272d4cfe07d94609c2f521470b5339aade1fca996c6350d214c863188d3aa637051c0005315970e4c4e8698b6ea61f48c434841b59c4e06d49344845aabe04d44228744999f189c2a48ccea61b0d3468f4c9f8c7218dc64f530b879e1692984d0f90bd210fa15ac63107a234ec15a829ea60f028422f52ffa21615346fc51518a4a1acc8a852e780624b9a97cc5cb16d14bce2e58baaa5cf00bc00f9260a573033c0718498a2fb13748be5261911617241e68a070b49495e92b9260a55b0fe44b19168963b513c58e437984060de2951d46105754a8631494f90b4d483606880e104652a5e9068a971ba54a66937919aa52714743454e1f9c3e383268acd1514614a2e29b8bd4a4df0334a6b52638a261a1431652619782135c5e252478aba081428c4a9d856e480c15d4a91953a134c26d8a90a45b089c062510b842a442a0a1c51d0285483626d84d3151147e62f785ed01c917f626b8bd48acb17f42b24307893a04d418384b0828b044c0a251f5871a4e2a8ecc365135d205e2938816a3a317fca4e51cf893e54646ad44c382a6130a403c527100d47362f285e701c945be15d912b2405446e07b9460912b135c44a4985930a1402543c4d9150d442e11380e4a1fb3e2c9978fd6a1cf033c88550cb81a20384116504d835226a281ec21f041e447c77381b12b35376635683911bb140aea9e81e89f7f52d43534f9fa8de096c7cf4fa18c9237e27cfd42701b13e661a680a9279120061a688009f1b1cdc0fe86a68e231c4415b4f83aa462742787cfa104560392776d4f3295501a62a48068802b00549734ee7802a3bb2006c01500193ae600a92629c4f00549304599802a1662533c01514cd37e600a922c9bcb005475c4dd9802a47326eac015239d373e00a8f0e98eb005463a4dbb802a4fd2271c01509c52bf600a8afc8f0f00543c34d91802a37920cec01503390d8e00a8362998700548ec400b802a002a497c015125d030600a80c0818b00540624c05802a5652586c0152a2d2a1600a9592940f005495149eb802a446a4e5c0151b2126be00a94c093530054ab149a5802a553a4ccc0152aad259e00a955c929b00544b34907802a241a4a3c0152615251600a8f9e927f00546024929802a538a1b2c01506c9248e00a942a92170054a5948ff802a52e247cc01525590f3600a83cc91cb005447248e9802a483245dc01525e522d600a930e915f005493748a9802a4a2a3c1c0150f05228e00a90fc81cb00540724491802a1242019c0150065226e9eb93a8912b14b46ec488d83324aca441c549256121f62a4897f1b9e145a422c7992b5521062688566905f474428b4817802a02a491e895b120e07a2406c381050a0b8c46b4807869a02a44ad81e9084e526a401c34b0a4e251a400c0a905791fee00a864d0bda36ec9cb43bd8bd20ef23e8c34525411d8614b949702bd1c4e389833513011c4e0ac859721c91b2e95893790c4e1982364c4850ab9198628f843702b240ac28b4623802a498449f80328bb314742a486270bb2144a2c1c34725710eb600a8e26828700542a4881d2459036e0c2816680d7147c3454069a956187428e86ca80bf147c21b92b10a2e188c25481ba804700549df92af0526498200bc10327b900560a1805f00d20c4c406889511360eb402f814300d20c4c00a806b0046005c26a81490446201c99c8ffa80d30eb406d80690029036e0a1801501b620321d6d2ff0285005602f81430d6200541d692ff0cd500560a1805f062600520a1c05f0286086c0a180150446017a0a1c8b50286201c43e8895135220320a1c05f04522254451887d108a516a06ec64101970d84a87406980be005c035806904e6008c38980ca81b713c438940cb8446050a037c507275d01b64ff822c80bf032c00a806d00be13b445a405f80be)) (q (ReplayFast.packedGroup 6 0x46dc7c8412f825e0cac2908107078619cc318834b0d161ab46718cd31236335200ac591020e19cc195812f28ae18c48a8801511fa152c1a685a92b4e0a1441348fd825e009c5a240158ce604bc31891510a960d34ad38367050a563c08380150656515c413cb7316e22d5ca0d8b868a973064195cbbb0a96041c195945724ae0f0c31d88270ca9152e195854b0ca2495c7c8454b825e2d142909457004e18c489b854a904f1f743ca94708a972e2c4138bbe865704bc4e49457168a04bc29286730c620d34ad38933004e18ec32a87db21d20d349878bae85f70bec19540158ce6454429283470362361c50992cd11fe00542a58dd487ab04d447e93c70ca504be0978cdf025e368c1ea94570c7619543ee87410b7204bc56243d596d604be1ea8a6b025e2ddc558946519b104be53583d5020e0f0c097863116ee30641a4947528b62a4c09a8af29527335c8e78caa94d70f545ab4957826a54642dc43d587aa2d7408394570c7619543ee87950e820f0c5d885b9162a13748a28b1087ab515c31d8655020e0f541e1812f0c622d744ab834928ea343ca2d82850fba1e543a9874114d616e4589945f270929ae6cd8d29286e2c3a4abcb5d28ae18ec32a87dd0e82255c61c4a6384260894a21412f8e1e041c1e8812e942310dc28f815f15c61214070882e93cf0d1414b85a892db19cc21b8159052a00cc71392692562047c4f3412f92da1c3c083946b28ea0dd41e1939f0ca20c5c3f08409082204bc82f496d8e1e041ca35958f0ca2418c26783d5142225b468785eb0bd22cd4344910b15d525b6267870f0ca20a4414a8e27166a14743558aeb12da442a508d0630ca22cd4a2b865128d61c3c8918b2b0b22418c32a87dd0f52041cac7935f052a0f34148939f0fc20c5c2088409099e51d433986310d563c2c295854f0d3e0dcc6d9905f142218b408d819714d629641a98a629423133c24d811d04e6065c5088a932ac2298a785c5871e16005ca3bc689057d51d6ac6805708dd3e469cf8107081a3e42a38cbb1270a2ed2a35c70f020e0f445a25463886e2b8c4e184792335418e387939f020e1944a318f918812104418b87e1217e3e44831842920e9518e3878107081a4e7a82fcf8b20d64294214905e975f1f9c3b487dd0ea62e1c5ce93df175d516e35989b2a8af17249cf8bfca89f147428a544d89b2520278ac1f51e29512e4918462927b16f449e42a39daa108a14ec29d05450326048808d01920354acc5443ab1e50f2396ceab0e5a0aeaa20c2d927a950f62f593238bd2039296fc05525bd370e338932322b529fe6e18da509be29faa1ac285084e43e22ccc6290b3145a61fa91689c0f381c6f74e01886e147c34c85169bcf38046f34c5784fe1f8462b4cb39966050a26dc25317a6136c5174b35a4ae2fc45ed84d117992cbe59a8b2509a22cba855c437055535168459027208e41e47ca8d45215550ae1b681baa83b17248a38bfca79b0b6c98251958a4e46528b3d16711bd2bae35581430a92187457581f90a2935ae6b58d56a5ff13bc97f537d8bc217ac982535fa6120ec487c429d8bd60a72781cf031a8e1a9a9a5c1bf040608143534ddb8aa6376a99ac3b326f9341627a93cc99d312145714cb38c3a47844bf48838b96341a330c6370c7633a22ecc5490bb2220c33091c2959734146598aca95a70ce41bd859f8672080c89d412f99de17040978ad2875b167c1d64d17a66a0d841ae8d16a66b32ac1ab8cbea53346ac94c4d8783621484253843d0a31354607194409a3719d49a54d059aa2361c1a98d049387033c06885f8875b17c41d680d5285517062e089c2861b1904348830d0fe917062e08361266a346a1f5c3b707d62b8a687d58b056d33be6778cc19a1e3302949d41d0bc127be9af90a6939f19cc34549b38cea4a4a4cec99d136627bc26889cea857167489685f8a7cb10d42f04e1fa97a145270bce1f287a385a8f3d1e7207549c633d86750ce6020493893e4a84f10d487c430ba08242941859072a54f28d49538b84a84b41d40b89034a287040c8a1541d85b60a729fac45d0a514fce8549045061641da9f2c46308854ed606780df045d4e1e07782c505ce1cec36891fb2ac9482e170920aa66700e401b8000a54f054c5ed4dfb96ee054c5e0487d8a3a21f26e0c6750a42347a6bbcd6d09a635da6bcc1af006535be06c88d7247a4f14124809100ba0ec44978945191250ca387c70f170535966388af719ce35069c39462989f48746584ad795ae04d4627470f8e1e2d4252fc091011a4cca387cb6b05ea1c3c31d8bfd26ce2b1409a8bca9427147472a470f8c762ff46b286550fba1f9c3a087690e1e3e7c5b5470f8e1e272610e8a128e1f35945e58dc91b8218ec5fe86550fba1d0452f87e70ed21f943e187950ea60d3426e8b6b2b0e096c9ef870f1ade35046fd89c9276935be24e92a7228935965098d791aca08746c24d658c762ff426b86531aca02a47318d6e8e1f137424f870f254f4a9c1e185890b554f8e41693dda70a04949db53d78122023415e4e0984b6561a6cecdf109a638226cccd991b391c9e0678726a6871284a3d4ceb8a1e08148d74a5fa92a2daa509ca9914bd284650884d31425297e9a18a5f16d6534c675534394662dac5fe863b0ca61f743a0942917954c2e06c801710014bde15e9435057d) (q (ReplayFast.packedGroup 6 0x3dd4097839512890a1e04982a084af50d42938631226e095c46b82e9050d095e10780a90b26521411182632a7e50d42938631226e0a9c12b80e30542111471381af29250a861e8895a84af18c41508257061e2512a1ac5270c6244dc054834d0ce6273cac794130732087c10788d705220394a4a8430a77f557c39f91630ea249e4a1a927ea07f0b549514fb58fa24efa406c34d013a54ca093c127024a356c39f87410ea21d8c406903e824f149c054834d024e07a2198c34925060a5c3b08fb51f22187c19e92e908fe27ac8828330a7ab0d2414b87611f6a4f5423f89c3220a4a8aa8dd283052e18a4001492392464f12440c29728d1073e09581cf1101546628f86150c4e44dc508550597d62f54a828fb6aa2f0c4c617550397d6540c5ea550597aa2fac3fb87c30a6e159ca81c4d1178d068658f8ce703423242a80c8b3239953e65a39473144152f68c28106a5df16f49d04d7ba97a2be21acc35925dd151e2ec85490a461aac30a86870c1e1454353820305c2151c05093d31af535ae2768fa5092635aaa7bc4f70aa92b6656c8c10a9cb33a42895285a50a4a22a64c34b0c6219c435690faa94b192ca52548d87ae041ca615427940e53244a2516ba2d6356a1b2c59127d20d1414b815f284e26bc485953506ca417aa3ac64b2919279e2c88027052e041c4f3815928e9442609984df2212522e3a087952915538e47987fca9c3009c588548b860a182ca4554dfa40229aa88ed52d2239402680485590b0d2a161318a84a9bb098c1308032965f4ccc03a4a6594ca2cbaa6bc90b0681533e5e78ba12a562e32a35c067011611b48f454638dba1dc41d283c6980b3014467445f811a024c22f5379868a1ab41b48a1316214b466f3843712b651aa508c51f1422518a931d2b30c52057a890c7f90ff906de1a385210cea10dc9319379036e1854313856f22412c4e87c8b13260936de268853725a23eda569c3450cee18c43658591052e4fa47c889af12160b849598a5315a639b46db46b38d66530631890f2a97b04d467653178fb643a498b54b988ce1fa2199c33325d524b6044892c95db1bdc3ba84c508e22bb49a654b7a9b244aa224c4490d1552d60fe81ff28714ff66b389c327fa17e21dcc3b92601412626a84d917890d668248358a96715d4477944e851b038c1465479a8f207a2a58d22f1515527616b93a50571526ea6e8ff893b3276421f549996fa054c5e9549796e6054c5d1549588f217e2a49c5211c3d4aa6837847120ed48e69549239057552362e78668a913088c1384a9b847e0b2454d5487857a005c15f4d0f805e02a42308d0ea90b54fc019826311f1520600e826307ae029c0838f74a8ff165413085aaa6934d249515031890640c2a3ec6750a3e50ea8b6d16d257d51e60fc8a8aa2db45b4416519b8c5e19c435490fe8a7f14fc8cd54718fda243a99cd3390d2151ae2c88107086e4df2a34c5910005517e02a9482a1b3109c86c4b399672329c09a8df0a2b310f46748622839f45640e7543f8786236a56ccc51026a2b6227ec49f09f950de90483a0a8374b5c8b6944ca83318f4949c63f17ad291624d8a44994b3af47c14ca1886a256a64bcca51942325a8d7c55101c945f6958843719d136668be8d9881ff10dc8a688db2526007407f519ba35e466aa01c437229a1234571862713024ac410291aaa7df178423f80c4a7cb0a5431153c7852600929c5c0a707a60a7a2a3c5232a8e151c0724ae981222ba299ec527014a4fba987c2951001448689085e1013e3b9a983d2411f4d1b266f386c89c0318ec8db46c9868e1b226f3c5270ce60d1c6f3946924c5379e0d88e009997332c6f346238a42322431152ad905a326a94ec5512aa50fb6a1f90ee87d70fb41f5517b8bae3cfa509ca1323bd0a1e14380c1253a4f12080c10122f5498e21b94188d93149c21b9379036e1b2291dc527086e06ac28b52018062500a831d0631289473e1338a148b3f0d1414b846f014e02847c8808d1216167ca1e40f9868a0a5c9c5846f1f220234053890b135e354407c4ad3852e2b4a831c29b135d179e2cb851f0d96418c21b8ebb0bce056414a8033036a47344919306a19f19cc29188e31266185c309836496331acc1a18523139e183c30b87cd272252ac115920095af2e0c56b8b18a0c7029c1e988da8d9710dc0af87610c4e1b2a1b2c297250648149748364a0bf0a5c2f38ad2a09b00bc0de4b17802a2c5c6458dad22fe367a81ec2f510c60c4409294e4a063481c92e841c9f33503c5bb489b8266226a0dac01b0369205e1a688169f2316749f24f0b890a40f26eac6732061361ea58893e9a1f149c7cc4c0588224ab20dac0d303691c4e33a92628c4723f431146cb8e261b2a5d7c1ed219d2c5623489149627038c91d4a0f838a283a198c08f06610c9e077832681f303e46024b11852e3ed49d74b0f85ea0bdc5b84aeba9a6367a549d4d31bd929ae0af9205087d285600a8bb894270a5c3b0959b08fe41324e4ca79289a36b248dc34b267a0e8247fd59713b123f604780930a2d209e1a58d1a8e9f0d346e0409b81da026a1f3c3e7142916a6071874e8a9716ac20885a6865716ac20685a6825f18c42d386210d1500561958cdf28ae0cac08383c3002a04bc8918b2b0caa1f743ca8cd319ae336426e9384825f00541958651025e) (ReplayFast.packedGroup 6 0x4aa483684c5074a0f843bf86d71f4d078e36c81d58ed610aa0a6c1c500823f240698f891f4e01047e480d31f1200dc074915481a7005c8398415002e41cc069857920ee41d40b5840b20da0ffc83788290eee1c8476a8f21200a55a482e40d381a63b5480240d3a0ea005c839840b20da23e40b784ad206a07ec88b80d30d02149c29081d520a2053483892b91985053683a816b1b363fb427c8a7f20ee449c33540d382d6049483a816f206a445c47c81fb26aa0104a9181e88083005c839816b1dd601040ef81d303ce079480280d303c6112c229907120da0e9c0a68f89082a0ffc83a906f02de11b4a5490350eda27443ba92cf1bd20f820f1c0d3002e41cc47c84790931034e02081df200a005c839816b0b0241d40b981e28083005c839816b11f2344c7c48041045e160483a942502e6034c80240419a2601047c441e39d563e22020c16b03f6010481a41e1937e465a020c16d03c1005e00b816b1d5601020f0ccc52009034e02992548083005c06980412009034e0b580d31f1105360b58041200a034e0b68804808305ac66240179f9205340fc90510082205c81a8f8902da401408781fd20d61afc0698d0f00c603b40b58147038a083c851801720c90106020906d02d623e4028414d902e40d435f804120da3f240a69075284a3e241fc906f097e222c6878ca120de03b42b1837d220e41c20a6c04120da1afc40b903502d623e47748eeb081e3e240b69005029a08b454581e103c63cda0a6c16b008241b440b9035081e3e240b6900500b60e7c111814c873f1afc1cf8817206a3ba447c816b008241b42078f8902da401477592db045d205e0b58d80900b360481a46bf8d7e07147e488f902d6010483680511f1200dc076915526c51afe020906d20d2180c83c840d11f205ac0288f8920ea50940b99005022249da13ad075284a05cc71e9004808301047c48fc904ea1b7435f4275902e3e22020cfc900862c4c00c801b009e013482e900504ea41a407580410dba004c40242758086343c4a3827520de1dc420183cb095a41d213ac0ed02d61b743c793c1091607140e3856104ea41424a3c043074a1e341e390750eda251c3ba90771f6213146acc27d20692c4e0b58b129a231c0c0bb4d0f88d632864a39076962723e48da495b88ce41c24a2c60320d123e606680cf01a222bc7e480fd1f124c1c35f48178da23e9a3bece3d20691c9ea91905082ff05fc75e46b59d323a5c345469d8c5e541a34bc43722fa33a457186150a2e11e473089ce8cfb461493584aa8cd319a49cf46458c8a0d749a94669886e2c4a310c63121f5164e35885d51e0d123e99b821f041e50f2230c1e908bf0a14a17443183620a5c7da43ed86a6049a1e7c6c916a10e56a5a82348543171c2419296850f0d3415f82b701464f9212bc0d91bae235a110c25b28ad08463258666825f2ae45af812b1451048e865877d001a1d6c0914029804616b49cf953f022a18c410883490d1653049eb812f08ae23e41758f75228244cc01442118b4e186c9cf83150e1e19a4600412f8d16115c15f41178bf2510c2fa41158ce219cca0985f08047045c293834d0c62008c3398591139e04540978db304221a541b3421180461774150412f825e16449f4958f29ba4c3c019412f879e328208ac12f0046009c08a8d0f0c4104561a68527015207a40fc80232b1e04bc339859127d218c44e78027022e045435a896d20564bac09086950c5904be011958f0a4e18c41a689cf0ce6045c05495a70aee0d9c21882911151045689f8023822e02a4293834d0046083408a93e1247a230c22f83cf025e07a4985826129ba06b40d783952866038c09fd22b11ad04be0118115247a0f3c293845f027e0a1a08ac115025e008c29395a301520d34a42813f03d206bc1e89194825f045c01185272b46045498580a90a4e0d342d194dd1b2e465208ac0230432083408b80a90a4e0d34318802f0b260f3c230895b1986105c08a90fb0baa04bc14792a511ad04be10e86b5005e05ac815818b11fe1a5c87e870f1b2634441a98d58822b19dc815818b0501008e0548527069a18c408a8023006200bc00f8461125215dc33b83ec80470454054834d0c62008c2478577234e435a011c0a9118604549f0852708be008c23e80e3042218c41a695a7022e0a341bd8d6e80470884108834d0c62496c68d857b1912008ca6e9400822b045c0548527069a18c4ad18d67054204bc33890fb0c42111412b93e10cfa54fca428e27035e32246ed81e90d3a2a2c11a81150e4e235a33ed23d022e168c9854257822e149cad18efd1912095a310c117005e007c1e79095046a037c0a48816825f045c6b382a10a4e02a41a68631025e1ad44fa90ff0e9e46f4a61802f07db0524815412f854217542c985272b460a1c08b8d67025e1112143c11704af5374985412f822e359c5cc8c88822f02a4293834d286a0a1c097825704c609842d1895b247a11cc10d821f041e26a407288d7051e0e540f48117005e052208bc34d0a4e02a4a1a828704ae098c130812f0b46256c91e8473041e26a446b821f01ca0a3c1ca81e9044618c489b8033232a045c70f439587da11846bc430f8cee505c8c142578a4e02a406c834d0c62086c1cc86210cfa468c2d5802d22ee07a2097c287286a02a4293834d2a7e164ca4282570036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156427b852b012623e41f9906f255212e42a081f71ca241aa026d57d00e9004600390050022042c81a810d009900460039005007e005c00887d91f11004600883f920e641bc234801107de41d427480ed000e401401f88f901321b843c8848b0ac641dc1b1841120f2180c16a906889d30fbc83980ed000e401401f801701321b74379813b0022005c0039005007e41cc83a90710fb23e2407680990dc21e44233848b09a215ac1fc906e87df41cc0768007200a00fc00b83ef23123e22273d035089306146c043ef881e0046839906d002e463c7c48007200a00fc008907507de100c83743efa8c64f02008d3c10dba1bcc07684ad1e8e00444da437d810a001c802801711f2042c0fa91d305820032128c6cf0db60942151c581093109460039005038e41f20ecc007200a0434238801709721ecc27b855920da055e41494eb1e8d016e02d83f902ae016a0bcc25100e9055e8398f8901e2001c8028039002e05161fb83f500ea41e436686f7028a222c47c860307de41a20a2d075000e40140ff9077106607ec81a405b80b641b42b090730aea41dc235817908063e2202dc05b206a001c802906d20ea12b400b814503fe085483b84bb15050516003900500b641b483a84ad002e05140cb8a28828b222c8369075000e4014256840520f219bc0a28bfd1799051683c914711f2473483d40d3951e2ff48a38a8880b707ec8fe906d20e6158400b8f8924ce1b5c212879109cd01369729050800f0134003906f1dd23bac8d04053928a41e2026ced51f120134adb8fc8800f016c47c80070546014c1ed84931d82107202dc8f901a617ec7e4805b20e60f6c0038e3d206a05142bc92a8828b034c151907500a641b40038561002e12fc886877b22621dbc0ad84e920a22c5c089939480b70a8c83a805320da001c2b088f908d203b40ec848b1f121e3c0bd91e50ffe40d2029c2a3028a41cc2058f8901a63e8c7e4805320de016c83a80171f561b3437b814b0222044c81a9051097e056a0a2c05320de034c00b88f9028a1e3c368815720e20df47e48fab1d823e221bec44f0bf50516029906f08d2001c2b081450fd23e220abc2a320ea47942d884bf0ef9014e02983f91f11014e02980d3002e3e8c83983f91f1203c43f680d31f4641cc47c85fb000e1584078815684a3094436b42a3800e034c277814683b3001c2b08179802e499c93e87e881a7034c1514157889e256c24540d39daa07147c480b9806e003e00b87d8800f005c47c8ee91dd6001c0bc906d001e055c0e2837d08963f2402187d91f1210541ff817b20ea41bc81a84bf0172026436e86d90df62bb40ad907720a207642ad8699089102e6003801702ae07141be800f08963f240bc906d00861f647c483ff20de105483a88f902f640d425f80b9221a1dec0e8913101a50df6003837d001d0b4e9c48c9682af003c00388f902ae112c2fd415780a62a2a0a2c8f91d81014e7e4804d802e4cba007c00f009a3f22007c8f9001e05ec0bc8f8920da41c41d3801701d23d8a026c1df00a6444c007d071000e005c81a804d08260ff420b907520de3e2425f80410b623f243bd913102b6467c82884f703f2003a026d03520e205e483682d320ea0514029804d1f92055c7c442d382f241b40038017082a0fec7c4906f08da46a400383fb20de131483b8477031a2e6474d84f4828b222c81a8179000e133c0a284bb097e41dc837847707fe0b4c3c18b990bde51c2169c2d31f11051681a9071000e005c35f83ff20de16c43bd913102b641440e88017000e0ffc83785b10ef644c40ad90510312051235fd03502f241b400b8f89007a0b4c35c86cd0dee056c40b46b99f12005c03c42d382f241b400b81c50ff60a8e0ef8fc882f3001c00b840708160fcc83a8f8920de1ae481a84bf02f241c402085b11f921dec7d1913103ae034a0bccf8920de41d481a84bf100a0df2003c7b520da016c0bc888b206a41cc53f907505a641dc3da906d002e26fc83784bf054610447c486bf000e13dc898815b20a2143c8cf9070854729fc4df82a293a3121407249bf8f6a41b4169907703fe23e42408b9923f23d0235cc05b02f304440bc42d385a640d408887b520da016c0bcc17902910b4e839846b14fe41d42b189bf1f121ae416949bf94fe41d425d90730ac6005c4df42d3802e0b4a35cc4bb03ea005c37b87b1160e150482884f70d710b4e07882d2933b158c5e947ed9dee1e3a3dad0730fda41dc2358a7f20ea158c00b88f9133a40d425d89d103ea41440e886b903f213dc117854103121ed47c486d124cd27463f6907714fe41d4839899d206a12ec2b18017160e44c436992671f1226fe0c48a94933b23e40bc81fb02f62a9c11747ed9daa23e453f83c320ea41cc7c4841d13a212044df8edd133a1fb4215910094ff063453f9072954f27447c44a7f94fe2a2e76a8f8894ff051c4e8c017038a077c8c78fc8937f155427b80171f12499c366876b25ea41c44a3c47d1731205e9e79050900b005c22984471f92010483846bf802e001c898815b0d724142273d4b920e216ec4dc442b83fe2e642f780e4873f172c553437d91f211cc24c427588ee12620a6d57f09cd034e0ad9050808355f47d5401781a63e2413a80411f92034c7c4801720e605ac47c8581029a08bc65c81fb20ee40d41fd840720de) (ReplayFast.packedGroup 6 0x113c839906d1f6255cca5440b1807e41dc83a906f09724aa40578007200a004c828810d00123f2400b81c502ae41b4227840b20e6158c3d984f7232102be01f9077002641440048fc920ea109c47c8f8907de02e4077907320d211cc22584e925be41bc05781c52aea0762057c4b9000e401400b8fa3162e41b4256814d105100fe003900500123f2483a8017015e112c227907320da00fc7c492670d9e1c84a54906f03fe120201fc0af00123f24227906d089641cc83a8007200a00fc83794a90eda1dd43ff80539c8a40d201fc0af00123f2405880a9000e401483a844f20da12b4023844b007e004c828810d002e014c05a81ff080a001c802907520da12b447c90790b5a47bc6f78d3717fa066c8a68ddc80a702bc0048fc9016202a422590731646101402940b1800e401483a80091f9202bc227906d095a011c225907300264144086801711f202c405581c5016b3d1c37a8773079502c6003900520ea12b4023801700963e2493386cf0e420f2a057c47d000e40140099051021a00247e49075002e23e405a906d018602c405792c9038a007c7c48f470e5210fc37780b709ee438a061c007200a02d4836804700264144086808700123f2400b88f90186007c025805529aa3e2482e806106c60b041489065047a0a2439a86d10d7a499c1d2907309d241ba061c0b520da11f400390050026414408680091f9241d400b88f9015a07147a386ef0e12029c2218f5909ee068c05b81ed075240d46a78f88814f0714828809311f20d8c1489065225e029a05ac47d00123f2404988f91dd24c94226899f24ba0d344e781ff0af650f42ae403f802600247e49075000e401447c803f0a16141406980b5095a41b4227932500ae030a069c03f0a0a142c00980091f92001c80288f9006a011c836844f264a030e4cf894d0fa102d600390050026414408680091f92005c47c80b50e1a1b4437980c3027641b40e29584818723e41b1803f08fa001c802801320a204340048fc920ea005c7a381c501863e249339073089615e424c40c38126012c8cb9207051e10cc485833e816b23e401f84f70642001c802801320a2043404981a503de029e451906a807f11f40048fc920ea001c802801711f23df4836836303fe00fc894913d075e00bc837907329521db43b987750dae1ffc93390351f1206040b1403f800e401483a80091f9211f47be906d095a011c190801320a2043400b82c10532419401f813b0dde1cc4145403f80123f2447c81c5007e02b400f8952807f001c802801300123f240e2813120ea11f47be906d095a024c2288435007e242c0538b46807f0a6406f834125660dbc29f401380123f2404988f9016a41dc28782050026071494f81bf003600bc08f80ab1d6e228c9414013807e41cc83a80091f9202d483b847d0a1e3df48368007200a12b4023820511f2024c0728017018640d40858f470dde1bd439887750ee61ffc8378815078a004c06981d322e5034e1608321053248dc83240c3816a41dc08c87ca816b00247e481d3016a00247e48427007e41cc05c9075000e4014903844f20da12b455c40b580123f24213803f20e602e483a856308d6001c80281c5240e113c8368047095a02d4245878f0ee20f2a05ac03f20e641d40048fc9038a109c05c9207089e41b40039005008e465c2b1846b0332005c05a80b301e641a42ac82a9164640d4832905d097608f478a84a3130902e67c480f107dd00fe0048fc9084e23e47748eeb089600fc83b80b90a12030c0e2920727323e241f780ef20d20e6415985772795030e0fc80b90a12001c7758ee911f200247e4803f20ee112c2399075084e40140619207015a4e647d194611f120fbc00d906d162e03bc0dd84ad164a41a41a283bb2631030e00481d31f9102e60048fc903a604c201fc0930a1e08141d7813103b615bca1e920e8013005c01f8f891f5600241289050801300fc213854120ee143c67c8427007e150483b850f1f1241d405c906f08fa03a48398011038a14e488f8009206902e6213803f0a8241dc0ff88f906c611f47c48093000e0edc05c90510a1e205429a8011038a39b40de81bf0a72006c08f8299032e476409140b9800e40140e380b8807f00fc1ff803f07f211ec04a9075000e40148398011038a071c8288559206a030c83b89d50a1e0a7c88f40c381da11ac25d837c807f41bc83a8007200a005c2ad840b082e41b483c84ad007e40d40c080c320ee20a43bb919926e61c9a061c1811dfa3a0c069403fa0de0e940039005002e12fc01f910d0186536c37c8721079100fe256803f1f361dda2add06f20ea001c802801720e6004407681c5038e41442ac903500120b6483b85630ab5002625f8469002e23e477485610ab641dc28783630af64a7c2b89173058200bc004912903e6273c197906a8ab711a4576878a8ab307e429c9125222e04649a892b68a833e2407483ee89d341d400390051e5e0fcc1fe906d228e12b45e34481876e4404049848111f247e402d855c87df41d48388007200a3e2401c801707de41cc2b1846b02f10fbe7c488f908e60fbc24c801709d10fbe7c4801707de13a6225932f1f910fbe29590750126001c8028f890072005c47c80750d9a1dd437b87b1106640d41f7906d105241bca28858513724b94a2791cd042a53c21f7c56120ea)) (q (ReplayFast.packedGroup 6 0x2ff4061c5e3110502be293834d118e2a5c05b80d90eaa1d4c17187df0ec60e1c32b80af0c66376205cca4129a6313205bc527069a02a42308800816b2bac53c40b194d2534c69b40af98fe35b4a698a6e814f17fc94740a18e1e4d6405395870caa30846648d0719b624ec3ee87db0d8e1d0487482e31ad20c0c98891df052e0bcc68680a114a650f2053c5cb0bfe220c1378d8880b7148c1dd40578b96561a029c52108610136a918d4729e2145201fc5230a4a2c5a00bd2bd10e9004e45480118a920b849cb400fa602565ca7d400b801e430c85e8fdf2116416c823846701da0b245d74007890611e420d4005802e003c7c48007200a00e4005800520da0fcc83980f1028900160039005001e3e2401c8017000a1b3c03c4005800e40140089075095a003c7c4800520e20e9c01c8f9a8023003c7c4800b000a41c400b83fb07ea41cc02b906c801f002c1fc801120ea003c839800520e2001c802906d008e0e9c25683c500a61db2008c4030015003e1ff800b800e401400b800b001e00440098181081641b420a9075095a2a0a009cf89000e401401c800f000a41c483780172aee16c2008c013038a00447e4907300160134078803e809b0014838800f20de16c43bf86d7002607140088fc90016001c802801727ce00fe7228f888027003c005906f000a41c40039005002e004c839803f222e3e2401c80f1009900fe0099073001e002c0fd906f000a41c447c8ee91dd6158401f818100b63f24076957080b7481c0f08457164100fe0099073000a41c4837846d007e3e22009c00f001641bc0029071000e401400b80130ac2160483a8d8103023e240208fc90b623e8c3bd906d0ede4bc2009c00f001607ec002907120de0eac0039005002e23e488b822f1f12061401c907500823f243958fa30e4252a4836400f801607ec837800f002641d425c9077014e016c8398cf923563b7453281fb000a001c80288f9137a05a4972801b20a249a40e380ad1f91016e837801320ea002c00780a7222e3e240039005007223e40fd822f046612dc25e800520e20eac23680670116005c775805b01e200fc836807509ae134436686cf0eea1b6c8cc8f8702d24b9400d810920a21adc09e914b0b1a0be47e4860d0faa4844a41873f0e9650ec81e8cec814f41bc0099075097241dc00581fb000a41c423685610af241cc01f91fd1f1100fe0039005002e00e407881788027003c005800520e2001c802801711f209f40c2803f023a32e482890770a3613e41f3400f801607ec06d800b03f6003c10d8166801f003c8379075097241dc00981c5001607ec00288f9046a26f40b492e50212029c2908518814f41d425c9077096e12f47c48007200a00e400290710756019c04580170aaa33e476e907305a603c403a86cd0d9e1dd435b91991f0e163417c813b0c1a1f5426884d30e7e1d2c81e8d02802707147748eeb0af215ec008887b1f91003e692800ba0de23e481a800b001e131425f907720ea064c65c81c51d563f2420a8010801f0014838906f0b62001483883ab08da56d43bb400ba06a41bc0029071000e401400b8f890072003c00585b0801f004c7c4903520de131425f907720ea001c8028039000a41c483783ab08da005c007907301e201d40ea86cc801f41bc0029071002e33e400784f708a64e3c7e487850da23eaa009c007200a3e2401c903502160014838906f08da005c836801320ee016c8398cf909ee4e3c3c286d100f1016e0029071002e015e93386cd00a71dac12e400f8aea23e413a400b8ef61dfc89886d70272536a004d2470aa9001600488f9000a3f24005847308960a8a005c00b20da0024049801711f241cc0078f8900c203c493386cd0e12014c02b906f08f60edc224903500b603941b1800d03d607f483b9051233a41ac2358cf705960d7c2ee81a509ee111202dc01701260024839800f00ae41bc23d8401089240d4005906d1f12499c36880df20e63e24078806111f20b8483581f300b6343c47491ad20c9016e83c894520e5015e00484e708d200240298017001641b40078f8924ce1b3437b86d101e2018447c934d20ee15d416c836320a20b0404381ed23d1014e00390050212042c6ac400f800a3f2400481931d5500160038009001640140029051038e004420a8f8920da011c0074005801641b40048007200a005c01f90350216001483b805300ae41bc954801280af0fec0044053801200fc81a800520ee07d400390050216018c042800b20da011c00b88f920e603b4029846b20de11ec00684030582463435c405388d2004e9a684c50e021dfc886400b8012001c802801700163f241fa906f002641cc00880ed038e41442078f89165e1b3401f903515da001483b403f823209f2009c4070011002e1d8844f00ae0f6423f8009081a23e422793252a7e002c00b8007200a004c7c48039080e41cc07880750d9a015c05683b11efa110464481af014d004e2078009815e02c400483f920d9002602d81c5015e004c828803f20ee001c802810d00123f2483a80171e8e014c377405b816200247e480af009600fc83b9075000e401400b88f9015a112c227907320da158c25680b509ca12ec02d9117206902d600390050f46014e37b883300a502c60048fc9015e012c01f907720ea001c80288f920de12e405880ad0896) (ReplayFast.packedGroup 6 0x1d742f680ab12fe48b40268675065e0c6474490f2828701a4009881d00221524355875d0bda48b450e801b009a14740a1831f2529050e2a481230d5600443ae897f0406006c32687368247048c355851d0c2a4a54008864d00364f22091c0130022178c63140ab80224e342c080ab103a00442f685ef0a921aac3ae85e310fa080c072801b00d21c3c02680130ac248b445780fd143a0c64091901f1ef64084999809a815700442f685490d56178c43e875d0c9a01a400d82030e6e0cbc40e870f25c2333c7e3804d0026494c9168a1d2b610136026814700d306cc008404d802206349c6401380224e3428e86ab003613c432693c9062a18bca3a9295169d004640e85490a3a004402681d112fe145c30e847f0025013628e85490022475c00d86ab009a2c9c659861d29650136008804d0a3a15248eb8ed5103a1aac79e80ab0c3a186c28989b900d2161c86a943d15a248842eb842080d301a400840ab8022050c034c18d028d013628e8549103a3e8427881468023004402680690a9250e400d93970c3a25fc0fc881d287a1c3c7114069809a15249cb861d12fe4b9428e8513213650e4008801b019e089c07e83190d8a076a026c011009a006c03480cf01a203dc7f485f523be2d3a034c1fd003620742a4851d018a0b84350847f06e64dfc97f822c809b006c40e804d051a22d2026c1030a9214749cb861d05aa144c23f80aa8023006c355851d0cea004408182ed05aa013498690cb0155013616a85490d56147410e8215009a11fc03485f4809b19d428b8513105e187402686a6802318c400d85490d56147400885170a2607e430e86a70e6e0cbc4d9404d865e347a008c81d0a921aac28e847f2136004445485f5087a0fc403480ab21aa041407e80f709da14740268f850d56152486a84cf01ce176400d881d0d1a158427b83190396005412d931f000a075450580b71fd21d7c2e589510fba1d040d382771f26479c23581f70a862a6c3dc8fcd26e242020eacff3204a07d4810900d204a11ac54d41cb80360c6428e804d143a4a9c7f940ab903a152400680c5238625fa034c227042a510a008d09b08fe006c2a486ab0a3a19d406780df002217ac170861d0c3e25fc034930d04f608b4477802f0882124c277858680d315249e885eb00361c3c5a9401b903a152428e8069039607541118217133208ac41780e5272e17ac30e897f11de006c01780ab0882076462f83d1046d076e2eb907b1a8907660ea8549044614740348217105e20744cc822b01ca17ac9cb861d12fe23bc017849308810756070854900d21474111847f105d072e2a480690d5614740e5822303aa144c23f851d0a921aac111881d03b60d240ec89cf0c1e266435341db80d214742a3913683b314742a486ab00d2072c0ea8513088200bc47741d58c3a12a4a1586a683970d242a486ab0a3a25fc28b8615094e43d423f84410692273a0ddd4ef22a5069e511921d2b0e29520d2d5871445068e34b8a108343173c10841798d56192427692fa82c7148c94a41578056006444c826482a32bec184414daa62169a0a2cd7b18e504f60cd93be82771a2c30b8338827309c48114131a44a53c40d34123943a4c6a08fc12d025631aa08ec19b0ace072c297853307060e1c1aa877881b7440c00a40b98c6224ca05bc59102be09841319591087a00ca05ad2d102a102be33a863100460f3c8a8870e814f029c5a780a118e2339c679917f09a62bdc9b480a91cc6087467f40a7816e02bc31d80db0cae1f743a0811d14b602e45b3863b0cae1f9c3b4870f169e090c869825b0b3e02d41a980a70701047663f8d6d0b722c2a06dc0af0e1e02846bb8d0111c6085411380d3287a3672069c35d23a228da05bc0af169e028405b821d1a0102de054870f0c76195c3ee87950f5202dc64880b101a502de31d86570fce1da43ee87530e8202a4387824321a63e7c092825b016e11bc69040d3993a328ca1f9144815f028410d80a101b602bc06980b881b708a468040d38c762d9c5a780a10cae090c8698b370fba096c3a9859f016a034c114863b0cae1f743d4824301b6046609a8ac081b72c7c6e98bc509963772069c6ad0692178c28f914f086e546428c861308be178205ccca71672090a05acd37026a2c12057c0a104525412050c0a1181e02840578c8a8163127c9f140af815e02845258b6b1922329c27092ab0fba1e54058885f268e3272058c4e125561f743d487950c6a02a40588ca311b60f0c6938a45095d02c62709223093e4f72057c0a1181e292c6458b6b19222a5c05785e30d9631c464f8ca321c2488c24f87dd024a047442f40af8142324452580af15ca323c64e40af8142322c54b8b6b181e149c057848f18fd02be63c93eb18e1028605a80b901b6028405781190161028605c80b5014202c454b80d3024a217c07c8aa929a637c207cc98b2556096c3ee8753016d028606d80b9016a047c68a883f219e4e2c14b8f91068a242c4d7835101f2417c12d80a0823f036c05c80b5023e048c0d08a888247036c05a80b9052e200412d90d319cd047ea69940f1552049442f86cb25562a7c3ee849f023b1e543d493b7095d046654b859f04b6434c52e94d319cd036e5498aa4815f2a5c0698125015e217a069c2431f3102be05a80b905ee2a5c057825b0606434c3a387e70cb2))) (q (q (ReplayFast.packedGroup 6 0x73e1b4850d139a073c43881f9255d073e4868087010a26c409a94492511072643f8649010e022c23081cf08f607240a38917295609d408f85070a0a40020e4c461108e11ec043808527761d5c38d9289039220aa0e7c847010a073c23d880e8917233434e88c889032174a3e884a88f713cc0804473810e02144f68b65020211844358935039a119e279883888c318bc356882688bf1d847719262889b43743e9952e850f0a1c148809d0aa646ba225c51f226d11265268cba86ab0d545b240d78122024c06a80d7223111068b782b6886b26bc826833c8863497c15f440f84d2093414a83ee87ff00cc485939c87df43dc2f043eb8c6e19543ee87e30e821eec2db830287cf1a0434186f087a74f1c5a843cf9d123a2c34543c983fe27421c2d46323b90c46123920282ef0b5c9d282b6820304041c28313059605dc0a3812f062241241e48ab1155e2afc55c8153226a52fc7fd852b24e62b221e4c31102ee0e1418982cb20920404097814707920f2c5bb93a9268251cc3cd8b7105e61c741a1838f294207221e5ca8709922f121e4c3cb05950c461c2831305960404097814702ee0c441e483cb96ae054c6c08ffa87930e14189817702020c441e48147059604bc74983cb0a4650ec59f84c905950f2e0bb83850626040418883c905964ea43cd8747025e218c5ba43c985962ae46fd8b770b862d7a188c38506260b2c080812f02ee13546fd8b7716be54a4431864705ea2f2439f90e90e920c4441d835107922f3ca948bc926ae14ac7d28bb087932ddc1658dfb002250e45e184a10f3a191c29584cd0b6a51ea080c38506260b2c0bb810104464122080c101070a0c4c165817716ba2dd45d882f502a6076609981d882030d2c1c283130d62149c08092ce8547054c59f41018c3239643728667082204048da4177976605dc2c98bd482ef2f541c28313028e2aec5b082cb17822de435881a105462f4c0bb83b7a76a1b12151c38506260a8c5d941778266218c3a2870509be170c0bb838f106d047e506811f15ea04cc56d43af800e2a821d6d3a323e10ea61a483a1054e29821c2c6b1221e17541c28561073f3b741ccd50517f50e16358910f0cd617545f58b4f0a8a2ee21c0c5d5178d0df616e93a507410dbe10d82ca86bf332c54c82290e1d0d566ad8b92866715f405c41b58b96220c0a98e0483670e7c551419b8baa3a6a07fd21d1725032e07f80cb0666066c70940ff81960ccc0d983531c4637b49698d8b28fa317a065c355066606cc0e2853706be032c07f81b506de1fcc6498d06836b1a342b0851f086e500c50883d30c4e078495881b5253251f46c440ff81960d5419992d31bd5032ea71835f0ba6192c0d988b30b2e0ccc0e283210196179c0ac8e7101fe171c1fa86670d6230da065c35f0666032c0cdc19b25f9032e2e9864b0196133c33386b11afd032e29b863f019633ea1b7c35506661ea42658e1086bf06cc1aa835317fe0ccc0e2853706be0dbc3f98c931a150dbe1a987a9099638521afc8b30bce31821aac33303660d4c2d794e70fe61fdc3d487c3099651346db83551bde37740e2868d0ac2284454486270c3613cc9588981258e49bc9e543559b6e37b4199c1b3064218fc3468333227e17541aa94e70fee1f0ca268db7151a53a4a6743558baa504c89f8fb70fee1f0ca268df315564b4ca748d8e866736dc1a98bcc836706cc1aa853706660d7c66d8c930fee1f0c6e3951713910d7ea718d6083670d5429b8333036636841af92d31ac50d7e6d085d529d229ec9a28cdc83670d541af836f243e1fe43fb87690f8651340d9948f1abd0dbe1b08cd286ab0d4c1aa833317fe36941afc5370c7e13441af87f30d1d0d7e3ca8d2322890d566e583538aca461a199d4e70fea1f7c1998db71b4a539c3fb87c31b6e51343fc87690a6e06cc6af83570ad218041c241b39b3e06cc53a43338c7e135c2b28652866351a44e1903e865f3e444fa8ee3135d0c7e32595268347164433485cf03450c661a689ce861f18ec8ab87df28de088432a412386ca063409142f986c25312097c12f025a04cc55742cb859628c2176c52526190b2e51482cb146a0bb406d8a3285db28ac1658a350c72134c32b87dd0e820bb4512825b243a288a176ca2b059628d417684d314510bb65138a2b059628d431c82c10cae1f743d4881107a2124c759829f084e28cc06d914d086a01545168a29121649e44468a2085a713b4a7a42a38baa1f5c79082a285830b04165ca27227e28ca160ca27144628d45178a2928ca28240118a208567462c431418d8d5a0632026d58f009902be0db80ae855319d418742a3aa5235aa14ccc0522450a2e032892c85134e84a4e427da5ce480213ac67728d909be0f69038836f06dc364425d8a3e4a720dac02d036909461018332845f5524a25421189a61faa0fcc2231e1507ae2ce83ea83c3165c1d641c9825607220edc4c30c161e820ecc9710e0605d20ead2c515cd072e17e8a9c83671754a7441a786624f520c6c34906d253820a1c19b140a4aea058c7950f5202c2091c02315a502ae75d896c80d318c489b404d816e279a00dc1331789004e70480da802300442f1801b0e1e01a400980110a921aac2f1875d0bda2074091897f033248b450e8143009a2cec6188c111f763142026c01b0026207400885490d56) (ReplayFast.packedGroup 6 0x214944941f124906be0438089120218fc9de414184b64fe209fc02d0346021c04488592576216a059c1a3016600b40438085011221bc4b0897d25761d5c38d93b316d502ce0598994817714741dd40b3805a02cc05d886f24f61c54874868e817719044a040b38a3e22dc01681c1068a0eec4f48537138d00b645b81a3039202cc05d802d0642122a05dc8a5005a223c05d889f118a239c090c35d010e022c27f8bd927fd02fe0999408817702cc0168b51036e2332059c02d016602ec04380891196232413a88e6817b24741ab8916817700b405988dd11ce14dc46a40b3817602cc01686a90c5e02f4338887b192902f62ee81c2817702cc16c943927a2080c1b940b3805a02cc3548671096d02ce324862f011602140448fd30e4a070c059943919fa3a8c6ea40b38c92021404580891fa6070c39286710c5e3a7c1368255094a3f9c2f183b925c63f8c7e084c5113900b6317808b010a022423380b3017602f405f8fd30e4a04fca1c93d12a16094401681210dfa0a9209fc467010a022c05f80bb0e4a0de47f0813f016608047e080bd1fce078426284bb1fc63f941fa814126de385a0a0c085011602245508fd2827f02cc05d8467017e1c9405e808b010a02247e980e301c243bc01682a50bd2021404580e30e4a08047e08fe728623f8424181411fc502fe23f80bd017602cc233862f010a022405f8e69192a04fc324919b287209444ec413f869a32541c9808501120de47e7813f0112021464a82011f7a3f542c28fd1028313140f040bf817602cc9e140bd817602cc2338087010a022405e82050e4a4f0c7e140bd816653ca05dc0b308ce02f405d834d017e149c0438085011203840d48fc303d20a5c106942d088902ee23380bd0d3a02fc0438085011202ec05e869d02820cd49b288d682834f1c05e814112220b5446b4141835a119c05e834d028224a499e94868283241c05fc083011602140448fd30e4a0a3c0d48922817b02f4045808508ce02247e98297132902f60598467132a11bc013898f29bd02ce2338083010e021404480b30362160c02987251f860a4c14780bf1eb205046b3808303621c940438089010a3f0c14780bf0106160c0d88725010e02240428fc305260a3c7ac8141285a535405e4141927e050421c912c817f1a74217893f173202f6290834d0362160c644851523e218ac15f88b51ff102ce059919b08ce02f40d580bf0116021404484371186272c7e940bf8166008c4fb40bd810e02140448725017709e47e140b3869a18bc05986a91a3502ce2338087010a02244b580b31f8655042478fc4816726540d7852108ce020c0e780cf01a249bc05986270fde02ec2ef80bc8167073c93780d1019e06bc233808301661fbc05d843d08ce14843f880bd869a0af415d91f128f102ee3f7843d0cea14841a6862f1b0e05043118431052a441425e82bc81670d3423381ab247218bc29083190106022c04280890a223f4c7f08fe715c60a5471381e1016632940a08d86816716bc05980bf017602f404580851f82131425d8fe31fca171433184031f961e248e28f7683c325cc4e9835712a9073e1a68467035648e431785210632020c0f0801d0986189c2888dcf2a0222c413f808501163f840e7865f159633bc2e084d11fc9130e233852103560d340458085011254042618fd30bb65392261c43b04f2441415d41e1835e06ac1a681e1098600cc218829505aa540400144c3835e07840d58031239a456225ec64b1bc9119e23386a903a6393425bc62f10f5128e14b833d06e250f2240d3bb122511ce4a493bb11e9119e0548473132e12044c6808701160224233896a89030d340e9809d0152020c4ca92b3052e18a49f7833c88e711cc054848112d6021c044899712964aec3ac87f90ffa261a247c99706ae252a240c053132911ce054898c88cf252c4c4916525750aa60f0815e839307247d689ff039b022c04280890cee19d472682a91cd2073473b42a9a34a39320e4c08501120724726921b234a39a20e4cdbd043a072213ac8c50c8237d20e4c347112e2304409813308c223220d1c1a3044607220e6d433055107260d188b7039221fc0e0810109e207342338274839b021c042884b1026073446a41c183823932233c523287509d6043808510ba20944c381cda2ce4a220e4c1a3116e04042788087010a23ec4158861039a24920ddd2790f4e4a220d1c1a3039222dc23d827508ce20ac233808b133606ec492446788ce288c0458901037623aa233c08b010e49e43d787590f561e5c08084cf22e21ac43178831026a4eec410880913ea209213ac2751375118695a93ba84eb11ec41a890513424ea43cd8747285224c20fcc087011649e486d899a8393068c4f689d71382128408084cf0106021c045850116ca1ebc3ac93bb1726072449a86491b7652ac189852b0f3e20e20e4c9f3126a270408084cf010e14f43cf84668347072445b81a303f209d428f898c83f3068c358862f03f209d4413851f10b907e613a851f11ee260c0438085026a4a2438c879725ae261a0d1c1a3119251f44a541a38d6218bc0d1882710fe021c04293bb0eae1c6c9448480834726b435889830a3e51f40d188e0839f022c0428f6b1f950726043808508e6072448681cf12ca4eec3ab871b03f221c494489b083f327ec1a586ad1b81)) (q (ReplayFast.packedGroup 6 0x10e8588fdd216e43048ee804328c502f6002864d0c36169405e84830d3e02ea05ed11f1e8202ee86485b3216d02ce30d806927e214a2057c6ad0c36187c7fc83a91c3a4b943609459011616ac2d384110656065a045c6490c9a41ec2eb869f219102265c285cb1701021e1b4834b0d5a4de414b93af013a0cf4102943c81070044138402d81061f74057802d110a18ec32a85cb1162178c45e8089110a020c3f9941e810b013437140838ea602bc04180bb010a260c05e894f0246269a042c0bb0f52021c0459279024202144ed80af0d961d4c05940858116021c3d492790ea61c5c057808906fe02144c488f727764a244a5805310b9048604580870f5249e405d8753024202bc47b89892776070a090c023015e020c09181208177225c46688c10116021c3d4927911b21d4c38b80af010a4eec94488c9036e212a057c02d01120dfc3874089915600b4057813f0caa172c458887f17fa172405d808701124e7c12d93f9005a2ff42cb85c9029a4e7c13e888928260fbc535924e827f04fc01640bb805a02ec09fc63b0c7224aa05dc02d017602bc04380890cae1954455887f28ae18c412d93f9112e222426e834328b6229205ed3bb11f502ce48493bb12bd02be3ee87a90ea602ec043808b015e050c356813f00d2068c0c68121017a1d3c9dd80b282431d4c0438089024223ac17d88f083471ea40d189df0a3e26520d1c08701164ec209fc6ad027e0d2404189f712124eec4af836926f20a5c588959b03ba04ea0a1c7dd015e00b43ed90e90ea6020c0a1893913ee280431d81af12be068c3488351142602a44c941af810e022419641a390da1f7438b8087010a242494489a6828702bc3ed90e90106050c5b588eb12260be4478812311ed050e05787dd0ea64eec0a18023017a009c4ca41438fba1c5c043808502864ecc43741438fba04843a080830246279c05b825b29461b8a090c75327761c5c04380850241050614b8123066102be043802d0fba1ea43a987170116021447088c50282005446088d127764a2493c88c9109602bc46c41418fba1d0412d946f118104fe33981cc82432164944894e817b008c4a540bb91ea232c48e802d0e1e020c4bd80bb061e1d542398ad312d502ee01680870112009c011894902820052016c02d10f102ce482927911f500b6059802d010e022c04280bb120a214447d849f130902ee05e80bb016604844d08bc503f21e9c93d4121810e021494481210e3224c48ab85b88243021c0458085037502f605d80b3005a021c045886910d6218493c87ab22ae073a05dc087011602ec38c871522ae458c05e80b3005a21a448289a1026a218c49840bb816600b40438085024202ec434890525122682090c02d0346021c042885b035e23d205dc02d108e021c04580bb017b49e428084a1133502ee44b87af0eb202ec45b862f010e0214044928911d6437447883451a7623da05dc0b3005a021c04580850176279405e8876817702ec09f812101662f144eb80870116021493c87af0e3a4a245b2413f824202cc0d180870116021409f8975028649e43d7871d251223d20a1c1a312dd04fe09081e10392266c0f081c9010e022c0449279093e1ebc0a1871d027e07020f0c8b70d5e02cc4d081e10a4626220f0c0b3116e18bc94a8959120a04d423041c9810e4bf20e0c8b7005a0704043808500b6072494488f6839322dc01681c100b6260a09fc34512a9048609087ad027d0486059802d024221a209fc02d10ae068c42d87f7283d0486043808b0a06219a05dc0b3005a068c05d885b10ee21a40908856817702cc043808b010a02ec4f280bd930a12844e940bb8166021c04580bb24f61c548b184ff120a268409a9409126102ee05981a3010e022c04288f512ea13fc3d7871d035d02ce05980bb122602ec45b802d0346004442888f516ca49ec38d88fb0ece4a1c05e40bb8346021c04281c9017604fc4b79289026a3ee209fc1c9116e078435480bb027e18bc0d1927b0e321c6c8ab876728de16e41c3838304b60b8c1a89439129e0d1494a92ed057d078605d81c9016649ec38c91570b7226da05dc0b303c2072405d89f324f61c644db8797026a4b5c4e940bb827e02cc4b48345116e00b40e080ba83c3004449a81c9124a49ec09a87190f2e4b5c49541c9805a211a09fc0b3005a04fc43b801110a221ac0e48860839f215ca37886704b61e5c24e84d12a2245142c483c30b5621b20e4d3bb0eaa1e5c016808701124fe4433825b09a245141e1886d020e21ba09fc13f010e02140e7801116ca07245e241cf8166021c04289b7039e1d5c38d92891225073e0598480827f02cc45b8087011249ec38a875127760ca41a888fb122602f693d871d0f8e50e42958841120102ce01681a3016602f409f885b039e1b2c4a480cb12e5073e09f81a312d5072694293ba827f021c044813f24f61c543a892bb21d202cc0e186cb283e245a0e1c94b009a264a09fc0b3005a04fc365885c827f00b405e8859027e219c3ac9120817b22dc317802d0346021c04280bd10b625dc357851d252a252447a93bb0eae1c6c0d7d28912dd02f605988b7005a070405e83450d9602ec4c640bd805a068c0d7885912aa23c431f81c306ba02f20e1c087010a253c944871521d21a420d7c1af005a211c043808925761d643fc87570e36) (q (ReplayFast.packedGroup 6 0xf54632411da43a31ac56d811d18dd0ea6ac78ad2823b04749c24389a2d632ec6a193ed1a710e1e5b0852d16c50df65c08bab17ae2e5c12d946f0e7e1d443a4864708990de62c8959118e90ce62c8833886e70d1c83143718b9e192c57342518d5209421aac3ef18850ce61a286770c620a5c902815f0246494c4ec41159a520f5457f40b98a46045405c433384c64fa400a4331958a51945e5432d8ce216443169335297a12aa016c02d29a10cae016858a865300b46c84323805a1b0a190c02d10a90bee01686ec85c700b43c042d9805a47a2167c02d0d790a960168738837f06fc79d429396ca40bc5c9428ba8fe041ca4f4275868635cc19c4193883e064c20d426d8baa0f442d2861b0cd909aeae994d90549095608094ac84a319246d4424189924d0465841e98fba1d0407f41cd98922b5409a906682f32fa45b18b4b02f207a4120825104aa0734013870e84ab09445b182550046073212acb6304a2005412d825504d61d1c3f38c8d0cad09aea378c4e84ab18e41f485e31b61094e7078b3328ca37820e4c25b039109460f48b630ce21aac12882ed04a6096ca8f82550392172c2f18be2839319543ee8741243a2c0c0e48d3484ab2ff432a87dd0e8248746a542538c6219c406d8043002a18a430d94ff1d650946a8f870f0c621aac94a803f04c6098412d83452b4e34ec58886e32b220dc4a2182f324c2089c9b39587023d09065f48b4b02f207a45b1825104a636e46a48d7f1bba37dc42282411661094e4ee83451b7234ec24986171bba4e446fb917f16624f1423f88a884a307a46bf8df71c1a21d426b87e50fce1f0c3b493f71c1909061f68cfa83d32f845b181e917c20d2433886b31769081630f8ce505b619342fa41a78d5a3efa043c369010e178c0d3417997d205e45f342018b22451c9148f1283f3561c60c41e9839a53245da41e1983e2b540aa8135189107365ef8abd28ca2f0a0bccb63039a07840b5837f0d5219245e1910902f22f7a0f0c1cf29ea2f820e6c1cd174a077608081cf89e60b2a0e6c1cd09da04045d241cd97a22f0c3249341174a2e44a5581ff1dd9072609a83092a3e4ca20e1c8ff087d0706099948a837f37fc74441bb83f6272a0dcc26b23e106de08d8160827313d409c4157909a1ac474d8349036e0e840d18157073106de40c81b70c36213474d82e905d60e2400141b79032186c74d85a703460e620d7c5a70731068e2768100830b44cc2fc41578be23d44170888123fd04fe0ab883c81db175c2d1841c817b192459a40078022495c30780bd0896285412d86490c9a18cc32b87dd0e82001c97c946f0111001e30780bd0896285412d80ed0c66004c003813f0c920c6c531814396d6208c69740ff81fe2d9209fc60f08962854130864d1116186c30f861d1ff24a0c53081b9150a142414785f509060f341e04007817a183c2258a1504b61924009831b0c9a18cc30f907b0bae4804adc813f2506298414785f5032a001a09fcc8b104634b2076c60f0d5a19c434540bd817a1924009831b01da1ab4307867100d6310a076c6ad0c1e453c50a8a6304cd030660c958716b902f632486ad0c1e453c62240138026002c356860f0ce21a2c00886ad0c9218cc30f851f0a4202f460c8ce1142a46dc12d83a90cae1f743a0879501822bec90e8c6881830d5466a92d719a502f629080110c92193430d80bd0b92169c12d8b350182434c97c40bd8a42147c0088649166a02f412d80c10cb21f743a0946f16b903065f88b6d17b62b1c5e68135011502f6324851f142a2ef2009cb7f00160044356864d06fa19242eb907b28ba36040c28b35218d002e356864d06fa1924319800b04523604009907b0bae51745c28a5d19f631c4a118ce680271ab41d0800b044608a408186490c3e19c400982cb17ce2f6c0578c7315f2003409582ef22f20b3c5308cba815f0b2c5b682f528e62f32009c6ad001619c41d0864d1116085c1148d8102060df4324914306660034122943d06bd00361118229066629640a3811f2045002e3268649001a02bc0058b6517d62df40098bec8167096c06d40138b96004c5f7400b817a193432486ad06fa003405783a10206222c307867101da084ca1e868b19962ff400585d7027e0614863400b8d5a222c10989a908fe120c060821b02d6187c05983a9054e0ac40df8041218e061400540418b464fd2005d45d208e42e400590bd1fbe13140208f9481db19343248005015e360409f80ed17fa515ca0e82a707a24d7a076c52b0c9218cc30d86550fca1f0c6828043054e0ac42d1853b1b02094c821856d215e3f6c853908703e611ac8ee80ed05161b6209fd07b0bae517467d889519e502f63569143074102be5f38bf10a5a2f6a006c6ad0c9a0df41d0800d2285022e4218308801b0034057808b0c9a2f5c35686330c36187c05e85c90caa010c3ee825b07521d045b08121a43a2e3a057c00d015e09045ef40af8116003444a8b650d5a1934319861b0c3e02bc05e8bec815f1724021825b07520a9c5c9921d10461cfc1af916321b243e2021d3f10029003635686490c36183c338808b001a086c10792db09ea28d40b382731e42152a006c6490c9a2ffc04580bd00d20ba4081888b015e02cc1538b230b46010c006875b223e4fcc854908920b20c8c65d404388f2120c021836327e9) (ReplayFast.packedGroup 6 0xe3c03980c704c6096c1b6836b0c6219c42c881a72266413c06888af018e0104356800700164d2c043836d0c62194433885e316563c0c32985570fba1d0400780ff070e487427a9056834f298c0634115810e01cc1a4889906da0d7c3288271044a50f2076d32901fd034612e81e90cb1021e0d3804180e6002c02083492606095a020c0730692010435080128083001c346817900e60d24063804105761ab430d864d0086096c199800b00d2194418d86a11236446c0c88455032a09d4914845101da43e41ed835f0cb21f743a080ff112a2f5c1f58b6a8083031c039861b0086002c1a482db048a46c2005c0c70d5a01cc0348349000e19441b4959f010e2ff41af80d10c3e186c102800b19ca1f3423c831b288205ac02182a7055a246c0c8819500823fac9978f9c81a30da40d34073818e0344a64807317fa04520fdd465195901ce0fd80d1018e532458c836900e6069e00381a683f7031c06d80c70b2207ea068c073018e18c40038671002a0344621859126fa0ef447f912b053a4c220fdc0730c62001c0ded26b0ce252dc33e891881a31ab403980d1037a2d442f5865106d252ac003891b22720bba0dec0c701a21ab431880070a522572068c0730d5a0da48ae94ab2b3e0d0c00382230a9e3c3a039c073042e031c06880150446186c30f8007230a49ac0de87cd279a0d52068c0c700e6186ca6483d10b56517c14f407381a20914063864d01a2036c93581fb02d21a849d0820f0ca2298c904937b072e01ca0fdc0c70c9a034406d86a12742083c3289281048a298c0fd83971e4201ce27a87cf09b601ca13ac5c92451091635080c70ca2004c531831a841f083c06394c9002a096c060420f818e532400a80d10c36001c0a1c5c9283a0534927935e827356aca2292ac81a30d7c5fe80c71886532409c40c7818e083c0688c5f018e0d2c35681430a4e273c22d821f2879050e8e780d18286001c356824501a23efa12ed3fb0acd03460038143048a031c068821b06be2ff435686710c1e196487f87db0f3a36fc6e88cda84af0e6c00940d1818e194410d831b018e087c1a586ad07420ba406893d7264509160638369043e4c0c12288ed28790916063814304360d7c1c786ad0ce2194427a8f3b21fe37220a1c223018f029c58b825b018e178c328907b1916561c66d40a184520282068c34907220e6c99880131bb101ae4d482eb00d5031e0538dc880d7153c4f5400780d6001c00880c71a022c5c12d8082818f01ac053406f814e473a02fd21d21a632d2003c34b043601bc00385530aa21944356805f1352087c4d2891a80bf01ac62f805f000d01be29088c680bf14841a585530aa2004435689cf0bd63ea4586400780de001c10f85e9126e27ac30e8ddb2879001e356800700de0344353836d00be2c5c12d806b018d0346037806b0c3a4ac458b825b018f004468080839916434c66d406f800e01bc041806b1b91020e356851f226e23f430a860f04ba145435389a505d64ba412b93d280df01ac62f400786d256a41a1865107160c6c035834306d256a403780072956154c112943d18bd01be035834306d256a49b680072956154c2a8852b0d5a004432889a912362c445fe835f22922faa035c06f01a200540a1836900d601a402680c7010501ae0a186ad0c620da4035895d048a17445318082848b01bc0a1836901a20054318926b018e09d40ce828e8287050c068801504b601bc26782450cb21f743a08336848b034403784cf0489050e068801500de133c06382450285031e32685ef119e17440639168828701a4037806b1116050c0ca834900d60e2c1b586a1044a2bf21c5c0070f0d0cde5ae921d184d0346318851f226e53241e8941d016a0452037c6310d5a209c03785c901a217440a180690229050e318828f06be147c00a825b1656050a041c51f002a096c34486310d5a209c0039181019e0b6c16a92a301050a3e356834306d2257400386a72302141c84c411596d60d7c56b408386be020a068c0db0d5a18c4413806f0b4602d455b806f0b9200443568631104e096c2d180b51b3219643ee874101a201bc2d180b516b903461ea921d1872013408a406f8022495c318806f283a515c5fe85a1051e147c89b80d102b10a3e037824597fa515c12d85e304234be408fd0d316e903462c8814d249e4e7a037c06f14c601aa037c6ad0c62209c035811f069201a4a9f821101a20da413d806f2b350346035811f0d5a54fc318844b002a0844413816b048a470483f80d1071a431a068c34906fe427415d92a3267e481c0688f9d270e16bc6ab424586921ab400390c70d4e202c2a8855313524d22108d15b01220d243568369051e387400393b9044a47e208fc11f0fae005209ccad716d5047e12d808396d6434c611406b8d5a18c441380110ca213d40a38651010601ac18d902280d7286c08f825b00d6020c50585e3009a1d7c31b85cb0272208c08a413994462b7c0968c828107004426d406b823e096c31886510d5a19c428f913700d6020c4ae90ab17fa282c8b08c090422302a08fc01507a218c400a86ad0ca2020c338806b002216ac30d833707161a9c6a39259002a16ac2c785952992051c328827f048a047c09c4337802213d2121d46f243a32aa09bc137048501be523833700dd04763a080ff0f2a1c5c08e8aef195a))))) (q (q (q (ReplayFast.packedGroup 6 0x96c03987470fce2e04328863701121952039d58f243a0c241818afb05e6048c042400da5e6561c5b94007800e00345ae400f98fe31c48af8c78801b001c006864916d9003604d80a6800f001c30d860f001a34ec045800e805b434c4118c14802704d4566400f80e6029c006c0730026021c059800d09a63162006c073002602cc2698087001600b400386ab0c1e003c0068b2d1aee33cc69f8135193102ce0438073005a001c35586330c1e02cc007800d162e096c4818d6881673104043c073000e1aac338808705da02cc00a80bd84b602ba059c073000e19c4355808705da183c0168041002a186c9be852504b600442679009283a07e2043c073002a096c01680130c9a18cc30f808709a62f5c02b808502421d1c3f393aa80af005412d80571831021e00a825b010e02be8698c18810f005412d808528aa434c9c9882315dd01ce0168087000e19240088dfd00261aac0578107273e0f0c20684090d3e161c2928072815f001c01680870026096cac786490bd217ac8858a3511362f6a04dc0070c364c84045c3d127e23c3414f40878c922e140098007010e19240168dcb11c6132451a8215044e50f2043c64917b501ce5638957170900b6016806b80161c3a009c64900262f32020c3472b4d004e5e38041002a096c005870f0026001c008861b028600fa020c01300162f1c387861b04ea02cc01fcc09002f561c60d4013800e2f1c32686330026002c387800f01b6096c01f82b5002d00fe38780db25f2172c1be40178caa1f743a08243190500362928318800f18cc05e800d000e1c3c00b8bc50cae1f943e180411ba601ac01f94fd1bb901ae00b8d9f0083003400b8041017a18cc32b87dd0e8201ac00a825b28de334a035c00d000e02f400b863317422f1430d82750cae1f943e1856d0c025012020cb5f002f01040358c8b001a01ac05e8041000e18cc32686570fb61d243ee874119b6371c6df89911b5a35842dc813710c6005ca37808b0252021c6dc86a31a5a01cc8af408786564d0a035c633017a003432b87dd0f521e54020861b002a096c04d849f270a20b41e18047283a2d74057808700d6336204dc04116ba0104006801504b618cc05e86570fba1e5404d84b1026a01a431986570fba1d048698af30d46090a057d0d319a9026e00a825b28421f72045cb1728a62bda039c81b2a5d01ae3a08795095e5034a374041801a029c31980bd001a001c32b87dd0f2a0104387803f00d60f0c9c2914519365194594802318a901ae020800d000e1c3c01f80bd0c66186ca0e85ab0ca6096c3ee87950f5201ac03995ab228a011c03480879fee436c2448ff080e7507432987dd0f2a04e409280731936561c6784073a83a194c3ee87a90e821c3c24f80731046563ca378caf02463072039cae1100e302a035c7e50f861c3cac7946500d253f46368c7b18164fac0918c7680d31a340bc4041801a001c387803f017a18cc5b286570fba1d043ca89f10786029ca0e83d50c36183c2d5825b01fe2afc34a89f4801f187c007403f8c3a1a7c958400d8c9200345b6400f8d424a0a006c64917e200343248bbc801b004c0078649017a00b4881825b16a6008c01f800d19e900fe32482f517b60c1c563402d8c923002009c6491799003e3248bf8801b33b40a2808a80032eec2f18bb9001e041407b8103043e089407e80e7019a00342c886ad06fe004c1a4818d08620aec15f827f050a426c01694370636175408085a523ee0fd4000803f205240b430190108003000401fc12f05810006000900b2006180c803400180020b3401f8f792032405c80a901326663e5c244809a807f0b9c39d86d11f4e3dfc3018f80805b002c1a8838f03362db412d8293001628741c440138016004c1c7819b1779004e2c886310ce2004c2ea94390c924a8486693828027002c622400fab1e002c35685e90bd6510c53189a5079252d4353831b00260d24622400d8c62002c338868d0022454411482d302f228d418d8bdb015e2db457c800d0256450c8bc84488017002c06386ad00e6001c034865104520c6c33882ed028e15f41af8a1b2045002e03980c700d2001c01f86710d5a0bb405c83490ca2563c11582292236002c18d80130bd22692005c0c72b1e001c03983490bd201ac15d82db13324e5c11583c8800f001c00580c700e6096c00a9481010e0d249eb9257001e010435686310ce20a6402187d707a2189c5038419080a213c6e1810914920adc1749181071a001485a90af00ca0e94024802c800f031c0039457010e03b45b54007a4ae031c00380ed283a2ff42f185a104ea0842076d257001619643ee8741243a434c5b84007800e031c039806916ca045429483d1018e01cc5b5859116ca0454130800f1406105c0764115818e001ca648c85190652ec6c640ed818e01cc005800f00d20d24003852901da298c39640ed855a4f0c22e408781b6031a007c0870722021c00580c700e601a41a4800f002a0adc15f84570515034633881c2801f031c0398261010e0db40058069001e079c10f934f2886456a007c0c700e601a4003800f283a168413a8528801f001c005808700e6031c131826104b60d241b6836b00d20454007949f05764d2422b88af08aa120c89981930d1a17440bc8b2b0cb2034407687dd0a5a1d040908386801f0454020800b010e) (ReplayFast.packedGroup 6 0x18c41d8844707b102260448f310117017400c86310d0e099c900923307b2114c2184089803218c431792011e32390c01e80871e7e175c1fe84130b5e3ccc79d92ef000a484c48a86cd08da46e479a91eb1e0a2cd424987f0810f00642ff8f18810b473c5fc4045807a00ec7674019808a0064048802b011a444499540839a02381a039c181080a10640c48ea11e663cec25f81be80af18bc59a404580ae18bc9258057020618bc02292a504465224adf406f8c5e0c6a036c31b1d9501ae2e3907a80af0b5402b922f051a040c07240578452015c318800d073101a63188e1680bf1dfc17d40458d0a18c4343867f028e011202bc6310c5e2fe2029c62f20f5011642f83ce80870a441c94041a3e240aa01fc12d283500b606b8345004e050200bc0d7068a0502009c671296a01b41ca400f91e629c2006c06b001a2f1c006802d0026003cade8ac080272d9c006c02d00161644020800f0026036c12d9257007e003400b8b3d015e0bdc13a940a801b00345ad403f97262d6486981fb15dd005e016804124ae036c12d8651002e434c17b80892815005e2c88333001600b400780410026495c62b8651062e001403280db04b6563c31892f90cb21f743f287e70f861da49f58c6901560472009c0130536003cac7800705fa0ce401685910082529c0ac8b1704b6030492b80af25f1004e2c880072b1e18c400b90f90bd2004c0a683bf12163ae410040138b92005cac785910c62003c016800b0ce2010c2d1801306662b4c05b83450a521a2c34d8435019a48bc951401384b600b40208b2b0caa1f743a08631001e001c9358b3d0026011200bc04116560a5c01685910c62001c33880170b4a48a40ce83c305fe18b424d8c4b007d005e2c8804304b6003c01686310082001c2e485a3002e49ac32c87dd167a1d04022c0af060602d4179832c802f1644021825b0b92004c50c8b648027198432a87dd0e82561c1848013002d01062f1806a807f195c3ee8795095e30e2007c00f007e0d1c035800b169e18c4ac785eb008227d402281ad0352014c197829b066a493ca1340538a4e0f5c052822e808b01ac6f38b4f068e01141f3948c808b2d3c03585911e8a010a020c00b001e00fc5a7801504b601ac00380410b920302020c5910c620d1c8a3939f029a4a849c1924f2276494c2f4832f1e2500fe1a3806b038a002c328802700a60a5c2f1803f23be0af499385d70e460c5c6be8a5f24024e8c8458fdf000a0b2411f86df1f2a013c207832f07fd00fe1a3808d013a128c0d4943c801f01bc1a6805726da0114035803f010a322429088fd00d200b400580570cae1f743a0800f087a17742f1808304b60af4020809d01462484a1e83d90066376c4dc8fff0be6278c20f400f80d6148447e800b0a2e1fbc0d586270bc250f4142800f00e6017a042c069005a015c295936d1a02195c3f287c30ace36fa039c25b101901be02b8b4e80d300fc035806900de15442a985eb01ca3b9c04789aa80df10dc04f849526e901a621b852111fa48ec2f5943d013e259c9ba4057807e01ac2c8805700d210dc9be910280d300fc0358591000e015c00a937d0876002cac786310a4219c49358069003a44ac28585110bd601bc49f91f080df532c3418f8c80d349ac3388265060218b4285851107ce3e3202bc06b0b221d3c0118333002a098434c8622807f00b4035803f00ae008c00a825b0bc6495c034806f0cb2195ca0e92f90c0a0f0c86f406f96ba1f743a0824280d334a4a6393db1905015e01f80450016015c5d08cc900de22e202bc073008a01ac02b87dd00d1015e039803f008a01ac00580570eca1f7c034d0e10185015e034805680e700fc022800b0cb21f743f3876900ae01bc034c06919f602c466d406f9afe02c46b040698ea61d041a680691f3e02c465140698106096c9ef8d2c80af1d045d08ce719223e7c6cf4045805a340201fcb4f005a01ac2c8804500ae17240348655007e096c0214069805a380201fc7dd0e8203fc26e803e80af01ac2c8863100ae001c338914700d24e7a022c06b0b2218c402b80070ce201142e49457283a01a69828a6d24524c22022c6590fb61d240058069174200fc6148c1b181218ec0aa915f2a5e011440d40698cb2002c0348c1f18564fac61a40698fba1e549c2806b0786041c00386310b2206f202bc5eb00d501061a682b7050e0afa016c00700ae00b402086ab0a4a01ac18c800b0bc619c49868651043a0c748bd40418d56149403583190016178c338930d0ca2087418e81b31e0606d4750402d80d22d1c04284d300d601bc2c8802d0b9248a45a2402d80d601bc03980410ca61f743ca93850786041c12d802d16790216035805700de18c42c88c3b0116569a039c6390c763072020c05700de18c4020405780e6029c02b4069802201a2039c06b001601cc355867100ae53041a78011000e036c1e8829f294e471a02bcb5d00e601ac04d8085010e134c02b85e317ad021658b825b010a434c2698dac813701cc61c4087817a2c5a039c0730ca201ac2f1808720f6026c0538c8a8137561c12d80a7162d021e0398d64810b350457b4073810a01cc0434085810a01ac06d825b2b0e021e03580db056a2d72042c06b000e164400586ab01b6563c31880110b9209d41bc85e901a20aac4e78571164d01ce03585e301b6)) (q (ReplayFast.packedGroup 6 0x184433f806b16aa43b403a8351027501d631890ed18420d84616406b8c5e2d4a034c0691116183c33f84e30d4d01a61fd806111160b7c3c1405380a6017a030c05f0b9218c4309860f0c5e01aa02fc0610826397c01e8407008a006479692130d9a1dd402f857307f6104c7af84071e9e0e9434286870cfe18bc7b9847107c60f842d784c51d6a081c0bf86b508f23d44170800d10e6124427a81871e7d018623c803d0c6218bc0308f711db20ff405785d680c3018402f803d00d202240428409008a029403a808b0d9a484c059408b80321dd48dc80ab011655ec1938ee081573b148f58ec681173c747728f1b074a022a052c03d00be029412791c0814b006434382b7012718c45a7408580320212044c06100be00f400c83fd010b3cb476f80ab00eb0414472406d857e2d3a034c5af00be0064342860f0d0e015c09f8f5121ca37e2030c62f0c62397cac48e5f07fa392c2048e49007a38d472b80191c7e017c0308e3905c24e049cd8f87105256b47278e5b092e082c6614061807a006431886870c5e018424982d7056e0212030c0571cad017e02f80610826397a030c05f00d216bc00c86130c1e01841fd84070826171c7af8f4f1e5a0b7c1d280ef23761b343ba83e31f0e11c47b48f7301261e0a030c05f007a104c76f405f80d216bc01e80190c5e02240528ec91c6a3b7c7688ecd1db203bc0308409058e0114767805f1db601b4366877523723e1c9cd8ed3097e3a742de8ec523d62cd476384930bba2c72036c0191d9203bc317807502d601b202fc1f708e2017c41440a5814a397c2048e4900d2022472580191c7e02bc2d785bd1c7255ec397877f10524e6c05b8e5a814b022403485af003200ec0528f1d1ebe03bc03b86cd237255ec2de8ef0814b00ec03480890b5e0064309860f016210247968f490b8e03bc16382df00ee029408286cd1ee61dd41b18f871ed102c601d8069011202bc2d78019084202c478d80ef00ee1b348dc957b0b7a3bba05bc5792b5902960fb80a481630e9405880b5807616bc00c80b30d9a1dd48dc808b0b7a3b92059c01900ee01e4048816b02e6331474340b1874a00ec2d7863101de01dc366877507ca56b42498bb8815f16bc00c8f711cae3c9c7ab8409007603bc7a58077074a1b343ba91b90b7a3bec045c23b1fe9022601e83fd1cbe3dc4aa180571dbe00ec00c8f2d01de01dc369876f0d9e1b6c34286870cfe1584249808901161ad4256817309d62c5c0e280970e5239ec0e98ec2811715e471e8f7309763ad2044c6850d0e19fc6ff86b50d4a3b7c00c8f2d01d639ea034c08b0b0201a401e867f0c1e1a9c0448f731e9207dc72f8edf0076006479682c701de02947af83f3075e02ae1938f16814b11c4190409f803203bc0488f1d0d4a12e46ff8e86811719fc30780690d4e022c04ed2b92929022e309867f0c1e01a4353848d01162b8c490803d0032022472f8f2d1dbe39ec04dd30701d5024600c80ef01d239aa045c67f0c1e01a435385f080d3184c307867f00d2024404980d50bc24602034c52b007a0064034804501123d3c72f8f2d1dbe3d2407782c70f0615e403b86cd0d9e1b443ba876b0db61c840758e7b12423da41d383c50116133c1fd8f5f28d61bac7c3938f03e607bc32195148117006434286870cfe3dc425686b503be3314873818b07410226318862f0bad01160228e49009238d2034c409007a006472f8f2d1dbe03bc01d87830af24ae403b84530d9e486473d403d811601a401e80890c6218bc83d8317020a084ca808bfd1c4501a601e85c90c26183c034809b007a014e3188052811f16bc83d406980d2022400c86310c5e0fec72b8f271e9603bc91386d50e7a023c748935d1df60b149bb82e6811f18c442f81311d5e05b4165406980d2023c04e8e2902de3604716409d8c620eb2047c631075a01a40b981711b0239f2034c6310c5e2a5c51a403d8112096c00c86850d0e19fc317806907fa0fecaa18e5f1e5a3dc401e808f0d6a484c36686f7031647c408881131d6a3b0c0b88ead034a28d2047c63104ce023c03483fd07f60224318809d2402243a04ec687003222641fe83fb1ee237fc23a81831d6a12ec0828f730af210aa047c06907fa0fec7b88e5f02e6550c2568631151101a604480190d0a1a1c33f808f00d210847968f4f1ebe00f41d2809f0d6a027475a80ab014a1b3c90940ab803218c4343824705ae029e54e8266814b3bfc0dd8f170d7604240b0409f80323cb4077863126ba063c0dc81471dfe47c40e2921302121b3c35d86db1e2e02641568e7a813b3d7c04e809f27423bfa04fc16d00323cb407793e70d9a2bb47b986f70216478c8728f48813b184c307809b92c6171a034c0890c6218bc20985d701360c6c3188267266202240c5814f020a0064309860f0c2e1a1c317861508f20c5c114821323f2272c2ae82bb1eb6248438980691ede56ec74a409b8c62022404d818b0759026e31880892746026c0b08e7c813718c49d18413013605943188eaf1d4e12b40b98a88813718bc044841303063abc7548dff1d6215e459a408f811218c43178e4b1c92397c1d284132746175c72b85af011e38b404d8e291bfe12e43e58e5a813718c40be83ac811f18c49d1826700321a1c25f8dff07ca38a43bd83ad248a4e54898816b0862056c0eb8e30811b) (q (ReplayFast.packedGroup 6 0x1ae035865528ae505412d946f16f501ae3ed90e9265901865f0816b11422f945a58bb50246018201ecbdf00ea00fc01e8c7d161234745d0813510ca35d201ecb6300ea2f7c55e817900ee00f40378d4c807b0bdc1ab8c3325ba1d0c12d803d010628dc03540838b92515c9cf8e18807b00fc70a803d1b2901de5c894e305ee0d5c00792dd0e8604d412d8df713f2377a03acbdf16f62af401f807518fa2e8409a93ed1ae901d655e8b7b16c601d43a085b91bba2af45bd8b6300ea1d042dc8de116f62d8c03a874128de096c4f38b4a80eb1d8c1c1835d02f101ce00c816280df0d4c69e406185962f445b18241178500fe01f806117cd01b60038a6680d704d46f1406196c62ed40308be100162fa405c806b07a25072035c63513c2094c09181c901b501a658b825b190e561c66b406197c20184a0e83d1187901860f08c0c807f0404276847b02f22af41658bd117be00fc5e1405f81a6015e0068bfa808b172c1bb403d8c6a172c2ff9353265a31fc6648d210fe60bd43a9830d0fa60c9200cc019007a06440374019807a006478c804500c23cfc02b841500bd018601e841900af015c79d4045808a3ce401e86850cfe18bc0438f3f080a10642088f331e76161c79880730a56018451a878d1d5639ba030cf3b001a3734548405f8c063ce2022c03d082a011479d405389063d7201ec053007a006402f85af00d2018471f8f011dca56048f591b90d9a006431891bb00ee01ec7648035007205ac9d181491d0d0186034805f0b5e014c01e80190c621a1c030826727462a7400e823900d656040368ef9058a55e48fd91b90e761b34173837f00e901b600c95810d0e18c41338a9d047200749d185af0d0a19fc301806d06fe020c03b807b007205ac0a48e810d6a2c542dd8e8e81071b3436a91b90e7a55e417382c31dc101b6317860300321a1c3188267153a08e400e82bb24024e8c2d780750d9a46e4abc80052a3a01b203ac07700f600e40b581492b6101ae03480190d0e18c40308267153a08e415d805f0b5e014c01e8e531c72180cabc8e5f0e5e16ec3bf806a80db3bfc2d7806d1dde499c3668775041216ec778406d8c620fdcab395b91de23bd405486e702961dfc74086d727cd01a603492510d0a00f4124923300ba118c3188bb880d300640308ec900a63b9471f803d08523c8a030c05300be16bc01e80190d0e01840348e531c72180cabd8e5f0e5e024c2dd877f057e01ae7258f8704125702034c05f00a601842d7803d00321a1cac080691df2180c77f80930b760afc77891bb0d9a1dd437382091dea559c777406980be018401d85af2af646e4366921280c316bc029803d1c6a3b1476b8b150c063b442dd8ede80bf00f400c86310c5e175c83d8f2d0c023db2029c0190c621a1c029828300be0adc5a7405f803218c43438247014d014e2e2809300a6017c2de8e5e80bf014c02f85bd1ebd017e02f80530b5e00f400c86870b7a3db420f8061057e3b7cab3803b24263da494886e680bf006401e80531e5a16fc78e8f2300d239ac02f8ec9003238fc01d803d1e463c7407885af00d6103478d9235041101ae01e80191c7e3c7420e8f272ace3c7c1d580b480d30064791805f0c621a1c04a806c80bf006431880610dd20c4478d8035070a39aa029c03d0b92171421180530c5e065418d405380323c642e485af007a014c30185c51ea6107c02f806180ba1ba202fc0192b0218c43438ed7007648fc7b0956700d9014e01e86031ca500f6034803d008a395a01ec069003200f479380458c6218bca92403d80d600f4030804501de017c03b86d50f4a18c431780530b5e17340418a970926087458b406b807a018402280ef00ee1b348dc80691db201ac7b28075127a426c1938f1080eb00f40348ed900be18c43178efb20f616bcabd406b807a01a40308f4b008a03bc03b86cf0e420e9c1e3406180d200f41f9806105be01d403580891ec901ae00c86872ace111c04282bf162e01aa044c06900ea395c00c8f27007a3b6401d83f31eae3d0c2d7805280eb0fcc03082df1116006403a8089011a022c04d8783013e3ca2045c0190d0e00f40488ef3056e017c2e483f300d252bc07d808d011201d403082df1116025c01d808f03be022c0dd8f5a811711dc045409787e63b44047803903be39fa048c08d011201d401e805f07e6024404d80971da2399401b808e812f006434382bf0c621c2c317803b24261b3c36d808f1ce6025c0e295b3162e2b64747408f8c6218bc0478f42813700f402f80190c6218bc78e8ec90076023c91f408d8c6218bc2498082811301d401e80190112111c2298ed31e3e026c73a408980be0fcc03082df00d2222c2e4808901f652bc23c808a811301d401e83f300c20b7c044803d162e18bc5de4089812200640e280851da63c7c73a91bb2482025a042c6850d0e02240464075807a0fcc03082df0d0a1a1c03a8e4f2ace111c04680850113241c966407580ea017c03483f308f2222c2e4808901f652bc045c8a90931022603a83f31c9600f471a80191c7e017c318862f1c4a02140e280970dba47940478f86810b006434382bf0c621c2c31795b3162e2b64714407587e6392c1d5846d007a38d400c8e3f08a638940f180ea80d300f400c868707f6018403482d7056d01a61fd806105ae133c03486850d0e) (ReplayFast.packedGroup 6 0x2c013804d016a0114011805700be030c01f40fb81a22b8a063cb930187030c09e806a818716449f4955f027a1cfc06887510bc20a1414a927f0332031c06b80c3006502161a580c10109021e035808681f32a7412393ac807b032c01e40f79fb241540e39020819f4a9495140c7818e033c06b40f1893a12ca03bc077059503b626c853706ba076a075d03309f24112073c1ff2365039603580d101b1037627b855e81b713dc255403d8a2a00f206cc5170079035e28c803c81a7146c01e40d1886e00f2067c43d00790336219803c819706c401e40c7894e00f2061c4a900790306290803c817b147401e40b98722447205bc345293502d6ac78122816704d43e040b197462f741ae8b78815f354c55288531c3502aea7c8b488143563c1bc4097868a072a049c53101b9002e0058bf880eb002c4fe405f80162b1a02bc00b1735014e0058bbc809b002c5a9404580162db201fc00b1799009e0058c00802b51bc90e8150801b51bc90e8c148017003400580151805002e00a800d170e00fc06d825b0016009c26e9312804f00540068bce802b00fc00a8045004e014c0268bca80a7009c01f8045002a002c5e5803d0a621644902815f1b9a17241004027807e011400a800b09ba4aac013804d00e9009e5dd800b008a0054013946500a600f43658b6a80a713740294027807e0114011868d004e0052029d2ab0fca1f0c95f404580160d4c5a4403f80ae00fc00592ab0fca1f0c9458566807f17f40054015801600fc00a8b95001a2f1c5fd84dd28ca503c5608125008a03e45a7404597720056022803f002a0034029805f28ae096c4c5931480bf002c32c87dd0e82487412d80db0661014e01f800b156651945c640458016137401f8b8d008a50741e88bb0808b003400584dd179e13ec12d80db1795005600580150046548400a802307a2507432c87dd0e8200fc5a880db23262d0200ac00b0ac2495c00a825b023e00fe5b38b5d007e2abc0118b3c807f2d645b0800b001a032c5b7402790922b141b28aac801700fc029804500a600fc0138b4d167a02845878b450016504c1e882291c16507404f936680a7009c01f865100a6017c0498bb9002608a40a3831b013e3a2a049c3490172025c01e8b5d17762adc5c5813d1761017e013803f00162d945f58b7d17262fcc18787f505f1014e01f822317d6008c5db4027807e014c02f81c50446009c5f5405f80a600fc02f8b6517d6229c5be8abf178a2edc09a812317fa055202fc677002628545ae825b17722dd4ac388930b920de45fe4053807e2d3405083430cee1acc5a2404584462d32013c03f008a088c0138bee808b00fc55f80b9156d00fe02f80b1015e1c3c02f803f069a008c013801504b602cc292809306ce49941428bbf008a2d5c3278b70808b01140558b5900a60be2055c635282a51ba01fc05f007e2abc558830f0fea0034a0f8ac8807f02bc02f870f001a00fc3878b6f170e2f3c5df8135075232645ce403f8c6a02ac5ab80b516e200fc1109538816b222c0918b74815702ac68c8a5a8167017c5b28b7d061e1fd4006941f17e502be02f80af01632d6c5b98ba10e1e036c12d90d309a62e8a057c05f167e2cf40068b5501570c3c3b288d280bf2dfc02f8ba8814f4cc4064409b813600f2046c5130079018668b8d3080a718ec3f987f50ea61d342264041843601041a58061057e3aac020834b00c20adc92482bf0146036472082811c76019416286750ce60dfc1c78f09010238cc22194ed23e649d4029406180823ecc1a586730cee086c03092f7003a511a030c21b1d561cca020c21b1e420a041a5838f01020e6c33a8673008211fc22140418cf619d433986770152235ca19804080a711941524019825a237c26a87068027148c046401189da006412a8013002200f41e1821d167a2cfc5568b472922255a00ccedd00c24d8400986af0baa0c7c00c83fd043a26e4980801f29061174620401980264d842ea8019083a124c62040199dba04047b3401389da006423c80130d5e52d42bc857f020a4f447d093310342045a00cc01909da004c9b082d32402014a04fc12f2b5d00662768019083a004c02e84ed26c2168c13480110c9219c404f4019802613b46958edc8027004c081801305aa13b408082f080270044324867115d2029c15c9477015602bc6fc93d109e202c42f480192956004a058c0a70c920ae405580af11ca4e5a057c54f1dcd02ae276822704a9029e05580a70d120adc292852315d215fca5a80f720620b6c07240ab8afa029e2768ae91f42153c2a688af019e4d842ea943d17ed006600c826a814b0064220409f803252da04dc019104d025e00c945a812b00644fa409380323952048c01921fd023e00c9294811b0064499408b80323d52044c0190765021e00c9136810b00643454083803218b203bca0f160204cc56e4075a62e00f2037cacb052501ae28f803c80d336bc53d815319b90136365804c80c3040418a403f86ae0dda01ecbe1169600f40118bb4807b2d2c034803d007e1abc5f3403f807a00fc0398bb4807f00fc5d2806100d22f9a030cbe1007a018427881a117c62e44007817880c301841654069807e2e940348c1f16c600345f482f523a20732034cbe1007e1c3cac7859116c600345f4951f00d60d741ab8cb115a6279c034827d14d5)))) (q (q (ReplayFast.packedGroup 6 0x2a8414b85a9008d00ee0058285008200dc61784f300760014024866b0d0605da024c00b000200dc2798edd185e187c16e833f008f4994852403b8082418411e80351e4a1b3438f803b1f1e1044856804904bd00ee01d80788083002c2ea8035266248049d18267008200cc1248247210a00140238f8f1e4a1b3403d8fab01de3f641589092808f000400585d526624e8c90080410066091c00280650492421411c826707fe00dc2798edd20aa01fc2088405215a42cc1d28051008e0b3c39a819f2395011e0238ed520410146087810d208205ec8104041801600dc27990bf20aa01f402e805500b23e3c8568fd901ee40840748728806f0b2c01ac035006e3e3a01ac00b000203f40b58ed51a4a3c848da805120424104830801d006a42b40b7810b217e13b42019509138a42cc8df81fd074a0014852830b064500de038804100c600dc7ec4063800205ac11881e703be07947c18276808305ac020403782d600dc6c09040806f00040b58231006e03a4038814f04ee074482a800102d652c484981ed046207146b380632932525c17280990db21c24171826f0a5e039c8604041801613b485f80412042489482081711daa3e3a020c17302de3e3c692904080532f3c5ee8b6f008204d40148bf327da2e1a020cbfb15922efc0118b5480532efc601800b0d5e2fec5b788bf0ce62d544ff807315922e740618bce803702d406340139782004c00d800117422f147018b768043002c17a946f0e861d141a887c30c1250e200dc00100162f3c1c08250803300041a282970bd61c42009c00b00222f3c005800117421abc5e383711792003c5a38b8d00e62ec2000c00b0202000433280770d62008400d8013069618845d8401380520084009801916ee2ae41e58bc0803700845e34013802600845d8401380160404000866500ee004c00d402f85962df42648bd2805307740054021801600041898019004204cc165402180422cfc00581010002199400c84cf05ea0acc25a83c3005201ac04040299882451c621402180160404000866500ee0c4c00c84cf2876008417a82b3096a01ac1e1802914fa451c53c402980160004080866500ee50ec267801900420acc17a84b5078601ac2648dad228e2eea010c00b0002006408084cf004201ac528882d0f361d1c182830905e6096c0148d09196a47d494140298016000418981010cca1ac401440218016000408086650032133c66f8cdb273e4f648a3401b80160004189801901560bd459f40018036010404f800b00d2010400d81470042006416581a300da00140008157204e02142d9901d260200bc0b282a31fe502165618bed150e2e02000c00b0082068c034801b028e00840008101080240740c280df008a059c81284c51fe501b6020802100360eda034cbc100422f5c00580410596000400c8101099e068c5ee81c10fe62d241a4800b0082006c01080010d624c441a883a122664412020c47b001500866aa800a800301345a7804d008200844458001010e002c32483490f0e0db400d847b028e006403680110c022f1c42f900f015e0baca1e404180163a6c20981008043002c02680190042006c5e38135204211ec0a3402180da006c0268b05008201a4010801910ca002c00d847b013d01a600d8ab8809b066c005404180362aea010c00b002201b45c9801900362f1408084cf157e04d4aaf87450f3212c424e8bd28037002c00d834b0002200c35886710c42466c62f401b8016006c3588095004201340208ce2809b002c010801b0d6202546da404180160084358801b012a086c540800b0042006c35880950032040c6d34021803600840058223178a1ac404a821b0032336453b81031b5500f62958531018200f2010c00b1aaa506400d86b10446025410f821b0696040426780410a560082020c00b0082006c10d8d811aaa1ac41118095043e0d2c08084cf009a0084822863d00d10136005801b0d62025429b8cd48083002c6aa801b0d62088c04a8677043e086c1a58101099e19040108531010900866c085672a1e1ef41a890e926ae0084034904480430134a7b80c101960cec31580d68037042402082230436002c3588021172629dc00d809a8043024c01082ca8127002c08084cf0d6234a466980930135008600580190202133c358813301fe45b401080848083002c10f834b0d62200c020920b124d04265e7836f0016006408084cf026607043818175003204249a08bdc821349b465e41078baa002a00dc00b00320404267801b14a22f1200ccb5d001600644018b6a8083002c3588041012100660058019227e2daa00cc00b08f6288c64e8c9115ca0064638401b80362d92040c00b00ee0e5c96740778016040433b86710c324a3440c831309da53dc0408147020e39747f78e2b00ee285c50f41078016020430c88190626040427684151d563a9489992708103002c30c881901021b9488a40818016186440c8313026238bc005928d0ce2040427694f71cba07d4031838f0736391c0408e41058e109c8f98e6708e2131416c91e507c20e8c23f90d68207002c0a982f50202133c0ec40ff8266070468840f196f22df42688b7680eb26e4046405f897e2f5a02bc5f103d64c02029cba916fe2feca048b66809b0d8c022c0df22e900fe06885970bc20a1499c4027826a03c2005c05300ea) (ReplayFast.packedGroup 6 0xe0308e790012000c03b81510349000e03b8151275a01b430d81710005007e0308417082200240a8861d00da1a049d6801f04f2116200fc0090c3a01b434182bf009618ac0a88061082e10140338077003e3c2405b401f808a109c313806b003e054407b80a115c633a407089bd02f2158c9f980f080c300240a88071027a186c2a58398801301dc0a88009025e01c409e86830c3601842058a03049210c4490808c80c30024097868300e2186c027807702a2018403783d104d20924218844f011901be03b800900c20fe409e8045084e007c03580710c36013c12d8067000a05440458285049209a404e80f700de158c0508ce90176056485440a182a217c204ec07702a202842f8408b827a011421380710c3601dc0a8808c80c301c430d812f0d0201dc20d85a5140626e412484590bc23722004c04f00ee05440838405082e104490093a304d2093412480090cf21a04341812902460294030845901b603442f8406180ee0544022842701190026027810704d209242088417080a03f48da8009043a018434485232545018620b804f01fa46d42028411001201b430c810704d2092400f93a32402029c04585871a9e12140308345245a26ba030c15101ee0614853809d214100260838269049209340308008813b3f5c84f90eb207501860a880e300ee000a004c10704d20924126807702a200249a7806108a202362f085f080c3054403b8045084e2b8c2f8400980da186430e810704d20924125920104b605440458463008a109c004808d019e03dc030809d2151033e23181a3068a0cfc4d7819906a2544c01d8cd507ba3212033c06705ae033c4bc812102fe01b418893ac819f06040c68fae80cf0b5c144812102fe01b4341848701f101160a8809d008a4c7495c86ff019e42ea022c15100ee02c404e813b003e03cc2348045008e42ec4c78279000501160a8806b00ee05bc0028067008a42ec13c9535211242a411f8a4f20b24b9482293f3097e2de20b7c2df00ee1b1209dd091128e425a04ec0b100d612e404e899d003d03960838bb8816302c404e801e819f0414661409d80ee054404e40b1a11e01ac0a886032172021402390b70ac62eda035c06b00ef021409d406b82a201ac02390c480d705440358bd7005214dc5f6406b82a205bc0ba90c702a21f8400285f100d6068c2da80e500ee033c058819b2a6a429a03bc4c10a6e2d945be80770f8a1fd49b540e5969214dc5a6406b82a200a40a885f102ea431c0728b490342033c035808e819f054407b8177214d01ae34489c300d6030406781a582e62a82072c52b098a14dc29e9043020e4b940728dbe83470544014417582a225e400285b302df015c85a4047808a4b2a01bce3d02dd00c60a78036805700c4015801d008d0186030817519c506862988bd282f303dc0bc835917a50006000924c80a7000402940cf8002033a058c0010161004600087108017004400540a78002029a030c00100c101be000806e833f002c0008250833b09b4005419b8002117a0c9c1d50015016e02d800a831f1a74005418d80020a320c4d19b0015061e00093fc830b00049324181800248ba05bc001016d05fea52800a81930004064417d80024c2a0bdc0011aa105e60008aca82ef00042e041758002345a0b9c001241905c600090e682df00047c1416da27e002a0b2d1db0015058e000923082c300044a1415f800240da0aecd330015056e0008cc682b3000465b415780024a6a0aac0011345054676e800a829f0004a96414b8002359a0a4c0011981051e7d2800a828b00049154143a6c2002a0a0d2c3001504fe00091d4827b19bc005413b9d0a002a09cc001069d04de279800a826713b4005413189e2002a097d10f001504b6333800a82571aa400541298d5e002a092c65d0015048e32d800a8243192c005411f80022dca08ec00115e1045e0008d8a822b00046664113800232fa088c0011751043e0008890821b000448f410b80022e82084c001173d040e0008d608203000455a40ff80022b3a07bc00106e903a6000823281cf00046c140c780020dea057c001046902ae000822c813f0004118409b800229ca04cc001190102560008d84812700045d640878b9e002a042c5d3001502060008c1680ff000452b407d8002319a03cc001199101de0008ba680e319b4005406d8cd6002a034c001168501960008a3a80c70004668405f800232a202cc001171101460008d208093000418a404786e60f4a020c00109a22e8a01dc001174500de00091c8806b00045ad401f806a0b2c00584f3217e00ec2ea85d3006e4b948208041043a2f5425d84bf218242cc8808405003e4f3c0cb4041801600ec2ea84f3073d00ee005803b006a3a6c3e482cb09e619b496083988077002c01a803b185e0b2a01dc00b006a00ec0e78edc807700dc97280350596002c01d90c30baa4e8401b84f3217e10b41348249049a01048608ceb19d217c2020d085000a410401a81f5097647b4001873505c21bec185815c807709f401b92e527424104002800b006a0b2c2799301217e42cc2d9805e806f002c000803709e630bc76e803b2186010412d827d274200140149301216616cc5b48bab07ba2e02020c00b006e13cc01d866d0c364b6476e81ae8077002c2ea8b4f0016000401b84f31dba30bc01d90850be2)) (q (ReplayFast.packedGroup 6 0x1c00480150e7e43a43499311006d001e00f8001000e00bc0c9861f024200440cf802d0065007e000852317750006003802f0252010401e801104b6067c10e808f032618cc090861d026203dc0048129002a1cfc8748693262214ac5eb800106b214f403a40098326186c0a48177043a00540b087450f32009ca08815a800f00bc0088009000e04a40c9861904ce04e4a608b448013002401781930242067c0bd8f508013004401781930242461401c924f04ca4cec020825b007a535c01281990026002418487450e362c6c5564009803e00241ee8100808703fc1ee8acc8073013c02e803880832d9c5b5816d16b900460218045007a00448e88040808b0114021803d00222dfc5fa85ff0c890116021935b007a2dfc5b38bc7169e502409a8bb902fa2b02021c111273e024a020d39f17050046008804080770ed45b44011807a0114008811106ba2dfa008c047008a00bc01d81930c3204a40cf804300e6024407b801302320044816404797720116017803b026204a40a0403b8076010c022939f00462eea022c043007605f45dc4043969e4e7c5a8403b8076067c01e8b7d157e2f145b281350b721cfc8748053273e448c04a936b1c4100ee0098041033e00f401d8ac5273e0e6201dc135008600ec9f6811e808704d4059940916f101065b5939f16cd00f60cf8028806f14f45eb400182be0002018c39d0001007609280008023062c0004007843a00ba001c0850002000c0ca8048800704840968129000605c40b981430bee165c003912304b6004401b40078286048409681290731000e00182d50289000e090812d000600740548031000e448c12d8037828600a45ba810907ba2d72018c001005e062c0018121025a1a0c4568183003a074c05185990152083410c8129028647342e38483018a1574090812d0d0622b42cc85c702860a8419e93ad04b61a04a2880d90252372446783c316d634bc6d88da3243a127439f874521d21e649d384af09a2371200ec02f041a048409686830432000c456814305760b5c8e682a10b1e04840968683000600bc4568219041a47345fb40038286000c00e8031147a314c0858c1b01da311a018c143000600740188037148628e41ad8a3e806f00dc01e8c1d1ae2301a01ec35b017e302a01bcc2518b613246094031828604840968129000600dc00e80310d0600f402084df209600ec0a992d500c500de094809f0d061a0401b40418286048409686830252000c00e803d01360104021403d80ca0204018814b013e00f404c84c9007500f60ab800109be011419d862b036e00f45cc83df007501160cc84fd0195010e96a803a803b04840968129187e504c62e4003824204b40948b4d0002050c0c8800308460f6c21283c316aa2d2431f8537168e13442634003820a000c06a80df239a2d42001c0010322000c1f988cf169d000e0a181210842000c090812d0cf21894044815d02860b5c8df801d0b3648541ec84470bc100e6098890e80674acc94182972746080c7a6402f80920002008c1072451002609a8012800f1a0c16b80f905a2485c0084003a1a2179490a40018012000c0008137000e00bc019803b021600d401c9135059500e603f807d26824ea402f879321d23edc031818f022500ce0018009000e00bc0008137099e0b2c2b387bf0f2a00cc5ab8b7927522dda019c001099e159c3de90e91d7e00a40cf804d082610345a7923d1771001e0018007005f00045e28b65026e00ba003c001026e002401980290596001c095804d02222d3c0c48bb122122d72019c53700760b2c5bc8bc1017e2d82004c0030012000200fd4cd16ad002609b809e800704cc000c0770002000c09e8005820e2d3a001c0050002450c0a88003020e06740228427270617c2002c00109063d041f8918502ca000ea81806a8003019c0a88005000600049728009003e0384232818d02ce38dc0b4816b02363fe40c28f8b20a6423480d82c501de00e419481f1090a42a200fc00100ee054400f816701be17e200fc07702a20554019801f02d600240018067000a05440c28f8b211a420c16280ef047e3cac03d403380ee0544550401f80120004972807702a20d14550833c80130004972815102f6053c3db80f711ca0cfa000c00302a200240bd814f01ee0d1405c81fd003e031c45d8197006600040ef82ba80670d1409480730d4a010c5dd401f83fa0b2c45d80ab015e09cc0e881292276187c036400980ee0544004818702a201dc00480470be2015c0aa800300ce00140cb801f2a36477c0ef8170803f065c0b5815123c206147c5903b211a414c85090a9058a03bc6ae400982a201dc2f8805702aa000c0338005034604a409e806d020e187c941800902d6065c8f081851f1640ec84690532142429c5bf82c501de357425f90f1007500260a882cb030a27ba001c07702a2055403381510012032403084170822000c094806d0c32187c30d801f028e148c02d938b046e349476a81ff08b20abc675847d04b2551406e80cd0065007e001812900c2105c004801f28ee0ae4921858701fa3b9a00fceab01ea012c10e80ac800701842028151003e000c02280b1084e01c407a804b015a3c24045806f29ee030406b406f884e01ac069806f01d5022e722807180120ae403b815113862a8415f80e1069a03a2037c4bf1765) (q (ReplayFast.packedGroup 4 0x3c55f88a7178a2fac5db801b17dd003e0058189176d0036000800d020e2d9a006c009001a000c00082f528de1d143e1800f006200743a1881f0ad1003e0c48013020e1804a038ac0801b039400040098006002c5a68b3d14320082001c003167d001e08080910211000e5ab800300522ddc4438b7f17062dd40c480b51562030c5b8400396fe000c0118b7480070004043868d023e2e04003800f002e2dc2000c003007a004412d80410002001e04983dd170500060008011033e001c0168591228e49ac9c18d73029a24bc92794692a6a11fc06f802b06823ff407d8b44800f0004008819f04ce4e8c14b815523be025c02a827b2a6a0aa2000c0150002010401e801104b600246b4801f0e7e001c32082f507ba43a4081811701ce01449ff803e8013003400480150082004412d80230006001c121401f801a0054004804119b601e40938cb4801b0054020803d0022096c006873f21d25434348401582c600f2004c03d02c600f4020801104b600543a28799033e03dc00381210012099c02187cf002635cc2c788cf026a3a3404183c328cd0026008825b0082005401e873f21d21a44303864100261d0c03c811d00be0454089810d0185001e39f90e9007a4c4494986908003010401e801104b600bc0cf8193024218cc0008525017a) (ReplayFast.packedGroup 3 0x82000c12d8001000e002c002810717722fdc5e38beb031200645608b95026a21945ea4005800a0002003c00700d200a4001825b0222047c004816313ce024a004c64102161a443f987410b7204040118108800f000400180070052096c0048b81076a058c59f8b7f13ce2e0a004c001000e021c5bf400780520d741da8085020e2fd2001c003001200a400383dd16ce000c0048029000e0d7400080870075001e01a810f0216003409f80010062001a004c001006219c4004800f000f001c034400f8012043c01a810b001b01a408881090126030c05a80588013002c004800d16ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33176 : (runProg 6 (evenMask 217) (s33176,get4 s33176 0) p33176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h64 h80 h84 h90 h91 h100 h106 h107 h119 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s33176 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3935 u106 106),Z7062,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4691 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1852 100),(R (R (R Z5188 u20 20) u53 53) u84 84),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z5798 u53 53) u107 107),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7633 u28 28),(R Z188 u84 84)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4858 u38 38),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),(R Z5351 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),Z6118,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4279 u90 90) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4969 u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5489 u91 91),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z6450,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z577 80),Z4466,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),Z5631,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3661,Z6746,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3995,(R Z7132 u28 28),(R u65 Z24 65)⟩,⟨(R u80 Z799 80),(R (R (R Z4751 u20 20) u22 22) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1868 100),(R (R (R Z5216 u22 22) u50 50) u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2958 121),(R Z5843 u53 53),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R (R Z4160 u20 20) u84 84),(R Z7734 u28 28),Z289⟩,⟨Z1073,Z4887,Z1073,Z1073⟩,⟨(R u57 Z2095 57),(R (R Z5388 u90 90) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u119 Z3255 119),(R Z6194 u28 28),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4326 u38 38) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5016 u106 106),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R Z5515 u50 50),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3489,Z6512,Z3489,Z3489⟩⟩,⟨⟨Z620,(R Z4559 u106 106),Z620,Z620⟩,⟨Z1654,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1654,Z1654⟩,⟨Z2596,(R (R Z5712 u38 38) u106 106),Z2596,Z2596⟩,⟨Z3722,Z6885,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R Z7252 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),(R (R Z4778 u22 22) u50 50),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1920,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1920,Z1920⟩,⟨(R u57 Z3031 57),Z5988,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4191 u22 22) u90 90),(R Z7760 u28 28),(R u7 Z312 7)⟩,⟨Z1129,(R (R (R Z4915 u20 20) u50 50) u84 84),Z1129,Z1129⟩,⟨Z2200,(R (R Z5433 u91 91) u106 106),Z2200,Z2200⟩,⟨Z3323,Z6284,Z3323,Z3323⟩⟩,⟨⟨Z477,(R (R Z4355 u53 53) u91 91),Z477,Z477⟩,⟨Z1499,(R (R (R Z5059 u20 20) u22 22) u84 84),Z1499,Z1499⟩,⟨Z2423,(R (R Z5555 u53 53) u107 107),Z2423,Z2423⟩,⟨Z3564,Z6576,Z3564,Z3564⟩⟩,⟨⟨Z650,(R Z4595 u107 107),Z650,Z650⟩,⟨Z1706,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1706,Z1706⟩,⟨(R u119 Z2651 119),(R (R Z5734 u38 38) u53 53),(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3760,Z6911,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4083 u106 106),(R Z7526 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z4811 u91 91),Z897,Z897⟩,⟨(R Z1975 u118 118),(R (R Z5301 u22 22) u50 50),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3115,Z6030,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4231 u22 22) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z4943 u90 90) u107 107),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2258,(R (R Z5462 u38 38) u91 91),Z2258,Z2258⟩,⟨Z3380,Z6402,Z3380,Z3380⟩⟩,⟨⟨(R Z540 u91 91),(R Z4407 u53 53),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1566,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1566,Z1566⟩,⟨Z2454,(R (R Z5602 u38 38) u50 50),Z2454,Z2454⟩,⟨Z3614,Z6654,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z690 80),(R Z4636 u53 53),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1787 u36 36),(R (R (R Z5166 u20 20) u50 50) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2770 u118 118),(R (R Z5764 u53 53) u106 106),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3861,Z7003,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3975,Z7103,(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R Z4733 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1856 100),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2946 57),(R (R Z5806 u50 50) u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4135 u20 20) u84 84),(R Z7649 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4862 u50 50) u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u56 Z2038 56),(R (R Z5366 u38 38) u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3209 126),(R Z6130 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R (R Z4291 u50 50) u90 90),Z387,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4983,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2330,(R (R (R Z5495 u50 50) u53 53) u91 91),Z2330,Z2330⟩,⟨Z3441,Z6460,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z583 80),(R Z4523 u38 38),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1633,(R (R Z5102 u20 20) u84 84),Z1633,Z1633⟩,⟨Z2507,(R Z5638 u50 50),Z2507,Z2507⟩,⟨Z3670,(R Z6808 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u106 106),Z7140,(R u65 Z28 65)⟩,⟨(R u80 Z803 80),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1893 u38 38),(R (R Z5225 u22 22) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2962 121),Z5958,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R (R (R Z4166 u20 20) u50 50) u84 84),(R Z7738 u28 28),Z293⟩,⟨Z1105,(R Z4893 u50 50),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z5418 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),Z6206,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z450,(R (R Z4334 u91 91) u107 107),Z450,Z450⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5021 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2396 u106 106),(R (R Z5532 u38 38) u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3501,Z6522,Z3501,Z3501⟩⟩,⟨⟨Z628,(R (R Z4568 u50 50) u106 106),Z628,Z628⟩,⟨(R u1 Z1669 1),(R (R (R Z5121 u20 20) u50 50) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2610,(R (R Z5717 u38 38) u107 107),Z2610,Z2610⟩,⟨Z3735,Z6890,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4052 u20 20) u84 84),Z7258,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R Z4791 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1952,(R (R Z5269 u22 22) u106 106),Z1952,Z1952⟩,⟨(R u121 Z3045 121),Z5998,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4199 u22 22),(R Z7766 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z4920 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,(R (R Z5437 u50 50) u91 91),Z2212,Z2212⟩,⟨Z3337,Z6358,Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4371,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,(R Z5560 u50 50),Z2430,Z2430⟩,⟨Z3572,Z6594,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4608 u53 53) u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨Z2666,(R (R (R Z5739 u38 38) u50 50) u53 53),Z2666,Z2666⟩,⟨Z3789,(R Z6961 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4820 u50 50),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R (R Z5316 u38 38) u90 90) u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3119,Z6056,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4254 u90 90) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R (R Z4948 u53 53) u90 90),Z1210,Z1210⟩,⟨(R Z2267 u36 36),(R (R Z5468 u91 91) u106 106),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3386,(R Z6410 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4419,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1583,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1583,Z1583⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5607 u38 38),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3619,Z6666,Z3619,Z3619⟩⟩,⟨⟨Z703,(R Z4659 u53 53),Z703,Z703⟩,⟨Z1791,(R (R Z5171 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u119 Z2865 119),(R Z5772 u106 106),(R u119 Z2865 119),(R u119 Z2865 119)⟩,⟨Z3866,Z7025,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3980 u20 20) u84 84),Z7119,(R u1 Z16 1)⟩,⟨(R u80 Z788 80),(R Z4741 u106 106),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1860 100),(R (R Z5206 u22 22) u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2950 121),(R Z5823 u50 50),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4140 u20 20) u84 84),(R Z7691 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z4867 u106 106),Z1053,Z1053⟩,⟨(R u100 Z2061 100),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6154,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4310 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5003 u38 38) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,(R (R Z5504 u53 53) u91 91),Z2339,Z2339⟩,⟨Z3447,Z6478,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4529 u38 38) u50 50),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1640 80),(R (R Z5107 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2538 121),Z5646,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3696,(R Z6844 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4016 u107 107),Z7167,(R u65 Z33 65)⟩,⟨(R u80 Z807 80),(R (R (R Z4762 u20 20) u50 50) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1900,(R Z5233 u22 22),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5966,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z297,(R (R Z4171 u20 20) u84 84),(R Z7745 u28 28),Z297⟩,⟨Z1114,(R (R (R Z4906 u20 20) u84 84) u91 91),Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5423 u91 91),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z6222,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z455,(R Z4339 u91 91),Z455,Z455⟩,⟨Z1479,(R Z5030 u50 50),Z1479,Z1479⟩,⟨Z2404,(R Z5541 u38 38),Z2404,Z2404⟩,⟨Z3517,(R Z6538 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z635,(R Z4583 u106 106),Z635,Z635⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2616,(R (R (R Z5721 u38 38) u53 53) u107 107),Z2616,Z2616⟩,⟨Z3750,Z6894,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4059 u90 90),(R Z7322 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4797 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1959,(R (R Z5275 u22 22) u106 106),Z1959,Z1959⟩,⟨Z3071,Z6008,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4215 u22 22) u106 106),Z7792,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z4926 u22 22) u38 38),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R Z5442 u91 91),Z2243,Z2243⟩,⟨Z3353,Z6374,Z3353,Z3353⟩⟩,⟨⟨Z499,(R Z4384 u106 106),Z499,Z499⟩,⟨Z1553,(R (R (R (R Z5069 u20 20) u22 22) u53 53) u84 84),Z1553,Z1553⟩,⟨Z2441,Z5571,Z2441,Z2441⟩,⟨Z3589,Z6632,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z679 80),(R Z4618 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1750 100),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2695 100),(R (R Z5754 u106 106) u107 107),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3830,Z6975,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4115,(R Z7591 u28 28),Z141⟩,⟨(R Z938 u20 20),Z4836,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),(R (R (R Z5321 u50 50) u90 90) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6068,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4259 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4953 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2287,(R (R Z5473 u91 91) u107 107),Z2287,Z2287⟩,⟨Z3413,Z6422,Z3413,Z3413⟩⟩,⟨⟨Z555,(R Z4434 u107 107),Z555,Z555⟩,⟨Z1595,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1595,Z1595⟩,⟨(R u80 Z2484 80),(R Z5615 u106 106),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3635,Z6694,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z720 7),Z4670,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u107 107),(R (R Z5176 u20 20) u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u119 Z2872 119) u120 120),(R (R Z5778 u50 50) u106 106),(R (R u119 Z2872 119) u120 120),(R (R u119 Z2872 119) u120 120)⟩,⟨Z3881,Z7041,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u90 90),Z7126,(R u65 Z20 65)⟩,⟨(R u80 Z795 80),Z4746,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u100 Z1864 100),(R (R (R Z5211 u22 22) u38 38) u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2954 121),(R Z5833 u53 53),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7701,(R Z269 u38 38)⟩,⟨Z1064,(R (R Z4872 u53 53) u107 107),Z1064,Z1064⟩,⟨(R Z2080 u120 120),(R (R Z5381 u90 90) u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u119 Z3245 119),Z6164,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4316 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5012 u106 106) u107 107),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2346,(R Z5511 u106 106),Z2346,Z2346⟩,⟨Z3454,(R Z6494 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z599,(R (R Z4554 u106 106) u107 107),Z599,Z599⟩,⟨(R u80 Z1646 80),(R (R (R Z5111 u20 20) u53 53) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2547 121),(R (R (R Z5708 u38 38) u106 106) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z6866,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4023,Z7225,(R u1 Z37 1)⟩,⟨Z811,(R (R Z4769 u22 22) u91 91),Z811,Z811⟩,⟨Z1908,(R (R (R Z5258 u22 22) u38 38) u106 106),Z1908,Z1908⟩,⟨(R u57 Z3021 57),Z5978,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4184 u20 20) u84 84),(R Z7752 u28 28),(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2194,(R (R Z5427 u53 53) u91 91),Z2194,Z2194⟩,⟨Z3318,Z6248,Z3318,Z3318⟩⟩,⟨⟨Z461,(R (R Z4347 u50 50) u91 91),Z461,Z461⟩,⟨Z1495,(R Z5046 u50 50),Z1495,Z1495⟩,⟨Z2408,(R Z5549 u106 106),Z2408,Z2408⟩,⟨Z3545,(R Z6550 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z644,(R Z4590 u107 107),Z644,Z644⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5142 u20 20) u38 38) u50 50) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2644 119),(R (R Z5726 u38 38) u50 50),(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3756,Z6898,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R Z7359 u28 28),(R u65 Z69 65)⟩,⟨Z859,(R (R Z4803 u91 91) u106 106),Z859,Z859⟩,⟨(R Z1971 u118 118),(R (R (R Z5279 u22 22) u50 50) u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6016,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4223 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z4935 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,(R (R Z5457 u38 38) u91 91),Z2249,Z2249⟩,⟨Z3372,Z6386,Z3372,Z3372⟩⟩,⟨⟨Z514,Z4391,Z514,Z514⟩,⟨Z1558,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1558,Z1558⟩,⟨(R Z2450 u107 107),(R Z5582 u53 53),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3596,Z6640,Z3596,Z3596⟩⟩,⟨⟨Z684,Z4624,Z684,Z684⟩,⟨(R Z1763 u106 106),(R (R (R (R Z5161 u20 20) u53 53) u84 84) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u119 Z2757 119),(R (R Z5760 u106 106) u107 107),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3854,(R Z6996 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4123 u20 20) u22 22) u84 84),(R Z7595 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨Z943,(R (R Z4853 u38 38) u50 50),Z943,Z943⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5334 u50 50) u90 90),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u126 Z3195 126),Z6092,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4274 u90 90) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R Z4964 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,(R Z5481 u91 91),Z2310,Z2310⟩,⟨Z3424,Z6430,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z573 80),(R Z4446 u50 50),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1603,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1603,Z1603⟩,⟨(R u80 Z2489 80),(R (R Z5621 u53 53) u107 107),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3645,Z6737,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4686 u50 50),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1848 100),(R (R (R Z5181 u20 20) u50 50) u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u119 Z2876 119) u120 120),(R Z5791 u107 107),(R (R u119 Z2876 119) u120 120),(R (R u119 Z2876 119) u120 120)⟩,⟨Z3886,Z7047,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u107 107),Z7096,(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4706,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1853 100),(R (R (R Z5189 u20 20) u53 53) u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2897 56),(R Z5800 u107 107),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z194,(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7643 u28 28),Z194⟩,⟨(R Z969 u91 91),(R (R Z4859 u106 106) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R (R Z5363 u38 38) u90 90) u106 106),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u126 Z3203 126),Z6120,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4280 u90 90) u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4971,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R Z5492 u91 91),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3433,Z6452,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4515 u38 38) u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2499 80),(R Z5632 u50 50),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3663,(R Z6754 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3996,(R Z7133 u28 28),(R u65 Z25 65)⟩,⟨(R u80 Z800 80),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1869 100),(R (R (R Z5218 u22 22) u53 53) u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2959 121),(R (R Z5858 u50 50) u53 53),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R (R Z4162 u20 20) u84 84),(R Z7735 u28 28),Z290⟩,⟨Z1074,(R Z4889 u50 50),Z1074,Z1074⟩,⟨(R u57 Z2100 57),(R (R Z5391 u50 50) u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3256,(R Z6196 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z436,(R (R Z4330 u91 91) u106 106),Z436,Z436⟩,⟨Z1461,(R (R Z5017 u53 53) u106 106),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z5516,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,Z6514,Z3491,Z3491⟩⟩,⟨⟨Z621,(R Z4562 u106 106),Z621,Z621⟩,⟨Z1659,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1659,Z1659⟩,⟨Z2602,(R (R (R Z5713 u38 38) u53 53) u106 106),Z2602,Z2602⟩,⟨Z3725,Z6887,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4046,(R Z7253 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R Z4783 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1921,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1921,Z1921⟩,⟨(R u57 Z3032 57),(R Z5990 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4192 u22 22) u90 90),(R Z7761 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R (R Z5434 u91 91) u107 107),Z2204,Z2204⟩,⟨Z3325,Z6286,Z3325,Z3325⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4356 u53 53) u91 91),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1530 126),(R (R (R Z5060 u20 20) u22 22) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2425,(R Z5557 u107 107),Z2425,Z2425⟩,⟨Z3566,Z6580,Z3566,Z3566⟩⟩,⟨⟨Z651,(R Z4596 u107 107),Z651,Z651⟩,⟨Z1712,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1712,Z1712⟩,⟨(R u119 Z2656 119),(R Z5736 u38 38),(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3762,Z6920,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4084 u106 106),(R Z7527 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R Z4816 u106 106),Z909,Z909⟩,⟨(R Z1976 u118 118),(R (R Z5308 u22 22) u53 53),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3116,Z6032,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4240 u22 22) u53 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z4944 u90 90),Z1182,Z1182⟩,⟨Z2261,(R (R Z5463 u38 38) u91 91),Z2261,Z2261⟩,⟨Z3382,Z6404,Z3382,Z3382⟩⟩,⟨⟨(R Z541 u107 107),(R Z4408 u53 53),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1574,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1574,Z1574⟩,⟨Z2459,(R Z5603 u38 38),Z2459,Z2459⟩,⟨Z3615,Z6656,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z691 80),Z4646,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1788 u36 36),(R (R Z5167 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u119 Z2862 119),(R Z5766 u106 106),(R u119 Z2862 119),(R u119 Z2862 119)⟩,⟨Z3862,Z7016,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3976,Z7105,(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R Z4734 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1857 100),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2947 57),(R Z5810 u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4136 u20 20) u84 84),(R Z7650 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z4863 u106 106),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5367 u38 38) u50 50) u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6132 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4306 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z4985 u50 50),Z1358,Z1358⟩,⟨Z2332,(R (R Z5497 u50 50) u91 91),Z2332,Z2332⟩,⟨Z3443,Z6468,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z584 80),(R Z4524 u38 38),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1635 80),(R (R (R Z5104 u20 20) u38 38) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2521 57),(R (R Z5639 u50 50) u53 53),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3689,(R Z6839 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4011 u106 106),Z7141,(R u65 Z29 65)⟩,⟨(R u80 Z804 80),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5227 u22 22),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2963 121),Z5960,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R (R (R Z4167 u20 20) u50 50) u84 84),(R Z7739 u28 28),Z294⟩,⟨Z1107,(R Z4894 u53 53),Z1107,Z1107⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5420 u38 38) u91 91),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3293 126),Z6208,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z452,(R (R Z4335 u91 91) u107 107),Z452,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5022 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,(R Z5534 u38 38),Z2401,Z2401⟩,⟨Z3503,Z6524,Z3503,Z3503⟩⟩,⟨⟨Z629,(R Z4570 u106 106),Z629,Z629⟩,⟨(R u1 Z1672 1),(R (R Z5122 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),(R (R Z5718 u38 38) u107 107),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3737,(R Z6891 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4055 u22 22),Z7261,(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R (R Z4793 u50 50) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R (R Z5270 u22 22) u106 106),Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z6002,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4203 u22 22),Z7778,(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z4921 u22 22) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,(R Z5438 u91 91),Z2213,Z2213⟩,⟨Z3339,(R Z6362 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4379 u38 38),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R (R (R Z5065 u20 20) u22 22) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2431,(R Z5562 u53 53),Z2431,Z2431⟩,⟨Z3574,Z6614,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4614 u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R (R Z5153 u20 20) u53 53) u84 84) u106 106),(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50)⟩,⟨(R u56 Z2671 56),(R (R Z5741 u38 38) u50 50),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3799,Z6965,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u90 90),(R Z4828 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3120,Z6058,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4255 u90 90) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z4950 u90 90),Z1222,Z1222⟩,⟨(R Z2268 u36 36),(R (R (R Z5469 u53 53) u91 91) u106 106),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3388,(R Z6412 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z546,(R Z4427 u38 38),Z546,Z546⟩,⟨Z1588,(R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90),Z1588,Z1588⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5608 u106 106) u107 107),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3620,Z6680,Z3620,Z3620⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨(R u100 Z1792 100),(R (R (R Z5172 u20 20) u50 50) u84 84),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u119 Z2866 119),(R (R Z5774 u50 50) u106 106),(R u119 Z2866 119),(R u119 Z2866 119)⟩,⟨Z3868,Z7032,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3983 u22 22),Z7121,(R u1 Z17 1)⟩,⟨(R u80 Z790 80),(R Z4742 u107 107),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u100 Z1861 100),(R (R Z5207 u22 22) u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2951 121),(R (R Z5824 u50 50) u53 53),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4148 u20 20) u38 38) u84 84),(R Z7692 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z4868 u107 107),Z1054,Z1054⟩,⟨(R u100 Z2067 100),(R (R Z5377 u90 90) u106 106),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6156,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4311 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1439,(R Z5004 u38 38),Z1439,Z1439⟩,⟨Z2342,(R (R Z5505 u53 53) u91 91),Z2342,Z2342⟩,⟨Z3449,Z6480,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4531 u38 38) u50 50),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1641,(R (R Z5108 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z5648 u53 53),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z6845 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4018,(R Z7178 u28 28),(R u65 Z34 65)⟩,⟨(R u80 Z808 80),(R (R (R Z4764 u20 20) u53 53) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1902,(R Z5234 u22 22),Z1902,Z1902⟩,⟨Z3018,Z5968,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4176 u20 20) u53 53) u84 84),(R Z7749 u28 28),(R u7 Z302 7)⟩,⟨Z1116,(R (R Z4907 u20 20) u84 84),Z1116,Z1116⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5424 u91 91),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6224,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z456,(R Z4340 u91 91),Z456,Z456⟩,⟨Z1485,(R Z5032 u53 53),Z1485,Z1485⟩,⟨Z2405,(R (R Z5542 u106 106) u107 107),Z2405,Z2405⟩,⟨Z3519,(R Z6542 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z637,(R Z4584 u106 106),Z637,Z637⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R (R Z5723 u38 38) u107 107),Z2623,Z2623⟩,⟨Z3752,Z6895,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u90 90),(R Z7353 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4798 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,(R (R Z5276 u22 22) u106 106),Z1963,Z1963⟩,⟨(R (R Z3092 u58 58) u64 64),Z6010,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4216 u22 22) u106 106),Z7812,(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z4927 u22 22) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,(R (R (R Z5454 u38 38) u91 91) u106 106),Z2245,Z2245⟩,⟨Z3355,Z6378,Z3355,Z3355⟩⟩,⟨⟨Z503,(R Z4386 u107 107),Z503,Z503⟩,⟨Z1554,(R (R (R Z5071 u20 20) u22 22) u84 84),Z1554,Z1554⟩,⟨Z2443,(R (R Z5573 u50 50) u53 53),Z2443,Z2443⟩,⟨Z3591,Z6634,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z680 80),(R Z4619 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1751 100),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2700 100),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3833,Z6976,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4116,(R Z7592 u28 28),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z4837,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5325 u90 90) u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6074,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4262 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z4955 u38 38) u91 91),Z1235,Z1235⟩,⟨(R u100 Z2288 100),(R (R (R Z5475 u50 50) u91 91) u107 107),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3415,Z6424,Z3415,Z3415⟩⟩,⟨⟨Z561,(R Z4435 u107 107),Z561,Z561⟩,⟨(R Z1600 u91 91),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2485,(R Z5616 u106 106),Z2485,Z2485⟩,⟨Z3641,Z6702,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z722 7),Z4671,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1845 100),(R (R Z5177 u20 20) u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R u119 Z2873 119) u120 120),(R (R Z5779 u53 53) u106 106),(R (R u119 Z2873 119) u120 120),(R (R u119 Z2873 119) u120 120)⟩,⟨Z3882,(R Z7043 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u91 91),(R Z7128 u28 28),(R u65 Z21 65)⟩,⟨(R u80 Z796 80),(R Z4747 u53 53),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u100 Z1865 100),(R (R (R Z5212 u22 22) u91 91) u106 106),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2955 121),(R (R Z5839 u50 50) u53 53),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7727,(R (R Z270 u22 22) u38 38)⟩,⟨Z1067,(R Z4874 u107 107),Z1067,Z1067⟩,⟨Z2083,(R (R Z5382 u90 90) u107 107),Z2083,Z2083⟩,⟨(R u119 Z3246 119),Z6172,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4318 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5013 u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2347,(R Z5512 u107 107),Z2347,Z2347⟩,⟨Z3456,Z6502,Z3456,Z3456⟩⟩,⟨⟨Z609,(R (R Z4555 u106 106) u107 107),Z609,Z609⟩,⟨(R u80 Z1649 80),(R (R Z5113 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),(R (R Z5709 u38 38) u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z6878,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R Z7248 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4771 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R (R (R Z5259 u22 22) u38 38) u107 107),Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z5980,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4186 u20 20) u84 84),(R Z7756 u28 28),(R u7 Z308 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2196,(R Z5429 u91 91),Z2196,Z2196⟩,⟨Z3319,Z6260,Z3319,Z3319⟩⟩,⟨⟨Z462,(R (R Z4348 u50 50) u91 91),Z462,Z462⟩,⟨Z1496,(R Z5052 u53 53),Z1496,Z1496⟩,⟨Z2409,(R Z5550 u106 106),Z2409,Z2409⟩,⟨Z3547,(R Z6554 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z646,(R Z4591 u107 107),Z646,Z646⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5144 u20 20) u38 38) u53 53) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2645 119),(R Z5730 u38 38),(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3757,Z6899,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R Z7360 u28 28),(R u65 Z70 65)⟩,⟨Z864,(R (R Z4804 u91 91) u107 107),Z864,Z864⟩,⟨Z1972,(R (R Z5284 u22 22) u107 107),Z1972,Z1972⟩,⟨Z3102,Z6018,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z328 71),(R Z4224 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z4937 u90 90) u91 91),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2252,(R (R (R Z5458 u38 38) u50 50) u91 91),Z2252,Z2252⟩,⟨Z3373,Z6390,Z3373,Z3373⟩⟩,⟨⟨Z515,Z4394,Z515,Z515⟩,⟨Z1559,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1559,Z1559⟩,⟨Z2451,(R Z5583 u53 53),Z2451,Z2451⟩,⟨Z3608,Z6642,Z3608,Z3608⟩⟩,⟨⟨Z686,(R Z4627 u50 50),Z686,Z686⟩,⟨Z1765,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1765,Z1765⟩,⟨(R u119 Z2758 119),(R Z5761 u106 106),(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3858,(R Z6997 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4124 u20 20) u22 22) u84 84),Z7601,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4854 u38 38),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R (R Z5343 u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3198 126),Z6094,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4275 u90 90) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z4965 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5482 u50 50) u91 91),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z6434,Z3425,Z3425⟩⟩,⟨⟨Z574,(R Z4447 u50 50),Z574,Z574⟩,⟨(R Z1604 u91 91),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u80 Z2490 80),(R Z5623 u107 107),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3647,(R Z6738 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4687 u50 50),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1849 100),(R (R (R Z5182 u20 20) u50 50) u84 84),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u119 Z2877 119),(R (R Z5792 u53 53) u107 107),(R u119 Z2877 119),(R u119 Z2877 119)⟩,⟨Z3895,Z7049,Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,(R Z7097 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z4716 u53 53),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1854 100),(R (R Z5192 u20 20) u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2940 57),(R (R Z5802 u50 50) u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7647 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4860 u106 106),Z1023,Z1023⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R (R Z5364 u38 38) u90 90) u107 107),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u126 Z3205 126),Z6124,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4283 u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4973 u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2323,(R Z5493 u91 91),Z2323,Z2323⟩,⟨Z3437,(R Z6454 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4516 u38 38) u106 106),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),(R Z5634 u53 53),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3665,Z6757,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4007 u38 38),(R Z7134 u28 28),(R u65 Z26 65)⟩,⟨(R u80 Z801 80),(R (R Z4754 u20 20) u84 84),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u100 Z1870 100),(R (R Z5221 u22 22) u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 Z2960 121),Z5954,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,(R (R Z4163 u20 20) u84 84),(R Z7736 u28 28),Z291⟩,⟨Z1075,(R (R Z4890 u50 50) u53 53),Z1075,Z1075⟩,⟨(R u57 Z2102 57),(R Z5401 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u119 Z3257 119),Z6200,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z440,(R (R Z4331 u91 91) u106 106),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5019 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z5517 u53 53),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z6516,Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z4564 u106 106),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5119 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),(R (R Z5715 u38 38) u106 106),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3729,Z6888,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4050 u20 20) u84 84),(R Z7254 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z830 1),(R (R Z4784 u90 90) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1923,(R (R Z5266 u22 22) u38 38),Z1923,Z1923⟩,⟨(R u57 Z3033 57),(R Z5992 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4195 u22 22) u91 91),(R Z7763 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4917 u20 20) u53 53) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z5435 u91 91),Z2207,Z2207⟩,⟨Z3326,Z6350,Z3326,Z3326⟩⟩,⟨⟨(R Z488 u106 106),(R Z4362 u91 91),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5062 u20 20) u22 22) u38 38) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2427,(R Z5558 u107 107),Z2427,Z2427⟩,⟨Z3569,Z6584,Z3569,Z3569⟩⟩,⟨⟨Z652,(R Z4602 u107 107),Z652,Z652⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u119 Z2658 119),(R Z5737 u38 38),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3763,Z6923,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4086 u107 107),(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4817 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5313 u90 90) u91 91),Z1977,Z1977⟩,⟨Z3117,Z6046,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z333 71),(R Z4248 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1191 56),(R (R Z4946 u50 50) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2264 u36 36),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3384,Z6406,Z3384,Z3384⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4415,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1581,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1581,Z1581⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5604 u38 38) u53 53),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3616,Z6658,Z3616,Z3616⟩⟩,⟨⟨(R u80 Z692 80),Z4647,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1789 u36 36),(R (R (R Z5168 u20 20) u53 53) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u119 Z2863 119),(R (R Z5768 u50 50) u106 106),(R u119 Z2863 119),(R u119 Z2863 119)⟩,⟨Z3863,Z7023,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3978 u20 20) u84 84),(R Z7108 u28 28),(R u1 Z14 1)⟩,⟨(R u80 Z785 80),(R Z4736 u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u100 Z1858 100),(R (R Z5200 u22 22) u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5817 u50 50),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4138 u20 20) u84 84),(R Z7688 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4864 u53 53) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z2057 100),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3211,Z6136,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4307 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z4990,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R (R Z5498 u50 50) u91 91),Z2334,Z2334⟩,⟨Z3445,Z6472,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z585 80),(R Z4527 u38 38),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1637,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1637,Z1637⟩,⟨(R u57 Z2522 57),(R Z5642 u50 50),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3690,(R Z6841 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4012 u106 106),Z7143,(R u65 Z31 65)⟩,⟨(R u80 Z805 80),(R (R Z4760 u20 20) u84 84),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1897 u53 53),(R (R Z5229 u22 22) u50 50),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2964 121),Z5962,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R (R (R Z4168 u20 20) u50 50) u84 84),(R Z7743 u28 28),Z295⟩,⟨Z1108,(R (R (R Z4904 u20 20) u22 22) u84 84),Z1108,Z1108⟩,⟨Z2151,(R (R Z5421 u91 91) u106 106),Z2151,Z2151⟩,⟨(R u126 Z3294 126),Z6212,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z453,(R (R Z4336 u91 91) u107 107),Z453,Z453⟩,⟨(R Z1473 u61 61),(R (R Z5023 u50 50) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,(R (R Z5536 u38 38) u50 50),Z2402,Z2402⟩,⟨Z3505,Z6526,Z3505,Z3505⟩⟩,⟨⟨Z631,(R (R Z4575 u53 53) u106 106),Z631,Z631⟩,⟨(R u1 Z1675 1),(R (R (R Z5123 u20 20) u53 53) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2612 u118 118),(R (R (R Z5719 u38 38) u50 50) u107 107),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3739,Z6892,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4056 u22 22),Z7262,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4794 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1955,(R (R (R Z5271 u22 22) u50 50) u106 106),Z1955,Z1955⟩,⟨(R u121 Z3055 121),Z6004,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4211 u22 22) u38 38),Z7779,(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z4922 u22 22) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2215,(R (R Z5439 u53 53) u91 91),Z2215,Z2215⟩,⟨Z3351,Z6366,Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4382 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R (R (R Z5066 u20 20) u22 22) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,Z5564,Z2435,Z2435⟩,⟨Z3575,Z6620,Z3575,Z3575⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4615 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1741 100),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),(R Z5752 u38 38),(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,⟨Z3800,(R Z6972 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4099 u50 50),(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4829 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3121,Z6060,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4256 u90 90) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z4951 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2285 100),(R (R Z5471 u91 91) u106 106),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3390,Z6416,Z3390,Z3390⟩⟩,⟨⟨Z548,(R Z4430 u106 106),Z548,Z548⟩,⟨Z1589,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1589,Z1589⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5611 u50 50) u106 106),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3632,Z6682,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1794 100),(R (R Z5173 u20 20) u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u119 Z2868 119),(R (R (R Z5775 u50 50) u53 53) u106 106),(R u119 Z2868 119),(R u119 Z2868 119)⟩,⟨Z3875,Z7037,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u22 22),Z7122,(R u1 Z18 1)⟩,⟨(R u80 Z791 80),Z4743,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u100 Z1862 100),(R (R Z5208 u22 22) u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2952 121),(R Z5826 u50 50),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7693 u28 28),Z247⟩,⟨Z1056,(R Z4869 u107 107),Z1056,Z1056⟩,⟨(R u100 Z2069 100),(R (R (R Z5378 u53 53) u90 90) u106 106),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u119 Z3242 119),Z6158,(R u119 Z3242 119),(R u119 Z3242 119)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4314 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5005 u38 38),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2344,(R Z5508 u91 91),Z2344,Z2344⟩,⟨Z3451,Z6484,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z591 80),(R (R Z4539 u38 38) u53 53),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u80 Z1642 80),(R (R (R Z5109 u20 20) u50 50) u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2542 121),(R Z5649 u53 53),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,(R Z6846 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,Z4019,(R Z7217 u28 28),Z35⟩,⟨(R u80 Z809 80),(R (R Z4766 u20 20) u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1903,(R Z5239 u22 22),Z1903,Z1903⟩,⟨(R u57 Z3019 57),Z5974,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4182 u20 20) u84 84),(R Z7750 u28 28),(R u7 Z303 7)⟩,⟨Z1119,(R (R Z4908 u20 20) u84 84),Z1119,Z1119⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5425 u50 50) u91 91),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3315 u120 120),Z6226,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z459,(R Z4343 u91 91),Z459,Z459⟩,⟨Z1487,Z5040,Z1487,Z1487⟩,⟨Z2406,(R Z5543 u106 106),Z2406,Z2406⟩,⟨Z3521,(R Z6546 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z638,(R Z4586 u106 106),Z638,Z638⟩,⟨(R u65 Z1695 65),(R (R (R Z5140 u20 20) u38 38) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R (R Z5724 u38 38) u107 107),Z2629,Z2629⟩,⟨Z3753,Z6896,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4062 u91 91),(R Z7357 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4799 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1965,(R (R Z5277 u22 22) u107 107),Z1965,Z1965⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6012,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4219 u22 22) u107 107),Z7827,(R u71 Z325 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z4929 u22 22),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2246,(R (R (R Z5455 u38 38) u91 91) u107 107),Z2246,Z2246⟩,⟨Z3357,Z6380,Z3357,Z3357⟩⟩,⟨⟨Z509,(R Z4387 u107 107),Z509,Z509⟩,⟨Z1555,(R (R (R Z5072 u20 20) u22 22) u84 84),Z1555,Z1555⟩,⟨(R Z2448 u107 107),(R Z5576 u50 50),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3593,Z6636,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z682 80),(R Z4620 u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1754 100),(R (R (R (R Z5159 u20 20) u50 50) u84 84) u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2706 100),(R (R (R Z5757 u53 53) u106 106) u107 107),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3835,Z6979,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4118,(R Z7593 u28 28),(R Z163 u36 36)⟩,⟨(R Z941 u20 20),(R (R Z4849 u38 38) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2010 71),(R (R Z5330 u90 90) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6078,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4263 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z4956 u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z5479 u91 91) u107 107),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3420,Z6426,Z3420,Z3420⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4439,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1601 u91 91),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u80 Z2487 80),(R Z5617 u107 107),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3642,Z6713,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),Z4672,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1846 100),(R (R (R Z5178 u20 20) u50 50) u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R u119 Z2874 119) u120 120),(R Z5789 u107 107),(R (R u119 Z2874 119) u120 120),(R (R u119 Z2874 119) u120 120)⟩,⟨Z3883,Z7044,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u91 91),(R Z7130 u28 28),(R u65 Z22 65)⟩,⟨(R u80 Z797 80),Z4749,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u100 Z1866 100),(R (R (R Z5213 u22 22) u91 91) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2956 121),(R Z5841 u50 50),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,(R (R (R Z4155 u20 20) u84 84) u107 107),Z7728,Z287⟩,⟨Z1070,(R Z4875 u107 107),Z1070,Z1070⟩,⟨(R u57 Z2086 57),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3247,Z6178,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z428 65),(R Z4319 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5014 u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2377 126),Z5513,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,Z6506,Z3458,Z3458⟩⟩,⟨⟨Z615,(R (R Z4556 u106 106) u107 107),Z615,Z615⟩,⟨(R u80 Z1651 80),(R (R Z5114 u20 20) u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2550 121),(R (R Z5710 u38 38) u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3716,Z6879,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4026 u50 50),(R Z7250 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R (R Z4774 u22 22) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R (R Z5260 u22 22) u38 38),Z1914,Z1914⟩,⟨(R u57 Z3029 57),Z5984,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4187 u20 20) u84 84),(R Z7757 u28 28),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R (R Z4913 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2197,(R Z5430 u91 91),Z2197,Z2197⟩,⟨Z3321,Z6268,Z3321,Z3321⟩⟩,⟨⟨Z464,(R Z4350 u91 91),Z464,Z464⟩,⟨Z1497,(R (R (R (R Z5057 u20 20) u22 22) u84 84) u90 90),Z1497,Z1497⟩,⟨Z2413,(R Z5551 u107 107),Z2413,Z2413⟩,⟨Z3550,(R Z6560 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z647,(R Z4592 u107 107),Z647,Z647⟩,⟨(R u65 Z1703 65),(R (R (R Z5146 u20 20) u38 38) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2646 119),(R Z5731 u38 38),(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3758,Z6905,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4079 u38 38),(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4807 u50 50) u91 91),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1973 u118 118),(R (R Z5292 u22 22) u50 50),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3106,Z6020,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z329 71),(R Z4227 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z4938 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R (R Z5459 u38 38) u91 91),Z2254,Z2254⟩,⟨Z3375,Z6392,Z3375,Z3375⟩⟩,⟨⟨Z518,Z4396,Z518,Z518⟩,⟨Z1560,(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),Z1560,Z1560⟩,⟨(R Z2452 u107 107),Z5586,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3611,Z6644,Z3611,Z3611⟩⟩,⟨⟨Z687,(R Z4628 u50 50),Z687,Z687⟩,⟨Z1779,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1779,Z1779⟩,⟨(R u119 Z2761 119),(R (R Z5762 u50 50) u106 106),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3859,(R Z6998 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7627,(R u100 Z182 100)⟩,⟨(R Z966 u84 84),(R (R Z4855 u38 38) u53 53),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5344 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3199 126),Z6102,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4276 u90 90) u106 106),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1279 121),Z4966,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5487 u91 91),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z6440,Z3427,Z3427⟩⟩,⟨⟨Z575,(R Z4455 u53 53),Z575,Z575⟩,⟨(R Z1605 u91 91),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u80 Z2493 80),(R Z5624 u107 107),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3649,Z6739,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4688 u50 50),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1850 100),(R (R (R Z5183 u20 20) u53 53) u84 84),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z5794 u107 107),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R (R Z3903 u20 20) u84 84),Z7050,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3974,Z7102,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z4730,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1855 100),(R (R (R Z5193 u22 22) u90 90) u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2941 57),(R (R Z5805 u50 50) u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7648 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u22 22),(R Z4861 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2030,(R (R Z5365 u38 38) u90 90),Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z6126,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4284 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4978,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2325,(R (R Z5494 u50 50) u91 91),Z2325,Z2325⟩,⟨Z3439,(R Z6456 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z582,(R (R Z4519 u38 38) u107 107),Z582,Z582⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5101 u20 20) u84 84) u91 91),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2501,Z5637,Z2501,Z2501⟩,⟨Z3668,Z6761,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4008 u38 38),(R Z7135 u28 28),(R u65 Z27 65)⟩,⟨(R u80 Z802 80),(R (R (R Z4757 u20 20) u38 38) u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1871,(R (R Z5224 u22 22) u38 38),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z5956,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R (R Z4164 u20 20) u84 84),(R Z7737 u28 28),Z292⟩,⟨Z1103,(R Z4892 u50 50),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R (R Z5407 u50 50) u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3260,Z6202,Z3260,Z3260⟩⟩,⟨⟨Z444,(R (R Z4332 u91 91) u106 106),Z444,Z444⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5020 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z5519,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z6518,Z3500,Z3500⟩⟩,⟨⟨Z626,(R (R Z4567 u50 50) u106 106),Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R Z5120 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),(R (R Z5716 u38 38) u106 106),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3733,Z6889,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4051 u20 20) u84 84),(R Z7255 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R Z4785 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,(R (R (R Z5268 u22 22) u106 106) u107 107),Z1951,Z1951⟩,⟨(R u57 Z3034 57),Z5996,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4196 u22 22) u91 91),(R Z7764 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z4919 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,(R Z5436 u91 91),Z2210,Z2210⟩,⟨Z3333,Z6354,Z3333,Z3333⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4366 u91 91),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5063 u20 20) u22 22) u84 84) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2429,Z5559,Z2429,Z2429⟩,⟨Z3570,Z6592,Z3570,Z3570⟩⟩,⟨⟨Z657,(R (R Z4607 u53 53) u107 107),Z657,Z657⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R (R Z5151 u20 20) u50 50) u84 84) u106 106),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨Z2663,(R (R Z5738 u38 38) u50 50),Z2663,Z2663⟩,⟨Z3764,Z6926,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4087 u107 107),Z7574,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z4818,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3118,Z6052,Z3118,Z3118⟩⟩,⟨⟨Z334,(R Z4251 u22 22),Z334,Z334⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4947 u90 90),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2266 u36 36),(R (R (R Z5467 u50 50) u91 91) u106 106),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3385,Z6408,Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4418,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1582,(R (R (R (R Z5082 u20 20) u50 50) u84 84) u90 90),Z1582,Z1582⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5606 u38 38),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3618,Z6664,Z3618,Z3618⟩⟩,⟨⟨(R u80 Z693 80),Z4648,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1790 u36 36),(R (R Z5170 u20 20) u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u119 Z2864 119),(R (R Z5770 u53 53) u106 106),(R u119 Z2864 119),(R u119 Z2864 119)⟩,⟨Z3864,Z7024,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3979 u20 20) u84 84),(R Z7118 u28 28),(R u1 Z15 1)⟩,⟨(R u80 Z787 80),Z4737,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1859 100),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2949 121),(R Z5819 u53 53),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4139 u20 20) u84 84),(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z4866 u106 106),Z1051,Z1051⟩,⟨Z2058,(R (R Z5374 u90 90) u106 106),Z2058,Z2058⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6142,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4308 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5002 u38 38) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5502 u91 91),Z2336,Z2336⟩,⟨Z3446,Z6476,Z3446,Z3446⟩⟩,⟨⟨Z588,(R Z4528 u38 38),Z588,Z588⟩,⟨(R u80 Z1638 80),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2535 121),(R Z5643 u53 53),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,(R Z6843 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4014 u107 107),Z7155,(R u65 Z32 65)⟩,⟨(R u80 Z806 80),(R (R Z4761 u20 20) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1899,(R (R Z5231 u22 22) u53 53),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5964,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,(R (R Z4170 u20 20) u84 84),(R Z7744 u28 28),Z296⟩,⟨Z1110,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1110,Z1110⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5422 u91 91) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z6218,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z454,(R Z4338 u91 91),Z454,Z454⟩,⟨Z1476,(R Z5027 u107 107),Z1476,Z1476⟩,⟨Z2403,(R (R Z5538 u38 38) u53 53),Z2403,Z2403⟩,⟨Z3506,(R Z6536 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z632,(R Z4582 u106 106),Z632,Z632⟩,⟨(R u65 Z1689 65),(R (R Z5126 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z5720 u38 38) u107 107),Z2613,Z2613⟩,⟨Z3741,Z6893,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u90 90),Z7287,(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R (R Z4795 u53 53) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R (R (R Z5273 u22 22) u53 53) u106 106),Z1957,Z1957⟩,⟨(R (R Z3069 u91 91) u107 107),Z6006,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4212 u22 22) u38 38),Z7791,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z4924 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z5441 u91 91),Z2242,Z2242⟩,⟨Z3352,Z6370,Z3352,Z3352⟩⟩,⟨⟨Z493,(R Z4383 u106 106),Z493,Z493⟩,⟨(R Z1547 u90 90),(R (R (R (R Z5067 u20 20) u22 22) u50 50) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2437,Z5565,Z2437,Z2437⟩,⟨Z3579,Z6622,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4616 u107 107),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1744,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1744,Z1744⟩,⟨Z2694,(R (R Z5753 u106 106) u107 107),Z2694,Z2694⟩,⟨Z3823,Z6973,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4107 u53 53),(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,(R Z4832 u50 50),Z932,Z932⟩,⟨(R u7 Z1992 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3123,(R Z6062 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z340 7),(R Z4258 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4952 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u100 Z2286 100),(R (R Z5472 u91 91) u106 106),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3412,Z6418,Z3412,Z3412⟩⟩,⟨⟨Z550,(R Z4431 u106 106),Z550,Z550⟩,⟨Z1594,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1594,Z1594⟩,⟨Z2482,(R (R Z5613 u53 53) u106 106),Z2482,Z2482⟩,⟨Z3633,Z6690,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1797 100),(R (R (R Z5174 u20 20) u53 53) u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u119 Z2869 119),(R (R Z5777 u50 50) u106 106),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3880,Z7040,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u90 90),Z7123,(R u65 Z19 65)⟩,⟨(R u80 Z794 80),(R Z4745 u50 50),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1863 100),(R (R Z5209 u22 22) u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2953 121),(R Z5827 u50 50),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7694 u28 28),(R Z268 u22 22)⟩,⟨Z1058,(R (R Z4870 u50 50) u107 107),Z1058,Z1058⟩,⟨(R u100 Z2074 100),(R (R Z5380 u90 90) u106 106),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3244,Z6162,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z422 65),(R Z4315 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5006 u38 38) u50 50),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2345,(R Z5510 u38 38),Z2345,Z2345⟩,⟨Z3452,Z6486,Z3452,Z3452⟩⟩,⟨⟨Z596,(R Z4551 u38 38),Z596,Z596⟩,⟨(R u80 Z1644 80),(R (R Z5110 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2544 121),Z5652,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3710,Z6852,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,Z7223,(R u1 Z36 1)⟩,⟨(R u80 Z810 80),(R (R Z4768 u22 22) u90 90),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1905,(R (R Z5241 u22 22) u50 50),Z1905,Z1905⟩,⟨(R u57 Z3020 57),Z5976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4183 u20 20) u84 84),(R Z7751 u28 28),(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z4910 u20 20) u38 38) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2191,(R Z5426 u91 91),Z2191,Z2191⟩,⟨Z3317,Z6244,Z3317,Z3317⟩⟩,⟨⟨Z460,(R Z4344 u91 91),Z460,Z460⟩,⟨Z1490,(R (R Z5043 u50 50) u53 53),Z1490,Z1490⟩,⟨Z2407,(R (R Z5545 u50 50) u106 106),Z2407,Z2407⟩,⟨Z3524,(R Z6548 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z641,(R Z4587 u106 106),Z641,Z641⟩,⟨(R u65 Z1698 65),(R (R (R Z5141 u20 20) u38 38) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u55 55),(R Z5725 u38 38),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3754,Z6897,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4063 u91 91),(R Z7358 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z4800 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R (R Z5278 u22 22) u107 107),Z1968,Z1968⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6014,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4220 u22 22) u107 107),Z7843,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z4933 u22 22) u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,(R (R Z5456 u38 38) u91 91),Z2248,Z2248⟩,⟨Z3359,Z6382,Z3359,Z3359⟩⟩,⟨⟨Z512,Z4390,Z512,Z512⟩,⟨Z1557,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1557,Z1557⟩,⟨(R Z2449 u107 107),Z5580,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3595,Z6638,Z3595,Z3595⟩⟩,⟨⟨Z683,Z4623,Z683,Z683⟩,⟨Z1757,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5759 u106 106) u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3837,(R Z6992 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4119,(R Z7594 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R Z4852 u38 38),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5331 u90 90) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6080,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4271 u38 38) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1242 57),(R (R Z4960 u50 50) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R (R Z5480 u91 91) u107 107),Z2295,Z2295⟩,⟨Z3422,Z6428,Z3422,Z3422⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4443,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1602 u91 91),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2488,(R (R Z5619 u50 50) u107 107),Z2488,Z2488⟩,⟨Z3644,Z6725,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4679 u50 50) u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1847 100),(R (R (R (R Z5179 u20 20) u50 50) u53 53) u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R u119 Z2875 119) u120 120),(R (R Z5790 u50 50) u107 107),(R (R u119 Z2875 119) u120 120),(R (R u119 Z2875 119) u120 120)⟩,⟨Z3885,Z7046,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R Z7131 u28 28),(R u65 Z23 65)⟩,⟨(R u80 Z798 80),Z4750,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1867 100),(R (R Z5214 u22 22) u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2957 121),(R Z5842 u50 50),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R (R Z4159 u20 20) u84 84),(R Z7733 u28 28),Z288⟩,⟨Z1072,(R Z4877 u50 50),Z1072,Z1072⟩,⟨(R u57 Z2089 57),(R (R Z5385 u90 90) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u119 Z3254 119),Z6188,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4320 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5015 u50 50) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z5514,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3488,Z6510,Z3488,Z3488⟩⟩,⟨⟨Z618,(R Z4558 u106 106),Z618,Z618⟩,⟨(R u80 Z1652 80),(R (R (R Z5116 u20 20) u38 38) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2551 121),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,Z6884,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4028 u50 50),(R Z7251 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R (R Z4775 u22 22) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R (R Z5261 u22 22) u38 38),Z1919,Z1919⟩,⟨(R u57 Z3030 57),Z5986,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4188 u20 20) u84 84),(R Z7759 u28 28),(R u7 Z310 7)⟩,⟨(R Z1128 u118 118),(R (R Z4914 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2198,(R (R Z5432 u38 38) u91 91),Z2198,Z2198⟩,⟨Z3322,Z6272,Z3322,Z3322⟩⟩,⟨⟨Z467,(R (R Z4354 u53 53) u91 91),Z467,Z467⟩,⟨Z1498,(R (R (R (R Z5058 u20 20) u22 22) u84 84) u91 91),Z1498,Z1498⟩,⟨Z2415,(R (R Z5553 u50 50) u107 107),Z2415,Z2415⟩,⟨Z3563,(R Z6562 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z649,(R Z4594 u107 107),Z649,Z649⟩,⟨(R u65 Z1704 65),(R (R (R Z5147 u20 20) u38 38) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R (R Z5732 u38 38) u50 50),Z2649,Z2649⟩,⟨Z3759,(R Z6907 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R Z4082 u106 106),(R Z7522 u28 28),Z88⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4809 u53 53) u91 91),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1974 u118 118),(R (R (R Z5299 u22 22) u50 50) u53 53),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3114,Z6022,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z330 71),(R Z4228 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z4941 u38 38) u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2255,(R (R (R Z5460 u38 38) u53 53) u91 91),Z2255,Z2255⟩,⟨Z3378,Z6394,Z3378,Z3378⟩⟩,⟨⟨Z519,(R Z4399 u50 50),Z519,Z519⟩,⟨Z1564,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1564,Z1564⟩,⟨(R Z2453 u107 107),(R (R Z5598 u38 38) u106 106),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3613,Z6646,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z689 80),(R Z4635 u53 53),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1782,(R (R Z5165 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2764,(R Z5763 u106 106),Z2764,Z2764⟩,⟨Z3860,(R Z6999 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7628,(R u100 Z185 100)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4857 u38 38),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5346 u50 50) u90 90),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 Z3200 126),Z6114,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4278 u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z4968 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5488 u50 50) u91 91),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,Z6442,Z3428,Z3428⟩⟩,⟨⟨Z576,Z4462,Z576,Z576⟩,⟨Z1606,(R (R (R (R Z5096 u20 20) u50 50) u84 84) u91 91),Z1606,Z1606⟩,⟨(R u80 Z2495 80),(R Z5626 u50 50),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3651,Z6743,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4690 u50 50),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1851 100),(R (R Z5185 u20 20) u84 84),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z5796 u50 50) u107 107),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨(R Z3911 u90 90),Z7055,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33176 ok33176)
