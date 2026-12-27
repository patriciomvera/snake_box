import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s39770 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 828759099599880230) (lf 90117)) (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 16643981412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 747674506507845644) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 110511187435657) (lf 3539321) (lf 1044939579503476798) (lf 110511187435657)) (node (lf 26941055131661) (lf 11543150636) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769868) (lf 1103490771363348516) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911055) (lf 738671707312914452) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 918828891312324652) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 864793389747929146) (lf 3557187603) (lf 3557187603)) (node (lf 51132995510293) (lf 7305577260705321746440) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544365527102) (lf 1044917583901917206) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 828746454143238280) (lf 15033524320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 1035937872303915080) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 792708307113869320) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 127555697704992) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597573) (lf 3424597) (lf 8560145025396877279270) (lf 1597573)) (node (lf 94569074278532) (lf 426024) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 134699301765128) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 828753600296828940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887652990688889487364) (lf 83571943604235) (lf 122058139484248) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 119858310889516) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1103486374122078256) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 8560145015501272629268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 116553870114827) (lf 10403094675) (lf 10403094675)) (node (lf 12416508055) (lf 8265096210403906191418) (lf 12416508055) (lf 12416508055)) (node (lf 14899888278) (lf 6272586614173472079880) (lf 14899888278) (lf 14899888278)) (node (lf 3195139) (lf 6494019610548032061466) (lf 3195139) (lf 3195139))) (node (node (lf 10403094669) (lf 900803493189976088) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028256) (lf 119860458373196) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 1044909887320522760) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 6494001601647080685604) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 8560081977201117233194) (lf 1409392645)) (node (lf 15503581351) (lf 13422362664) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747592) (lf 1103464382010146836) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093896) (lf 909828289194442764) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647185) (lf 10201653272) (lf 127550328864836) (lf 647185)) (node (lf 7449468971) (lf 1116998268757737524) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632368042000) (lf 1103509464806129726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 6272586621870053474326) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 981886979388424203) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115739) (lf 112163071557696) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 6125057697579801018376) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 8191264180520473935898) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 7527109335172172431384) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 9371927890719907987540) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 5534689831825006821388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 7010555471708161441828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3309929) (lf 7674701315354766327856) (lf 319495)) (node (lf 1400875) (lf 123152013983784) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 134700241453078) (lf 59928820162635) (lf 59928820162635)) (node (lf 130857051963562) (lf 8560289126291302236172) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695883) (lf 123151745089547) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 1117009263874179124) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 630578716770140168) (lf 5704933395) (lf 5704933395)) (node (lf 2105589) (lf 6494001593950499291158) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346069) (lf 13690830859) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559227) (lf 112163608428616) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 7674593206973476683784) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 936839987327189024) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 112160387203096) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 9371954915616207143002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 8781316788803793485836) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 936838887815807012) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 792724799788285990) (lf 155655)) (node (lf 8338730055520019054755) (lf 864785690750451752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 139654620758136) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777095) (lf 76970377609228) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 900803497552822404) (lf 3391869) (lf 12348751940) (lf 900803497552822404)) (node (lf 26941055082509) (lf 7822257251347178405932) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298815628) (lf 1103509463061299236) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773452463) (lf 8781388850795878055956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456909) (lf 94567060504620) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 8043681238323460374586) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 5682272789415183171592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754603065534) (lf 936831191771381782) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 50031738740763) (lf 1138788) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117023) (lf 9150620998433449492552) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 936849886690279432) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211559) (lf 108856349327392) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3178841) (lf 7674737338654227218470) (lf 1204363)) (node (lf 94569074278532) (lf 954865381221548072) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 134699301928968) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 7453250294686092181516) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112709673787525) (lf 83565568262155) (lf 1044939574134472766) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 11543543852) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 134701986283568) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 1044916484390289428) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 6711312395) (lf 14161207443) (lf 14161207443)) (node (lf 12819161239) (lf 9371900854828492554298) (lf 12819161239) (lf 12819161239)) (node (lf 53332287332425) (lf 8559982879317617229832) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7674611231267590848538) (lf 3318163) (lf 3318163))) (node (node (lf 14832328845) (lf 83569594925080) (lf 14832328845) (lf 14832328845)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371954918371161129118) (lf 8560181037701221892104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 1044936280029069354) (lf 4630683653)) (node (lf 57727112241189) (lf 112156897542184) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 1103478675661520916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960171) (lf 1044936278015803404) (lf 16040960171) (lf 16040960171))) (node (node (lf 385031) (lf 94560953106443) (lf 8560226107782356140102) (lf 385031)) (node (lf 11879702699) (lf 1117002666804314164) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 134706147213380) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583256) (lf 101165136347158) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1252013892092182534) (lf 1144016568389681163) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11585104751532957909018) (lf 119859653066816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 738665110243147784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 765702099425329184) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 7527136356769936703512) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 9371954912317672259668) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668560) (lf 6124985642184786214924) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 7674638258362913259556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3309935) (lf 96762929381424) (lf 1368199)) (node (lf 10994520702000933650442) (lf 819240) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162629) (lf 134701314785312) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 7674521155976508391444) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 327687) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 123152013983796) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 828739306377019400) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 747680007421476886) (lf 2007277) (lf 2007277))) (node (node (lf 18143619751945) (lf 14227767307) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581245) (lf 8265096218100487585864) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 8781397851398063046664) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 93463052107808) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919787536) (lf 116558433779736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 139652607492186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 6493929530858903093260) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 891802892078989348) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 891813892429758502) (lf 286739)) (node (lf 29140078370853) (lf 1008900880973791272) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 1103464381204840456) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 6125057699778824273932) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 3506557) (lf 108863999901766) (lf 221195)) (node (lf 97318390292645) (lf 109962706092076) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 134701315031078) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 8560036929110215540756) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1116987274648551468) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 109963645616186) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134154714497172) (lf 6272568599774962565128) (lf 134154714497172) (lf 134154714497172)) (node (lf 17249067233) (lf 765696601867157530) (lf 17249067233) (lf 17249067233))) (node (node (lf 12550660251) (lf 15435874315) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866543) (lf 8043735291414593568844) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 7674701293364533772296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 909835981346619424) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3359067) (lf 936839987864404006) (lf 1597587)) (node (lf 56628003282983) (lf 105559827677224) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107132035271) (lf 1103472078054785036) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 8560054939110678544396) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11610988677) (lf 900803493189845003) (lf 999907975236206660) (lf 11610988677)) (node (lf 8707709976289488437388) (lf 136350985551916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 134703463465030) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7674755343157132083220) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 136348502523956) (lf 1220629) (lf 1220629)) (node (lf 104465954029718) (lf 9150593969139103825978) (lf 104465954029718) (lf 104465954029718)) (node (lf 48933972287513) (lf 792708304429383688) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 909828290133966874) (lf 3383707) (lf 3383707))) (node (node (lf 120956615032972) (lf 7084324427007554584600) (lf 120956615032972) (lf 120956615032972)) (node (lf 141300197695665) (lf 1144026463994675276) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 8560199052099731406856) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 8191102056431446442020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 1044928579018358826) (lf 11074084997)) (node (lf 26940786647049) (lf 1008922871206674472) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 134700107235348) (lf 13893214411) (lf 13893214411)) (node (lf 16040878283) (lf 8560145011103226118156) (lf 16040878283) (lf 16040878283))) (node (node (lf 81605370723245044590002182) (lf 105557411561483) (lf 8560226109981379395658) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 13690830900) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 134704133767248) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200461496) (lf 1044917583901622294) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10671562903) (lf 954873077803057159) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 12885721152) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 738665111585325064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 909817289648668704) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 8265042148516679974936) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 126458065109076) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024035) (lf 7010429357724455305228) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 101166076166180) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 7674755358550294872112) (lf 40134926082057)) (node (lf 11611234467) (lf 16643981352) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114897932) (lf 134703462531104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 7453178241490100633620) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 136348502523944) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 1144037459110920244) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569923) (lf 630578720528236552) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 891813891356016662) (lf 1941693) (lf 1941693))) (node (node (lf 10330573015638421454868) (lf 14630469643) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823350956063) (lf 9150539933640156676168) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853197) (lf 7674611221371986198536) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 891809487940616224) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 119856968712216) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 1117015860944076896) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616103) (lf 6272586616372495335436) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260741) (lf 8191291207615796346916) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 999900283486847014) (lf 1106053)) (node (lf 55528894308389) (lf 1144008871808172072) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 1103473177297993736) (lf 48933703852101) (lf 48933703852101)) (node (lf 1044962122311188646) (lf 7453223273088327909388) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1269899) (lf 3408255) (lf 114361558040656) (lf 1269899)) (node (lf 130303739125901) (lf 9371864818334892130348) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 1103509463195516966) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 7674638249566820237332) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 102258474123275) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 918836585276473402) (lf 12416606375) (lf 12416606375)) (node (lf 14967005335) (lf 7305586267904576503816) (lf 14967005335) (lf 14967005335)) (node (lf 17248821441) (lf 738675007189975066) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698373275) (lf 17046757502) (lf 14698373275) (lf 14698373275)) (node (lf 9371810785588751483038) (lf 9150539935839179931724) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321375) (lf 909801896486141960) (lf 15101321375) (lf 15101321375)) (node (lf 3522857) (lf 999910174259494944) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3490139) (lf 1044926379995103270) (lf 872488965)) (node (lf 10847144907794660253702) (lf 954873077803057192) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127557309112518) (lf 134702523580428) (lf 127557309112518) (lf 127557309112518)) (node (lf 136355080093896) (lf 792710506137124876) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046280383705464964) (lf 1008889888475185176) (lf 114355115524164) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 1008908577555300404) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 134705745166440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 8781587009179482718228) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 900822184887795723) (lf 14295408787) (lf 14295408787)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 909801896485847048) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 936833390257668122) (lf 3260681) (lf 3260681))) (node (node (lf 120958896734348) (lf 954846689523826712) (lf 120958896734348) (lf 120958896734348)) (node (lf 1597507) (lf 8265123246295321624660) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 8781587002582412951560) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 7453250307880231714852) (lf 3309873) (lf 3309873)))) (node (node (node (lf 738671712145571973) (lf 3506533) (lf 936849889374634032) (lf 738671712145571973)) (node (lf 10920940892388331929636) (lf 1144030862041055272) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698504387) (lf 1103473178237517846) (lf 14698504387) (lf 14698504387)) (node (lf 130857723248842) (lf 909804096448970764) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433745) (lf 116557292929064) (lf 1044949469739286608) (lf 1433745)) (node (lf 16040452263) (lf 1008922871206674484) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 134706147213400) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 738672806824542230) (lf 1007675) (lf 1007675))) (node (node (lf 1302679) (lf 13422911560) (lf 1302679) (lf 1302679)) (node (lf 855787295844221098) (lf 7822338331533634011208) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253801626) (lf 828753600028393480) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 1044925280483049504) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 9371846792941266337816) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 9372062998708729348180) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 7674512144379207122956) (lf 1859779) (lf 1859779)) (node (lf 3277119) (lf 1044936279626416164) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 1044931877553242160) (lf 79791760605869320014209030)) (node (lf 12550758563) (lf 918828887084269612) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1103478676735262756) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740299874350) (lf 81369766297620) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 15435874356) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972369429) (lf 6051198663690790535176) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438225983) (lf 7305766419586253045782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 123152013983751) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575611) (lf 1008916274405441608) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 792708305771692040) (lf 1843421) (lf 1843421)) (node (lf 3178785) (lf 111063023042592) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 9371954879332323426328) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 139653010145376) (lf 127007486189767) (lf 127007486189767)) (node (lf 65428391780423) (lf 7453178237092054122508) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227975) (lf 8560289139485441769508) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 7305703377987562766374) (lf 155653)) (node (lf 15235080355) (lf 139648178307096) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 17046683748) (lf 1646665) (lf 1646665)) (node (lf 131407277777123) (lf 765688905285763084) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 684626317392527492) (lf 3187075) (lf 108863999754308) (lf 684626317392527492)) (node (lf 59926672416811) (lf 1116987273641361452) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062963875027697804) (lf 909817292937314340) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 7305649324896429572116) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 954857684640038923) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 105565599039546) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632900) (lf 7674512142180183867400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141304358887647) (lf 7674737329858134196246) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 101165338640520) (lf 819207) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575583) (lf 13422592072) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 8560081958509419560968) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 891817184522125344) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138823) (lf 3473749) (lf 891803990382641190) (lf 1138823)) (node (lf 11544076450) (lf 136347495333928) (lf 11544076450) (lf 11544076450)) (node (lf 57729259970569) (lf 1103490769484300296) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 7453232280287582666764) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887797105876965343236) (lf 9060024331) (lf 127555697705048) (lf 9887797105876965343236)) (node (lf 103915460010125) (lf 1008900881242652716) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 134701986119728) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 891794094777991188) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 119852807651339) (lf 12013707411) (lf 12013707411)) (node (lf 12819259559) (lf 954865382295502906) (lf 12819259559) (lf 12819259559)) (node (lf 14094483606) (lf 693629113969360904) (lf 14094483606) (lf 14094483606)) (node (lf 3227907) (lf 828755800259641370) (lf 3227907) (lf 3227907))) (node (node (lf 12684845205) (lf 918817891967893528) (lf 12684845205) (lf 12684845205)) (node (lf 175926222913568) (lf 9150566957436944203852) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 1071931485487398920) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 828753601907441700) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 909828291207708714) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1117002666804314152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557309112456) (lf 1103472078591655956) (lf 127557309112456) (lf 127557309112456)) (node (lf 16644907208) (lf 936849886958714892) (lf 16644907208) (lf 16644907208))) (node (node (lf 253963) (lf 10200743947) (lf 1044957166320730180) (lf 253963)) (node (lf 4228243495) (lf 954873077803057204) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 134703462531140) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 7305604289999667413014) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 102261292744715) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 954868680830386240) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 6272631650169745866760) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 8560226083593100328986) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 7822257240352062128152) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1008922871475208276) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564942032) (lf 5682263784414951669772) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473717) (lf 792723698934480932) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3162479) (lf 8560145030894435418160) (lf 581639)) (node (lf 90067113590792198824411146) (lf 15033172008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1103509462121775126) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 675621310113693716) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 9060515880) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 1008926169741606964) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 6051162634893771505672) (lf 1745107) (lf 1745107)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768329) (lf 981901273039798283) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 9150503904843137646664) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 747672310840082440) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 91265370996768) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808763408) (lf 9371864807339775852568) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681115941660810297348) (lf 14630551642) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 6051207673089068548108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 90165859614756) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 8560081975002093977638) (lf 155659)) (node (lf 1351717) (lf 900814488306286632) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 134705744666728) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 891789696731185164) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 900803498022609030) (lf 3416479) (lf 127555697705028) (lf 900803498022609030)) (node (lf 11068532859376786292772) (lf 102266124582956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1103478676869480486) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 6494001592850987663380) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14026940557) (lf 11543085063) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 8265042167208377647162) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400518164) (lf 675614713043927048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754602934462) (lf 1044917583902081046) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 10404224882845061103626) (lf 136348502524004) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819325103) (lf 136352864600136) (lf 12819325103) (lf 12819325103)) (node (lf 12913288357382577569822) (lf 101164197281800) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227943) (lf 114354578554912) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3227993) (lf 891803991590617126) (lf 1335435)) (node (lf 11544076420) (lf 981886979388424232) (lf 11544076420) (lf 11544076420)) (node (lf 57730333745161) (lf 1103509461182251016) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 7674611223571009454092) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11611021453) (lf 774702701744422923) (lf 1044939574134636606) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 1116987273641754668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1103509463866605616) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1105972) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128038) (lf 119859250413626) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769429) (lf 738665108095631368) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 765696604954247194) (lf 3350935) (lf 3350935))) (node (node (lf 12684796045) (lf 10200875032) (lf 12684796045) (lf 12684796045)) (node (lf 141300197744825) (lf 9150593979034708475980) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 8781541966586139164680) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 7453232293481722200100) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 909820588183814186) (lf 4630814725)) (node (lf 26940786663433) (lf 13690830888) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175202411205714526218) (lf 134702523645972) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906660555) (lf 1071957875780075532) (lf 15906660555) (lf 15906660555))) (node (node (lf 385055) (lf 9060122664) (lf 999907975236354118) (lf 385055)) (node (lf 11879702695) (lf 954875276826345524) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 134703462678598) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988130267224) (lf 891795194289324054) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1252017190694215686) (lf 105559827677195) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 11585104751532957843482) (lf 1008911876358930496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 7305649318299359805448) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 792723697592205344) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 14227898452) (lf 15235375299) (lf 15235375299)) (node (lf 140752589652176) (lf 6272559594774731063308) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 792723700276658212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3342703) (lf 7674737344151785357360) (lf 1630343)) (node (lf 102816082665643) (lf 136347495727144) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 134701985955872) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 675621313871790100) (lf 1941709) (lf 1941709))) (node (node (lf 1695903) (lf 1105960) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 1035951066443415604) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794259) (lf 630578719186059272) (lf 1794259) (lf 1794259)) (node (lf 2007261) (lf 6494019608349008805910) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233365) (lf 1117009264881107028) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548461) (lf 954873078876897352) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 6494019600652427411464) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 891806189405683744) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 9150539907251877609496) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 9372063002007264231514) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304034852) (lf 7453160222693544607756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 8560181053094384680996) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 909828290939273254) (lf 548883)) (node (lf 24741763391493) (lf 94564711235624) (lf 24741763391493) (lf 24741763391493)) (node (lf 57730333745223) (lf 1103466580228128776) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 6272631652368769122316) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 3539325) (lf 1044943977549987910) (lf 352267)) (node (lf 103915728511147) (lf 7822338316140471222316) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 1103490771497566246) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 828755799856988180) (lf 974899) (lf 974899))) (node (node (lf 936845489248239752) (lf 1144008872412823596) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11363716796102272647188) (lf 9150485882748046737466) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269653364884) (lf 6493929528659879837704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067201) (lf 909811792090497050) (lf 17249067201) (lf 17249067201))) (node (node (lf 14698143899) (lf 16644104312) (lf 14698143899) (lf 14698143899)) (node (lf 140200551866527) (lf 8265096220299510841420) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195679) (lf 855758701897170952) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408169) (lf 936857579513495584) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3391835) (lf 8191291208715307974694) (lf 1597603)) (node (lf 10846892702916925472774) (lf 12885426216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912455614601) (lf 1103473177566429196) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 8781415867995595816972) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13758472325) (lf 918817895927611416) (lf 1044943972181000260) (lf 13758472325)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 134704134553680) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 936830092259754004) (lf 958565) (lf 958565))) (node (node (lf 46732801155093) (lf 139647037456436) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465551376534) (lf 12483067962) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526426865689) (lf 101164196823048) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 936849887898239002) (lf 3178761) (lf 3178761))) (node (node (lf 120958896783508) (lf 774702705502683160) (lf 120958896783508) (lf 120958896783508)) (node (lf 1153027620231151800) (lf 126457528238156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332555800609) (lf 936823495189987336) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211569) (lf 8560036937906308562980) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 101166881472560) (lf 10000375941)) (node (lf 57727649128485) (lf 116554944118824) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980291) (lf 1103509461987557396) (lf 13758980291) (lf 13758980291)) (node (lf 16040878251) (lf 1044912086343778316) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187979) (lf 109960491499560) (lf 999910174259609674) (lf 1187979)) (node (lf 12819226795) (lf 1117004865827602484) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 1103509466014089296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905574121656) (lf 6125057705276382412822) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10671562903) (lf 954873077803057163) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 126456722931776) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 8191093033839028895752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 936838887815544864) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 900803495069286424) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 9371981933915436531796) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 666609715228344332) (lf 1892579) (lf 1892579)) (node (lf 3162431) (lf 891813892295540772) (lf 3162431) (lf 3162431)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 936845485422542896) (lf 79790579942186610048679940)) (node (lf 12550774955) (lf 17046683688) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 16442392608) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438291535) (lf 81368424120340) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 139647037456424) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 819252) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 936849887629803542) (lf 1810621) (lf 1810621))) (node (node (lf 10330573015638421438472) (lf 14630871130) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11732417495893935505438) (lf 9371900862525073948744) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810651) (lf 765686709349597192) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 1044931877552914464) (lf 3195163) (lf 3195163))) (node (node (lf 3422871587) (lf 1008889886126374936) (lf 3422871587) (lf 3422871587)) (node (lf 13490512067) (lf 126458870415456) (lf 13490512067) (lf 13490512067)) (node (lf 57731273252903) (lf 828747003226963980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 8560226089090658467876) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1044936279760633894) (lf 1138821)) (node (lf 55528088969221) (lf 105557411659816) (lf 55528088969221) (lf 55528088969221)) (node (lf 57729796874309) (lf 1103478674856214536) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166769830) (lf 738667310608580620) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1400971) (lf 3441023) (lf 999913478834339920) (lf 1400971)) (node (lf 103915728511141) (lf 954857685714108460) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1103478677137915946) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 8560081965106489327636) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 105557411659787) (lf 3422724115) (lf 3422724115)) (node (lf 12416606359) (lf 8486421110491804434490) (lf 12416606359) (lf 12416606359)) (node (lf 14161600663) (lf 675614716802023432) (lf 14161600663) (lf 14161600663)) (node (lf 1157564758855778496) (lf 6272640667264605274138) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120409073901723) (lf 17046683659) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 9371900864724097204300) (lf 1581121) (lf 1581121)) (node (lf 140202833862863) (lf 936823494653018120) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162411) (lf 114355115524128) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 8560289140584953397286) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1008916274136809512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362699792520) (lf 909804098797781004) (lf 114362699792520) (lf 114362699792520)) (node (lf 16644907238) (lf 8560081960708442816524) (lf 16644907238) (lf 16644907238))) (node (node (lf 139275) (lf 1008889885857349643) (lf 999913472794427460) (lf 139275)) (node (lf 7449485359) (lf 12482723892) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 134706147819630) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 1044916484390453268) (lf 2007253) (lf 2007253))) (node (node (lf 10268876933) (lf 918836583665713163) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184537) (lf 139650460008506) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426767385) (lf 936823494652723208) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 1044919782925172762) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 83569595023384) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 981901273710936148) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 1044909887320686600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326257) (lf 765702102512386084) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3539301) (lf 101166881636400) (lf 1105927)) (node (lf 10920940888539839889416) (lf 1008926169741606952) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8043708269824413548682) (lf 1103478675795738646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723248810) (lf 8191264172823892541452) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695889) (lf 116553870016523) (lf 8560289163674697580624) (lf 1695889)) (node (lf 16040583343) (lf 116554944118836) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 1103509466953613406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007725) (lf 7674584207470803320854) (lf 1007725) (lf 1007725))) (node (node (lf 1253401) (lf 954875276826345483) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 8043699260418551283784) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 990912328639266970) (lf 747672309497905160) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 792724797103849504) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 7822338305145354944536) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1008926170010091610) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 666609716570521612) (lf 1859747) (lf 1859747)) (node (lf 3309887) (lf 7674701308757696561188) (lf 3309887) (lf 3309887)))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 909831590682116158) (lf 84122371432581)) (node (lf 6862972516324592599178) (lf 954857684640104492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 792723702625468452) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584176538181550126) (lf 1044916484389994516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731785) (lf 864785690750451723) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 16643981364) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 6124985639985762959368) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544902529118) (lf 891795194289618966) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 123152013983755) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691405487) (lf 123158724870216) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832804045) (lf 7305703361494888349704) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 114361557975072) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 10201366552) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 9372063005305799114848) (lf 15503794375) (lf 15503794375)) (node (lf 61029808136231) (lf 8191048000041778364428) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 6494019617145101828134) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 7453277330577507614758) (lf 286725)) (node (lf 12013887651) (lf 9372062965723380514840) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 136354877866086) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643271) (lf 792710503452639244) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 111063023042628) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 1144008871808237612) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1103496268921569316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 7674584206371291693076) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 981879282806915083) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 9150449853951027707962) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 666607517547266056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773386943) (lf 891795195497594902) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101165338624136) (lf 1106020) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114341567) (lf 1117002666804543560) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 101164197117960) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227941) (lf 104459510726688) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3490133) (lf 936839987327434790) (lf 1204359)) (node (lf 94569074278532) (lf 139646432870440) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 1103496267042521096) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498665) (lf 8560036924712169029644) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017446539126980612) (lf 112159246352395) (lf 130854232637528) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1103490772168654896) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 936830091722784788) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 123154362794036) (lf 14161191059) (lf 14161191059)) (node (lf 12819259543) (lf 116560715481146) (lf 12819259543) (lf 12819259543)) (node (lf 14899789974) (lf 7453178234893030866952) (lf 14899789974) (lf 14899789974)) (node (lf 3252619) (lf 765696603612069914) (lf 3252619) (lf 3252619))) (node (node (lf 14832328853) (lf 954846689523728408) (lf 14832328853) (lf 14832328853)) (node (lf 106115691421881) (lf 9371927886321861476428) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114587343) (lf 7674737322161552801800) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 7010510435711887654948) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 936849888971980842) (lf 4630618117)) (node (lf 26940786663461) (lf 954875276826345512) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1103473178103300116) (lf 1663051) (lf 1663051)) (node (lf 16040960227) (lf 101164465717260) (lf 16040960227) (lf 16040960227))) (node (node (lf 385035) (lf 1116976279532273688) (lf 1071984262045827140) (lf 385035)) (node (lf 7449468967) (lf 1008916274136809524) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 16442392644) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496543863466164312) (lf 7453178242589612261398) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256524826167014998022) (lf 12482723851) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 32439015923739) (lf 116561118134336) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 6493992579054663139336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260685) (lf 1044919782925336602) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 8264979098121896673304) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 123159530176596) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095056) (lf 666609712812425228) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506485) (lf 7305703376888051138596) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3244399) (lf 891809487940780080) (lf 1122439)) (node (lf 10994466657705893576714) (lf 1117015860944044072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710789) (lf 1103509462390210586) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 6124994653782087483412) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 6711214091) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 14630469684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 6124949611188743929864) (lf 14698586323) (lf 14698586323)) (node (lf 2105565) (lf 7305658333195195957270) (lf 2105565) (lf 2105565))) (node (node (lf 48930482233367) (lf 116554944118795) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548475) (lf 9371864833728054919240) (lf 1548475) (lf 1548475)) (node (lf 6241869901) (lf 8191102041038283653128) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 1044926379994693664) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 8265096191712208519192) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 126458467762266) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 6124994649384040972300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 1044925280483311652) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 855785095410728998) (lf 286731)) (node (lf 29139809902627) (lf 918828887084204072) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852103) (lf 1103458883646619656) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 909804095509102604) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 3441021) (lf 130854232637508) (lf 1138699)) (node (lf 11068532857727317475340) (lf 864785693166534700) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 134702523793446) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 828753600833699860) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 11543085067) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 900822186766958650) (lf 12550824083) (lf 12550824083)) (node (lf 134155184283858) (lf 6051207670890045292552) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203706269886) (lf 8560289131788860375062) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10404368998033136959498) (lf 139647037456484) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325087) (lf 139651399532616) (lf 12819325087) (lf 12819325087)) (node (lf 15101321435) (lf 1044936277747367944) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 5906137120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3277145) (lf 8191246172719034187814) (lf 1597579)) (node (lf 1368103) (lf 1008908577555300392) (lf 1368103) (lf 1368103)) (node (lf 99135754491495030974873608) (lf 1103512759717183496) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66527500738633) (lf 765688908372852748) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758505101) (lf 83571943833624) (lf 936857579513495620) (lf 13758505101)) (node (lf 8707709976289488486540) (lf 1144008871808630828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1103512762401538096) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 891794095985967124) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 425995) (lf 14161240211) (lf 14161240211)) (node (lf 104465954128022) (lf 1008908577824047162) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287332377) (lf 747672307484590088) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 7453277323980437848090) (lf 3449251) (lf 3449251))) (node (node (lf 14832279693) (lf 1116976278524985368) (lf 14832279693) (lf 14832279693)) (node (lf 141300197744817) (lf 13691027532) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 7674755336560062316552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 7674593222366639472676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1044928579018194986) (lf 9463472261)) (node (lf 57727649128487) (lf 1144026463994478632) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175256455500821782538) (lf 134700107071508) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906660523) (lf 7453340366678639755276) (lf 15906660523) (lf 15906660523))) (node (node (lf 647199) (lf 3489988619) (lf 1044943972181147718) (lf 647199)) (node (lf 12819243183) (lf 981896874993221684) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 1103509465343000646) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 936831191234117654) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1252017190627065862) (lf 12885426187) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11585104749883086422042) (lf 123158187999296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 7453223270889304653832) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 90164517175328) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 7527172385566955733016) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064261315) (lf 1117009263874310228) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1859683) (lf 6493920523659648335884) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8191147092427720228900) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3482023) (lf 891809489148756016) (lf 1122313)) (node (lf 11745468587) (lf 139646433263656) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 96765278027808) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941677) (lf 8559964871516177481748) (lf 1941677) (lf 1941677))) (node (node (lf 1695919) (lf 327691) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 15033172020) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 7453115184498247565320) (lf 1728707) (lf 1728707)) (node (lf 2007229) (lf 7674638250666331865110) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 1144030862041055243) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 8486457146985404858440) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 7305676339897124077576) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 909820588183601184) (lf 3408153) (lf 3408153))) (node (node (lf 2617548835) (lf 9371900836136794882072) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1035951066443448416) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 675616915825278988) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 7674755351953225105444) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 936849888703545382) (lf 548899)) (node (lf 55528357437477) (lf 11543085096) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 134699301470216) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071984270166999238) (lf 6493992581253686394892) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 614411) (lf 3359103) (lf 936859785516154954) (lf 614411)) (node (lf 97318390292621) (lf 918828888695078956) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1103496269055787046) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 7453250299084138692628) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 1144008871808172043) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 7822338323837052616762) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134155184283796) (lf 828744803935240200) (lf 134155184283796) (lf 134155184283796)) (node (lf 17249018081) (lf 6272631660065350516762) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 16643981323) (lf 12550627475) (lf 12550627475)) (node (lf 17114325167) (lf 954875277900152908) (lf 17114325167) (lf 17114325167)) (node (lf 15101321423) (lf 8560145008904202862600) (lf 15101321423) (lf 15101321423)) (node (lf 3424553) (lf 108857557303328) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1116998268757737512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 765688910721662988) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 7305703363693911605260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835717) (lf 954846692946640920) (lf 936859778536783940) (lf 112711552835717)) (node (lf 3288719403) (lf 9372062976718496792620) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 16443179096) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 8191291198819703324692) (lf 958549) (lf 958549))) (node (node (lf 10182981044251920580612) (lf 139646432870411) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526425) (lf 1144016568390025274) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769417) (lf 74771354353672) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 7453340374375221149722) (lf 3211529) (lf 3211529))) (node (node (lf 120958896783500) (lf 94568200896536) (lf 120958896783500) (lf 120958896783500)) (node (lf 1153027620231151792) (lf 136353133035596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332287299617) (lf 8191291192222633558024) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 828755800930730020) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3424613) (lf 891813893100847152) (lf 11074117765)) (node (lf 57727112224777) (lf 14227767336) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698520779) (lf 134700240994326) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 7453376395475658784780) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187975) (lf 112159246352424) (lf 1044946171204403274) (lf 1187975)) (node (lf 16040452267) (lf 1144026463994478644) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 134705073340504) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 6272631657866327261206) (lf 1040507) (lf 1040507))) (node (node (lf 1253527) (lf 1008916274136809479) (lf 1253527) (lf 1253527)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 8560027915313891016712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 90165859352608) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 136353669906516) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 936849888569327652) (lf 3211583) (lf 3211583)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 8560226095687728234544) (lf 79791760533807327459983364)) (node (lf 11745452195) (lf 1144050653250650152) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323595) (lf 134705744511008) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291503) (lf 891794094777696276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 139646432772107) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 136347495727156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 1153055660864929980) (lf 101165136805910) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 84122774184073) (lf 1117012563415990362) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719620923834398) (lf 981894676641169480) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101305045) (lf 8560054936911655288840) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 104465953177632) (lf 3244315) (lf 3244315))) (node (node (lf 6644097059) (lf 123155503644696) (lf 6644097059) (lf 6644097059)) (node (lf 127007083520195) (lf 9371981940512506298464) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808365639) (lf 7010456379322219577356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162439) (lf 999889283538681892) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1071957877524906022) (lf 1204357)) (node (lf 55528894341157) (lf 116553870114856) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 134702523547656) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 8560027917512914272268) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1663115) (lf 3506559) (lf 1044949475108126800) (lf 1663115)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103509463463952426) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 936849887495585812) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 112155286732811) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 112162668904506) (lf 12819308711) (lf 12819308711)) (node (lf 14966907031) (lf 8559964864919107715080) (lf 14966907031) (lf 14966907031)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 774702701744554008) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 8265123241897275113548) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 74772696825864) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 127550328864800) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 7674638261661448142890) (lf 2483101701)) (node (lf 11745419427) (lf 109957874253864) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747592) (lf 134699570364428) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638249672) (lf 855785093665898508) (lf 15638249672) (lf 15638249672))) (node (node (lf 253969) (lf 83569594793995) (lf 1044949469739221060) (lf 253969)) (node (lf 3154468903) (lf 105559827677236) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 1103490773108179006) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 8560289130689348747284) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295441557) (lf 954865384644313146) (lf 14295441557) (lf 14295441557)) (node (lf 136352328261784) (lf 9372062984415078187066) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792317210304249880) (lf 74772696530952) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 7674755346455666966554) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 10200973336) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 119860995244116) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 8560289124092278980616) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375413) (lf 8560054952304818077732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3408231) (lf 1044936280431722544) (lf 73735)) (node (lf 10920940892388331929608) (lf 119853479051304) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679437) (lf 1103486372377247766) (lf 1679437) (lf 1679437)) (node (lf 130857723052202) (lf 8781559983183671934988) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302667) (lf 123151745089543) (lf 1044957166320730200) (lf 1302667)) (node (lf 1450033) (lf 1035944469373550644) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1103512766159634536) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 738672808166719510) (lf 893021) (lf 893021))) (node (node (lf 18143619768341) (lf 981896874993221643) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844155546) (lf 8265060189303468556360) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999919527894007962) (lf 7305658325498614562824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277077) (lf 101166210138144) (lf 3277077) (lf 3277077))) (node (node (lf 35736342749209) (lf 8265060162915189489688) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042021381) (lf 123159932829786) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430971973) (lf 8191020978444014092300) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 8560145024297365651492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3473785) (lf 936853188446388286) (lf 110510650499205)) (node (lf 1417261) (lf 1008900880973856812) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 134702523777060) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538181550126) (lf 6125057704176870785044) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 900814488306286603) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 17046683700) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076821) (lf 6493920521460625080328) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544902529086) (lf 936831191234412566) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84122707067016) (lf 15033491552) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115691405471) (lf 9150593976835685220424) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 7453277314084833198088) (lf 1810645) (lf 1810645)) (node (lf 3244321) (lf 12348751904) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 1143997876692353048) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 15435874404) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798918) (lf 8559982881516640485388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 828755801064947750) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 7674638259462424887334) (lf 548869)) (node (lf 15235113123) (lf 94561490010152) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 139653412798566) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643239) (lf 101164465258508) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 900799099506311300) (lf 3375485) (lf 114361557975108) (lf 900799099506311300)) (node (lf 59926403964965) (lf 7527109346167288709164) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464460) (lf 134701180977188) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 8560027921910960783380) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 1008900880973791243) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 7822320309438543102010) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 8559955857719852957704) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140754603065566) (lf 8191246163922941165590) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 1269787) (lf 819211) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 126457259802696) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913153249393756454942) (lf 891813890416492552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 1044939574134423584) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3539285) (lf 91265371242534) (lf 1335431)) (node (lf 11074289796) (lf 918836583665713192) (lf 11074289796) (lf 11074289796)) (node (lf 48933703852041) (lf 936823497538797576) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 828755799320117260) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940485) (lf 83571943735320) (lf 1044957171689521246) (lf 9731940485)) (node (lf 6936768500368374268044) (lf 1035922479141126188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1103496269726875696) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 81369766592532) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 9060515892) (lf 10403111059) (lf 10403111059)) (node (lf 12013854871) (lf 9150539925943575281722) (lf 12013854871) (lf 12013854871)) (node (lf 122059885166742) (lf 7674539163777948139528) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260675) (lf 7453250302382673575962) (lf 3260675) (lf 3260675))) (node (node (lf 12684845197) (lf 1008889885857480728) (lf 12684845197) (lf 12684845197)) (node (lf 106115691421873) (lf 1008918473428697164) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587295) (lf 891787498916200456) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 747687702660694052) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 999900283755282474) (lf 2483200005)) (node (lf 22542605918217) (lf 1008918473160097832) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1103475377126588436) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960203) (lf 999900281742016524) (lf 16040960203) (lf 16040960203))) (node (node (lf 647179) (lf 1143997877296545816) (lf 936857580050448454) (lf 647179)) (node (lf 7449600047) (lf 13422362676) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 134705744511044) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 738672804677025814) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256524826167014998022) (lf 1116994971229945914) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 9150539929242110165056) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 828752500516749320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 747687700647411744) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 102264782405656) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 140752589668572) (lf 6051198665889813790732) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 7453277329477995986980) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3285391) (lf 936845484885573680) (lf 1237127)) (node (lf 10994520700901422022666) (lf 126450683117608) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 42336231399437) (lf 134701180551200) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 6493929535256949604372) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 126453166161960) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1117012562409111604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 6493884492663606050824) (lf 14295916739) (lf 14295916739)) (node (lf 2105533) (lf 7453232285785140805654) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346057) (lf 14228185172) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 8043735289215570313288) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8560036922513145774088) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 101166478606368) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 954846690597830680) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027628456416746422278) (lf 136354072559706) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678058756990325784612) (lf 6272568601973985820684) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 7674737337554715590692) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 101166210383910) (lf 548875)) (node (lf 55528088969251) (lf 954857684640038952) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729796874311) (lf 1103463281693196296) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 76971719786508) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 3473789) (lf 936857586492899398) (lf 106507)) (node (lf 11068532859376786243596) (lf 105564659515436) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 1103486373450989606) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7674593213570546450452) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 11543863340) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461703204) (lf 8486403096093294919738) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098999269653364884) (lf 6124994647185017716744) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067257) (lf 738675003700281370) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671579283) (lf 139646433263627) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 9372062992111659581512) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195727) (lf 1071957875511640072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 127550328700960) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3342681) (lf 7674755353052736733222) (lf 1335443)) (node (lf 56627600613411) (lf 12482723880) (lf 56627600613411) (lf 56627600613411)) (node (lf 99135754527527676485861384) (lf 1103463281961631756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738601) (lf 8191120057635816423436) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552868493) (lf 837753102634795032) (lf 108857557303364) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 16443179076) (lf 14966972615) (lf 14966972615)) (node (lf 134155586912434) (lf 8560181044298291658772) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 7748434236364146507923) (lf 1138740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016493206) (lf 123157785346106) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426865737) (lf 765686706262507528) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 7674638252865355120666) (lf 3514795) (lf 3514795))) (node (node (lf 103364428988556) (lf 774702702281457688) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115557171377) (lf 1117004865827799116) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 909801897425715208) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 747687704002871332) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 909820589123387434) (lf 10000343173)) (node (lf 57727112241161) (lf 981901273039798312) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 1103492969312894996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906463915) (lf 855760900920426508) (lf 15906463915) (lf 15906463915))) (node (node (lf 647215) (lf 105562176487464) (lf 936859779073704010) (lf 647215)) (node (lf 16040468655) (lf 112156897542196) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 1103509465611436106) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200461544) (lf 82469277925398) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10268893331) (lf 918844280247222279) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 9150593972437638709312) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066907) (lf 7674584199774221926408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 891802890870751264) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 7822320290746845429784) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 1144030862041186388) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 828743704692031500) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 8560081973902582349860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926016521) (lf 3359091) (lf 8191246178216592326704) (lf 40134926016521)) (node (lf 102815948431523) (lf 15435874344) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 16443179040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 6272586620770541846548) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 1138728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 1117015860944044084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 7674476113383164837896) (lf 1728659) (lf 1728659)) (node (lf 1941725) (lf 792716003695263766) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233353) (lf 119853479051275) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 7453250292487068925960) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 101166881308704) (lf 3490073) (lf 3490073))) (node (node (lf 2885984291) (lf 981868288362102808) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 15033204832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 6125012663782550487052) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 936838888352776228) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 101166210547750) (lf 77978150488493595035746308)) (node (lf 29139809902597) (lf 1116987273641295912) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729259986953) (lf 1103472077786349576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071984270166999206) (lf 7305649320498383061004) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155211) (lf 3383707) (lf 1044946176573243466) (lf 1155211)) (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 134701315194918) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 7674611227969055965204) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 102263641554996) (lf 1543675923) (lf 1543675923)) (node (lf 12819308723) (lf 8265060181606887161914) (lf 12819308723) (lf 12819308723)) (node (lf 14967005383) (lf 675614715459846152) (lf 14967005383) (lf 14967005383)) (node (lf 17249018049) (lf 7453223280784909303834) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 16644137080) (lf 14698111123) (lf 14698111123)) (node (lf 17114325151) (lf 116561923440716) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 891787497708224520) (lf 17114603743) (lf 17114603743)) (node (lf 3457321) (lf 111056580591648) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3473755) (lf 999890383050309670) (lf 1089541)) (node (lf 10847144904496058220550) (lf 918844280247222312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 1103478675124649996) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 7453277316283856453644) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758734477) (lf 981868290710913048) (lf 1044946171204288580) (lf 13758734477)) (node (lf 3288719399) (lf 954865381221548084) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 12349038680) (lf 53331750395977) (lf 53331750395977)) (node (lf 958517) (lf 8560226080294565445652) (lf 958517) (lf 958517))) (node (node (lf 10268876947) (lf 864793387331960843) (lf 10268876947) (lf 10268876947)) (node (lf 16711688377) (lf 126456320278586) (lf 16711688377) (lf 16711688377)) (node (lf 53332287234073) (lf 891787497707929608) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 7674701303260138422298) (lf 3227913) (lf 3227913))) (node (node (lf 990895282450497676) (lf 9371720692151699734552) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1153027620096901296) (lf 139651667968076) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12986944728738600517712) (lf 8560226073697495678984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 765702101170208804) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 909828291610361904) (lf 11074183301)) (node (lf 57727649128457) (lf 1117009263874179112) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698537163) (lf 1103472078725873686) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 7674737324360576057356) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302673) (lf 112155286634507) (lf 999913472794493008) (lf 1302673)) (node (lf 12819226791) (lf 981901273039798324) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 134705744511064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 6493992586751244533782) (lf 1007707) (lf 1007707))) (node (node (lf 1237139) (lf 1008916274136809483) (lf 1237139) (lf 1237139)) (node (lf 105015911211163) (lf 139650862661696) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 6494001586253917896712) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 999889283538255904) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 9150485864056349065240) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 139652204838996) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 101166076330020) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 999895880608448560) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 864785690750517292) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1103473179177041956) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493358686254) (lf 936830091722489876) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473613) (lf 94561490010123) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 139646433263668) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972369477) (lf 666607513789169672) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 1044936278686892054) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 1144034160575987723) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070832476190) (lf 119860189937736) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305037) (lf 828759097586614280) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 108863999754272) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 9150593950447406153752) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 136354475212896) (lf 13893181639) (lf 13893181639)) (node (lf 61029808365607) (lf 7305604284502109274124) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 1044925280483475492) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 855775194571587622) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 123151745187880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 1103486371437723656) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 6494001588452941152268) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3539327) (lf 1071971072872398928) (lf 1155085)) (node (lf 130304007577765) (lf 9371900847131911159852) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 134702523875376) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1044936278552674324) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 116557292929076) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 9371864826031473524794) (lf 12819308695) (lf 12819308695)) (node (lf 14899888326) (lf 693629111553441800) (lf 14899888326) (lf 14899888326)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539877081226) (lf 83566373699608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 981896875664425036) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 999873890375729160) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 1044957166320730144) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 792726998811541546) (lf 4630585349)) (node (lf 15503515811) (lf 1035937872303685672) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325832) (lf 1103509461450686476) (lf 127556839325832) (lf 127556839325832)) (node (lf 136355080093896) (lf 101164465553420) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385041) (lf 1035911486239457304) (lf 122052099637316) (lf 385041)) (node (lf 4228243499) (lf 12885426228) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 134702925807678) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 8781695095570539806740) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 954865381221548043) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 12691900403601361141784) (lf 1044909887320227848) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178765) (lf 909811793030365210) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 1116976278525083672) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 9150566961834990714964) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212113) (lf 8781695088973470040072) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3457383) (lf 1071957878195994672) (lf 188423)) (node (lf 10920940892388331913224) (lf 14630469672) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388921925) (lf 1103490770423824406) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757540335786) (lf 1044912086343942156) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433739) (lf 123154362794024) (lf 1071984262045827160) (lf 1433739)) (node (lf 35737416622121) (lf 14227767348) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 5460866824533992112136) (lf 6107603027) (lf 6107603027)) (node (lf 1711434936395595868) (lf 6272640665065582018582) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13745439023113) (lf 13690830855) (lf 13745439023113) (lf 13745439023113)) (node (lf 846779546229620890) (lf 918844281857867848) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810525) (lf 7453232278088559411208) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 891803990382395424) (lf 3326229) (lf 3326229))) (node (node (lf 35736342700049) (lf 918817893578801176) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926090784102505085681668) (lf 9150593986731289870426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 8559955859918876213260) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 891802890871013412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370117) (lf 3506553) (lf 104465953390654) (lf 110511187370117)) (node (lf 26941055131685) (lf 94564711301164) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472298815690) (lf 134701180813348) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17114718439) (lf 6493992585651732906004) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 918828887084204043) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 1144050653250650164) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 666607516205088776) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902398014) (lf 82469278220310) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165338640532) (lf 15033171979) (lf 101165338640532) (lf 101165338640532)) (node (lf 140200686117051) (lf 9371954905720602493000) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810637) (lf 7674638242969750470664) (lf 1810637) (lf 1810637)) (node (lf 3277089) (lf 122058139484192) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1144040757645852772) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798886) (lf 8781343810401557757964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 7453250308979743342630) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p39770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc3fc91bea4ab00e405252538b5616223a9c0d10ea6210c434867aa4a3036c17b523d81fa125491e524d891a01741e0924ca49f0174926c41107d1491e92380d0a497204425d524980ba10441f652478e9e1cdc03b47558eaa03422c5c6f90b15051e02e8163028d491606b80e905e5490e2d8921aa4831cdc40a523f8df20dda91ec257082e1c9602e8724a323058c8c8523b8e960342115c22b046948e60ec833290e3222c43886a0a46f0db4199523580ba091c01e8072a4670d0c1b952318e6e1ed28d3c05d00ea469c399522f82c603ec12582b70f1d48b602e803f084601d2915c39d05d1463e2d884be8f1f01748de88430f1e08cc0088005231d46f602e873b0ed246f2914c05d02c6052a3ecc8670fb1489e06b80e905ed48963b28774a337005c068919b0e411e8e42187a28fdf21cc3f7522383f20ab23ffc7dd0ffd48861d482f68f0f1e1c068521f80aa0a5c90ec1f904411d363a680d0a21b034488684b8a437034425f910da21a1d2a90cc10905dd485e1d48332a42b017407980a100ea484e39b8742a42304740a242638686098a907c2cd073148360498262a41747cc12c879710f947ce35891f2a41304840dc515785c20e8a3cad1570f29481e1b7839e8f97222c3e5519180ba03ec0df9190a40b1d943be47a190ce1e82901c81b0fba1d223a3c7a310861d1a900c2cb05ed47fe43c87e28e531ca440d51fd8b5212bc29151fb8d8e47e636f8877111622228c8c1e323221df28fbc7c30f2f21b43cb51f58ce218728f9c6bd0d8d20ce445883290f321ec43c51f18ea6034240fc88b103d458635b82fd06211f268b087c8a3df0bf418751ed8c4243ca44ac897112a45aa3acc759110a1cd28f5c4a701dd47a625985a8a3ab1adc17e91d4a3cf01843a8878d01a219cc11d51e584ca1e76068919b0f391e6e441879aa3c7041c04151e183e217ec11d51df90e61e2a8eec77d0e6f21cc39b51cf80c2092c8e751db80be051a8ecc16303c546ce02f91b2a3af041406851d5861e454c1a451d3912e1f228e8c6b7061e45a436347b38f3a1ecc17351cf807601ca3a0c8850e8145de8be82e68dff45dc37f47318e6222548ac51858d42461442851c1812601840f891c104ca47363c491cb910a1e728d8c06123811e1e3a588830e7d1cae3ff872981a21cac3aa471f8f0e1e3c38f87290e661ff48d851c98e9e0342392c0d10e961d3c38f87250e661fe48d8d1b100ed471e06883e90e9e471643987f8a3871e3c42187fca38307c411a51bf8bf60f041f751bd80e6000c0a251bb80a244523d9c8850f6546e604e84a101dd46de8db80d08ecb21cc3b251b78eca21cc3a751b5886618528d9c0d10e9e1c943b2814c8f731ca43dc51b1800e0fa253fc8830ec1085e10c8a808427084c10d821714fd465602f9194a35f01cc8bdc0d122f61cca8d6c1790a45462e8c58786a35707140a251a985ae0cba8d3c71f0ec2051a8d2c8830f0d468e0328082a343074c0da4773910a1dca8cfc8830fe94676068874f0e4a1fe41f3519b910a1d328ccc71f232f1de40f25195823a464e068874f23231c943b281468ecf1d9c433878ca31f0514039918d8ec2462e4418732a3131dec8c3c8850eb1461644b886ea3071ca43c75181809a020a115c78f01a21ca43a942238446007c115419f8132067a8bfc1f10465067e093819ea2fb03443d8917b91061d2a044c065011145e637e9177912a1cc4443c8870dbd45d604c819ea1cb1af487251738d7615ec2865153a2a61f22368c6bb0da1080610082030d5d45161b4857f228945c635c86370d9d45be0aa832ea2db02b4244516b8d7a45628a4d1490f9145a643b87bf91161efa396c8790e5a1f8c1cf516785ba0e7a8b2c6b90e2e0cdc368472f90961cbc3f283a0a2c7447c01a51618e621f7a112c0550449457e0f083a0a2bb16dc8adc81f1116211a287c6bb09c615f409e850ea2b31b5437f47c18f820e848abc72d0fc5455644a9153912e1ef28a8c31122431b7c89087c08d931ac4364482190f620828a7c12b0d5d1dbe397876ea29b20e442687cea2972074418c8971061452644b8874a28f21ec3e05145815a06d28a1c3690de94506169827aa27f19ac424c57108aa11fa26dc5b710f221ec42444d189a2036c26d513d83f607e41af513b80ca0434041510987864422897d12f1b66103c6d3512fa25e36dc2098da4a2731c54321513785ce1e1c44187b0a26b0d8c1af47d391061f4a899c71322630d9c37a512f884a10346d4512d8ff644ae4338766a253100430286aea24f03840738034a24b1acc2f591238dbe2154890c87b1119447e0fd81fd0d5d447625980eea23715dc24251198d52148241ec8831079445e2bb8488a22b019421b8086a22719bc37a51118d721b42887c065021a021a886c8831021442e167868aa2130274254845aa20f17042df86f4a207128c881510580ca128c2198400a20710cc26c51018dbe0e7c444888b0fc143fe2bf90fd86d61bd287dc57f0de943e62a290f78dbe20c444b8886a1eb07fc13d50f38d621b1c2f2887710a7222c42950f185161b7c3d6886d111d43be35290ed8cde15dc37a50eb8ac2151a874c125025a06ca263c4c7099e03ba873c6b10d7a1b5430c861d0c3e19c4872c6c70dfa438e43a90e1912e2252274c4e709d200d2362c6b10d89) (ReplayFast.packedGroup 6 0x4a9a984c1e501464c1e3a0877aa60b15ac36f5303846a00541f452f589664bd2980c2b70be219da88ec2db22394bfe8e183eca5fb1d6c3a152fb8ba6186297cc76704714bde8ee81e4a5eb1c1497052f385fa0d1a978d1ef22a60d1a977c46b014544560879114a5db16d40f242a3854a0a8c37a52eb8eca46aa95cd2b90e654b9e42687550e661ffc97352e9884e01e2973c077000e0f9a972c5af03ca481690291daa5c71e443ff83eaa32f21348cb524b909a492a10fc5df043d4b8616d868aa5bf13fc09a52dd82f6468a96dd1db244a063233cc8430cf14b660138220a5af1cdc03b52d58e664b4e8d28232a5a301448d152cfa4761e7a966c3bb07d14b2e23e80b8a59319b415452c785b60aae25880ee854f0aac37882a6a58b44ac8ed52c38cd61bd2960d1230bd14afe0178228a57b29fc8d552bb824a1aba95cca7f028d4ade33682aca56b02843a38264a5671d948ed47b3856a07bc3d98264a5631b7c3f383a0a55f01cc952d18d23554a2e3879110a5131c442cb8706a4f701cc92fc73324bb29fc8ed5255809e468a927c88d109616da91ec78d2256053291dd1df24ed48be0b191aaa4571d940a6477782321dda90ad1c307d1479e08e814ca3c3017492e4787811e1e1a115c06104551bfe36a86fea3af0b148f3512980d644a28eac0952479470624a927a8e3f018c38f4777857e1dda8c7c0612549098e0498262a30303fc92f512f8922463a875c2b92455162e24f858aa1cb018c8f04897811e4852449c6d521c9224630f912e828b06fc0a2488f80d64a2a445c10d230122260359288828f06fc0a34885837e48ba441c48f249d21ee047925490e70af48e0486d8db24752435c057044101de02e807680e70174039407580ba01d203cc05d00f1152636b85488a8b1b5c2a245e78d66179a2f4c6b30bd1062e048818a8467018411940a5811e0292133c09304cd09960498264831b02440c643eb80c60faa1f4c06307d1028604780a08897025422543e780c60f9a1f7c06307dd0fb603183ec846f018411b423b80c208ea11ac061046908e60308238829b017c0a6414980be05220a5c05f0295112604a8448889b025422640a3811e028a189c6b706250c4635b8310862b1adc18a45078d6a141a285c6b50a15142635a85088a0b1ad4282430f8d6e0c3a134c09304d1113e04a844e8d8f1ac436346fb8daa1bea1a3c6d9068d152e36b854a8a8f1b5c2a348698dae43aa1a6c6d906990d2e36c834a86931b641a446cb8d621b2a281c6b50a051bf636a86fc8e031b5438045eb8d6617aa2f1c6b30bc5179635985e490cf019c8eb485590f62152431c88b11112036445880c8f53222c3d4472390e61c8a415c87310551e1643987848eb721cc3ad484d910648ea38ec8830e39201644188628fd3220c40247e78fd21f9a3e8c7e90fa11f1e3f487c68f5f1fa43d747998fd21e62425c84d109520e64268838904b21344124803909a200a42fc86d10bd203e436880e90af21b442b46a1912e1a823eec7dd10d521163ee8844905f1f74417481b8fba206a3f9c7dd0fe5210e421886890c3210c430484190ce2102416c86710591dfe433877e8e43221439047ed910a1fb236fc8930dbd223644886de9113222436f486f911e1b7a393c88d0dbd1a8643786a0802f1c9c00b47238e46005a390c721002d1c7638e8016a55b0d0c0e382bf06e549de0309276a357047402f91aaa51b06f494652ab820e01348d151ef8d6e47ba8a0c09b2281440e087910288b7027422d40b9812e02e2121c069048509ee04d827aa1eb026c87a46cf8d721b3a200c06b0801021603280848117019404545158d761452288c6bb0a21143635d850c8a271aec289408780ca021a369c6b90da5443e028910ea377043c8dd52a98e221bd2953c2db23d54a36048928ca4bb16d4213925ca39f176401a47ad90da1eb20d8c0fd239d06be0d886f3035d48ce15c8101073a0b923bbc093038e0d0c3bb818aa3c7013403391e2a1db1c641b390eca423071c03092108eef1ddc13451bd8b521e86275855a8eef1e843bb517fa37a1f6e42187da8f170b0c03081c724661e2c8bf52a58586071c1a1917f06ee1e2e3c588730fad4a060e5878e90171f74405513b80a244ea8ebc04f25011dc64418770a333023c07b8289008602823a5c101012a475c2da91990e95051608b815d0289020e034810d01060b2c94f52a3855e4a8608482f6a53f0cd417b529d8866148a94dc21921e54a660ba8522a52f053c097529582aa148a3a8c3fb0a450346068875110ce21042c3479d8f3a09a2949c06500a2021a948c4af0c394a3e3a880d0a3c705e48f151d7891a475a946c11903154a2e21a8086a513044425180eea50f0444942c4a501dd1e1e3c380a4a50712c428f528182ea020a93fc2cf05ed1d76433875c8ff30e740f1474f81a21d3c43987f9249149f68cf8732a4f7017404a872b249949e622e84d4a4ef0af48bf527582de0792939c11124dd49c63fb8807910a201a937c09b059203ba936c05d01a21d2c441873300ee0014115526b81de49a604b81b48ec346643b0526781a21d2c3a7888310e61ccc3fc8075000e0f9a932c1110b95498e08492608feb1fd44418811097d498603482cb01dd497e20e84b8a4bb01e492dd1dd03d1496606d925781da0bca8dfc0d10e9e)) (q (ReplayFast.packedGroup 6 0x249e1b093f091c7531c4718211124d531e10e8215119553160348243005603baa61c87710a6178aa60c3610de952fe27186aea2631c6489853d5809e0222413c63d0d9d208e1ec88230a0e1a6c34f85e929160c42411c823104e215c3e393d4a97b1a7418954bb8d221a4ca3e5475870a51d2a5cc6f10dde06d40d98053017152de22a8486901f21bc4078470a96b15842c18544a9670dac33780b7055952c6333821505c20a3a989c09d01364c4aa42c6b7290952be6ac900f08164042a56c3fb0c3152ae3939147061d4d669ac8076a9534124724828120b9529e10a85eaa94b027404c85730ab1528e26485caa943027404b866b090d527e4128502a93b025c014801b013205040db549b8afe1212a4cc6710df9525e43b87bf22c1525690281e8a9270c44a48c7c711021b22a47c097013651ac153548d8bca522e42b87c2a9130da4a2f548791de18bc4c44ffb84a23feaa42d12123dd520e43b87bf23dd5206296947f89be1412a3ec50528f70c44a3cc7c7104d4d4604b8029003602649a881aea8ef00e403954758e261c2aa39c2f7054d180e30186aea8e321bc42b85e2a8df0ab4a36c0df01a60bdaa35c01b0056089aa34c6d910c5519e2cb85c6a8cb0bf48a854638b06151aa30c03900ea484c43d545f812e02642bc81b4a8bb137c9d9d3b30e4d516e9e88502a8b30b440ff8242a4bf497c91654578596513a51cca53148a0f5c51c5455840a081c35754539066211c2dc545181260ad48f8544f83ee090aa26c36b27a5512e24a83c107de49c422754498222135a38ec06103da1c72a23c5fb07d9511604a84971099510e16181cf2391338607b810119c1434e0b3814a9f3316b42c44f979f32434c2d88f969f3316b42da8f98a883042414a80b8a87f1b0437e543d85920bcaa1dc4a309a950e61648291286f07e413d54358c5a2e1aa19c6270c422e0a44ac89510e950c61f98034a84b019ca12542fa83603bc04c835ea85b118c22f8dd2a6eb4dd41f3542b9bb6059c6e054298cc219ac22d5427905e1cf2a12c06b0a49508e2588706a70b4e141f64ed383de3b4aa0fc281283d508602b8140a83f02843a3920c8317071408e818aa83b212c44652df80924b7aa0dc09b05a603baa0cd109282f19ac32d541589fe14f23acc42109fe1d6403a5413822e04746e147598eb204d2a08c47d09ad503e0959174a81b13fc54e540b8fc20e82a04c05f2325501e0f78285241950163888706a8071754357540185da0d9c33780af05594ffe15a81ef04fe09929fec49d0bde0fa29fdc0ed01b6090c00f8086a7af12a49eb51b7837e46dc0a553f986ae45029fbc36d04c20d629fac39906aa4c7217cc10901710bc617c80d905e14fce8a387e2a7e30de41828358a7df15fc05b81b8a7db2bec9f5ca210c5e2bca9f4c3b72632172a9f3c5cf0bc94f962dc884b11394f8e2bc85c6a7c31c5c37a53df8aea14329eec4e50a194f6e08584d6a7b31c5c19d9110a7af0f0c20053d586261a742f453d3821602e29e8c82511194f3e2c185610b714f3640f88530bc61a6c281446f8ad60f6c23753cb86de0d2a9e4c4e30a214f1e2ba8514a78b11549b447cd8f9a451c8b053c382aa0cb29e0c27322694efe1b6835aa77b15c422a8554a77315cc9dc53bb82aa14829dcc1990aad4ede2c18548a76b024404a938f09be20d49d9c8210a094ec635e86c8a75f0b4c1cc53ad86221a4c36453ab896a16da9d4c52b0a0a4e9e09881b8a74b06649d1c4eb0aad4e861b186f4a71f158c9c7539f84e6196a9cec6df0d1a1b229cdc88705fa474c1a65399a3f21b129cbc27306b120de4078836a72b0bf41a65393a3f21b229c8c83510f21b229c7c4df0a954e3603087fd238a460c8e4800d046949ae04a8499109945162bf914506d249aa9c5c5710ab54e2602b8226a70f0fa49c2d27d00ed4e0e020805f01ea02840a28a7f0e7d4e0615c839d06e54dfe01f80fd04ae108c03b537d8ba619629bdc0f708ce011405253798af206e29bbc03f08160fa49bad27d00e94dce9b8906d084241929b8c40b082a41a272ace5d0bf6395269cd3711a7203cc706537181f603d4676536f8b3e13ac2aa536d8cde121a2e4c0db0ba64b822e2c5c90dca1712983c0a1260e07929b5c1cb23b54da6275856d0b1a155295ac2bd03e24ad29b3c0f9008a11ac05247b384fe1eca445c06511154d9608882f2a6c700f403b51cf8bb6473a9b0c57d0de94d6e9ad8788a6bf0f1c1e286aea6bb1ffc1f3479d81260afc1a1879ca6b7472c1345359a31608d29abc8410b114d5616683a926854d4e2518400a6a305042be81b4a69f138c28652cb85424b2a9a6c04d053a02e42bf81b306d20be29a5c4df0a894d262d584d8a68f07b496a9234a5ff4bfc11b534589fe276a9a1c11105ed4d06248884ca67f019c0eb80eea67b0b3c384533b875e1bd299cc7110b2e1c2a99bc075266b484c05153338cd6197a998c6850e0d4cbe08692dd809e4b7298ec39906ca4c72996c76502954cae0bc913aa6530b3c1775327859e0bca992c2c123914c8e2bd86f4a6430d0c15f87710f364c7c0088268a63f0d0c0e3818aa63b0c141af531b87520b3417b437d86fa03ba98cc2cd03b64a1a98bc1db22394c5634593138ba6197a988c4e322e54c3e2da84b8a61b0eec1f3530b8cda0aba953c1d700ce) (q (ReplayFast.packedGroup 6 0x105447985c1122e41ca479d07721ad23c603488f10822102c20a88f3217e019c2e08f091f3523ce81b85c1206123c6035806911e240b42e08d0091e30adc125955901fa01ac47888851f2923c6215816725021c5438888f3112a23c2aacc06b00ce3c1478384270b823c0aa80c06b00ca5404aac8da71b4a10646cb555980ca55646d984051b395566032951f881a101c6cd4895912a47caa8ed52b2a395406753942500ce01942e095011b16060ca8f9111118a14bca9588b4aa03100c07380d52a021352aaacda9080e3682a80cea703ea50944b5950100d6019461495459846101c6105501aaa617042df9501258601946a880691ac60394aab95451b015406aa985c10b7e039403580652a02352c33591072aaa35ecaabc3af26855556034806b00ca3574aa2c24511d5540620180e501aa01a40338065080e104c6ad8d171a6a35246d081ed02ca06fcaaa86f52a8a19bc23e8d990c7a0bcc6758095092a17b46bc80f5048a5402aaac06500ce345c0df8d4901ca0354013836b03560da41b282f504f633ac6bc80f52a9e010c98355538032009c11353df89c64f7aaa8c165037e07a2aa7c2810512350a6b5cce71a8a0a146b5554b804a0064aa5554d81ca0354179554b8d760502aa4cdad08ce33baaa3c199060a0d6aa3fc56328fd551607380d508ea1352a48d49122c1550e7c484111f1548de97b92349d5b091c7ea4ea792d625f2751c693062134060358069205648dc8144cff99fe109c21490cc99ff431c21590c883eb019403581f51a023ab42108ea283eb07d420584151d4d07d603281f5080e33fa0fac0651a0907ce0fa81f30d4155063fd91c522564724a9dc00b23b525ae2d5953b0806039c06a84d912d554fe35485229b07360c6b3496b9a6e0d4c032896b1b6554f6161878e9e132214784553baa7610542058d370806039c06a84d9217154ee1a9896b1a6e100ca9d496b8a6a14a4a95896aaa77039c06a806b09b2431aa9cc7bf062954de2bd8514aa6b102c843550988065422735c1631cd554ce03580671d96057c73a552f8d7a1beaa93c4550cb134de69b841d084e549ca975531858646daa97c06b215d34dea93806b00ca54bc2da8d36aa5f549c032806b1b4d54b633780b709111cae39583eeaa4f1034202841100ca36728cac36f22d5262e1b28398926307148ca4911922224c410e898aaa4b21dca91c7bf061d546e10c91eea92f525c3655517843a199c2f552fd81464bf409a54a7915a361a9fac5670b714e1e00a8005270d26161b29516924b199ca5348ad8822107484145bb8e66467c1f34353a2ca16ec4928353115a230400c80271dd2091c1139532915b019c0128019114e546c767815f115924962dd835301ca035403480650032009c6b191651a7a0bdc6c082271aa20914a8d88a6923f04cc68248adaa5e39e22ddd425067254921a9c8eb22ca16ec0348019004e0d4c45689850432089ca918f472a6216d445c435381ca038c034806706724444198832f0e1e0e641a993f4915b22b4492852d2a56247aa91c21901aa039417b806700ca548c6a28ed71f7e059c19c88c0aa47019c032824b1a8e343419c8d2b02ca23029bbc3bb26ed400e035806900ca35747d4cfa904a2400a91bc06b00d2019420684271ab916eea9383390b7548c603580670a45236612282471b01233ea45830e919748c417345bb8b762302427c0e701c601ac03395228b7754b407280650032009c113953111b254cc2dd8db31a7a546c12293431b0116ee0348067048e237c46788cb2a3616ec7678847109e057c3df87e706220e8417d9236aa67019c0328edd1aa2058c7aa48d981aa54c400c8027044e03940338065004a2364a99952b02820bdca9a8cf902c23432a9ac24b02da39fa46cd52b11b154ce07280d500ce01940128019048e0914a95814105ee344c0b08cfcaa6300640128ee92a5e3992774c06900ce01946b18ee902c63d8aa97d52b02813996034806700ca54bc687816d1cc954be034806502ce058467d552d866e549aa95c06b00ce54a6271852291b3237c29688d8a0ef4d0c83b5527a84a549607380e300d6019c888870f2a4716a4a90c4eb0a45547ea8f806700ca34566c581651a29547e0328d32a47b48f411d551d804a00640a0551b91be07844675519873e227e3f3889e9b0709146c153ef86d64fbaa8bc573033206ca49ec1172811245e07280d505ed24261088219121122be49e8917026622baa8ac5730de9544ea3c9160aa233eb41278d4eaa1f092c1238fbeaa1b091c6db550b84964152a84c0e701aa1362a83c06900ce0e1419855058e721fec20883e7000e01d29c0c1c12701540e8c6814aaa030adc115471f8e3e08d2a7fc6a90d5a0822a7ec30506c60d6aa7dc573037153e61dd840707cd53de0f694f5858a08d2a79c14129e315f428654ef87d2033c11a52d7a5ae2052a76c04d020e0212a75d127080153a62588400a9cf174c33054e58c1a513aa71c6810ba618522a7c54f22e953862d09174a1f70d9487d523f839e0b1c91f541f856a507a8f3c1c523cd537e02f81cd23e1537627683cb0d5d536e2a89108a9b30af411d54d783960532a6ac107010d534e3ee8676a9a3194435754cf871e4ce2a66c5970e224f8aa65c67f251153261b581b526f2531e0909174a8cf15b49f8c71128cd) (ReplayFast.packedGroup 6 0x54f27c4c6ad065d3e0e8c680749eef0eec1f54f7184fe48ca38fd3870e3d3dae25981db0e0a16a27b1c1f129b13d7e27585a10a3d3d3e4fd89e107b627a2783c1110b893c162088cfe9e07043417b4eff8a3a0cba51bc3db07b228da77dcb8528662e022a7c12d0a9d3be6032810722393bc621385b5097d3b963b3814a9d97013421b94d49d8707b416182329c17175c01a4daf8c1253a26d1c12d0aa645d26c9cfa904964aca6adc4ab0aa216a269bc66b0bb2114c32c4d3584e60aa268cc3691a2f1c4c1d94c5f8d461aa446fc2010596090a46ac41908d6011407c848f077653e43fb91c50fda20541ef852d097122fe048811d038a466a45cc3bb091e4d9c3a191c507cd22de33285e2916b1afc2e794c30d8d21c62e786210d8e21dc42988710db6178a0d8c5fb29e9016e033805b036222d420a840b1dfd22d603380651a36101c68b48b38afe06e2450c56309be140a0f9c56309be07ca40ec6fb21c61b2238ec131278d1746a0e85bc87a31a942934303837e52520fad12d07dd07ce40f850280b71c740fa83d102be06c4205803b082a045c098806900ce019402d817d114241bc45993c70b2e163445a88c7116e1ad426f86d50ac6140c40e88310a8a151c24a83c1038a476c3b1876b0ee61c843ff83ef0d8217440f986a11ec60c0c94648b38362105420590be914b41bc1a9471d8806039c06a84d907a23bec0d843d1836201941e8840d080e366c0fa83d10362058420381170262019c032817d1a6a06fc8ed87630ed61d943a087ff0efa1c74033806b0a4a101c098840301ce039403480652792356c45a85291172165c45288bf0bf61a2c6d148a581ce035403285ed07de135400383c108ba54746cc847719d51c76060952b116a14a40f243d183ea045c0d8813100ce019438e8d3d02fa06fc1e8848f092a36cc8ed8daf2a561d8c45a87411b3a0f5402488b32a3a11dc67843d18e3a01940fa813100ce05f469e83d1036222840df806500d2358c08b80e501aa016c0a28763114a464c07a810119e236046ce83bb009255646b9829505e5229603480651ac60adc1618d812226364a38ec06503ea057469e45918d5a0cca1e8c06507a206c483b8d8a87a306c4205841521110f3e0e691da86a30a24050429b85364b620d8cd1903ea01ac03483511eee3d7c0d88f71079e553415083d1053a3d3c12380d500d631c420180e7236223542bc84d311be12dc7c943d1aa9a0a840358c71236211ec1e843cf80d6019c765811700d23d7c09895330076016c705808f01e616443a180a1014609f496c8f4f246a07b439a8721079e3e222c8c06b00ce3b2c08b81312a661d949b58f8326aa0f467c4841d1f2506c60fa83511a3201ac0338ecb022e04c4a9980691ebe06c43998735230e1d0407e803b00b604d42c88f931f120f541e880a32ab2382c7b5921f1e9e1c7404a88a508ee3e422c8c06b096a1074aa143519a3201ac033835118be16440df8f03084e3c122c8cd1903ea05a4035806900ce34dc8148f0320d6045c2c84d379a3207d40b480fb00d601a420e8d3703ca1df439b8ec30362408a761c06b20c9317e0fa8d191d86109c62f806b00ce3c12761c3511a3207d403580671e06317e08b8917073646422c8d2b903610e962b8848486a3100c07380e501c6035403580671dca06fc0de81c103863bc47618ef91e0e317c86b83a506a20e642c884d898bf3b940df806700d6070c7838c5f03ea04c42019509220e16fc97b81b89dcb100c07380d51dca1362959c2471f893b9668c81f52ab61df439b816900d601a403393731dca045c959537382d204c420180e701aa06c426a80e501aa01ac9f782f326e54b6600c92d8aab716ac68c81f502d203ec0f24d1980d601940fa8d191b4d556604981f10e41547607a80a29a333464035806509fe365a68cc06500d6019c68c8161026205f49e488b4aa03010409a53718eb61dd29a3c46701454cee02080f525f94bde07380d508fa1352940c06b00d21862815c1632055029614480a48a0f207c28351b1922e1ca61d8933a897b1ca425e516983da08ca889c3a9122d435e071802506ca45d2865c7c7062942c63568526a0ef10542038d8483eb07d4837c581284940de36391690621409e07e824b056e2134a048733000601ca7c6c413083e365a753c427211d17062e090af085642ca2e0c421084643321d7c40b082e105486041f59d4e54042e081f50822102c20a90271f1a172c20184110816105481385c1198a039c07280d521124d0c1d784d4a04f42fc2df90b89f1b54040fa8415081601a40338f8d1dfe409c4429370a05b07c4115502ba5ee01ca7cad48b0bd53c2633584d49df71054205896b882242e20fad50100d607d44b58421084e42b24b5c06b218e107485748f1857a46c20fad50100ce01ac4788f0503ea3e540b180fb00d240ac4b580271df648d49c48fe89df7019c0358f051f2a06fc0b180fb00d240ac07287390efe07a41cd9343110a41b2478c1f500ce019447881832a393406123934691e354042108ea711e216fc2e0840301ce039406a806b09aa3e246618d0126e64d0c1d7c3af22260bca680c06b00ce3bec0348885204523ce3a080a291e301ac865842121611706072806b0e3223c44798d010b824d0c8374d0180d6245c835842720d923ce38c80e50822)))) (q (q (ReplayFast.packedGroup 6 0x4e76440939cac4f121c08584d8ac4b1b8c384562386b2588632986aeac3f04d48c481e4a9ab53542a3558989ba1a7cac45519aa321bf2b0ec211061d586e2be934eac330b6430c5589ab12144ab0bd11f044155b60c3854a8f5755b43d55615860a0e3c1ad5613860a0e3c1ac55cf8dae573a9eec21d224915be2b793dcac231c3c383560fa3e6583687988770d3a548ab05c693119d582641c96078cca2232b02c1310a29580ea4593e6973f15a42b08b9eac03021c0c14bab843a08645084ba3974615942b08baa97472f7c2b48ba2abff451ca5e55fd8bae1abaafdc21d0432285aafac6a92be957e60598488abef1ac49c94ba7974e15945ed55f5847e18729ccc6b1273157ce212841f082642b2af8c6ab06b157be1829446abdb084453055eb85122ab2af4d48d0629579e182838b06b14efe02b8512a2d745ac0c393beabcb0b848804b9b978215945cd55e38d720c1435755e18d6e218a396c72d0d8d577e42b90e2abbb199c431549fa93e2162504c21d04322822aedc3c90a3d45b62bf916cabb3158c2b58b9e959b158c2b58accabaf210c3fe55d582661412ae9c7c72b95574629483d90a052e962b1856b1749215642a87e2ab9f137ca2d55cd87b64f32ae5c693061d2b8e2b1856715c52e762b1856b0ace2e725f0c5630ace2f82ae4c13329b13a263fb94f89d0739f474485fb1d05571e3518614a9571adca5555c58422294a285d47b0a15218643087fcab4f569c42c55c3843228628f6c5cf0d7e47b2ae0c52b15d556fe1b69166ab7b086450755bba9160c522e8c1e10ba156e63f39156ab6f13ac28f545b8d6a516aadad573062556ce1fd851eab471afcad152b38ae60d9495950cba1961b7aad8c6a50de956be1b0830506f20d6aad4c85910b61f1c41295a9062556b629594d9a9765362ad5c4eb0a4d56a634f8508ab4f209428555a584324f9aad1c6210d8d56863e287c7104a1b7c34b8508ab3f0e3c385559d860a566e1c68358ab33448c2f24a6789421362313c6330c4e299aab5d56b0d91565e3489158ab2b0d9c9f055938d621acc57a55918e1e1c2aac7c2d303a60e62ac6c10f010d4e560c39394ab1700c40108140a75314ac9d486caab1304c41885587899603baac2c6b90e2a1bd2ac1c4ed006956060aa8524aaff04c49f7557d867a31f2abdc69f061d55a60988187036d4ea62bf8877103e4ea28a9d15325e5519636c86b728c945261b791f322924bcaaa1c82510b14e4635e852b272255a244dd543113555e62778034aaef14ac2978b7aaaeb1aa428f5155a2aa1bf2a6cc6c910ee1efc40f94d8aae71a7c2825525aa4a1b2aa96c6d52a5955c643b86ca9d47218c3938877228e3a8c36353d1a7a21422ab7c38d065955b68a3831486770cec1d9556baa7221daab4c4df2969559e27786aeaacb049c293556382ae13bc09755618b062252925c10524954a6e317929aaabf00841134f5f87f63d7aaaec2ed05614f8635c93e0aab74e548a991eeaab313242e1554d89961222aa1c87923e554ce35886b515c154b6431887723e546de02f91b6aa130dbc43655058a5214ac5c254f590ee1b12a74c50b28f20c52a6cc50529ab1a7c188539b8db24e6aa64d1f90d95530e294852b159140ae07d902aa60f15e4a6452e581ea4c1a3cec1c325c9071e0e3879ca69b04249a651e181fe4782778c0ff1de122d631088b486a304041a854bf81fe5412a0fc0f7283d52de27593baa9430414174544380c2510a93ac0fb24e93e662488f98a38303fc8e04f05896a3c1277cc0971df134d63368d34814b010c05245c180c255621d7c3af0b8152062b19480a92b15c4a5b54478d7652faa08c10b282150ee24e9446a86b1884a1a52ef81f24bbaa19c111287550a602080a0a76f15849db4263857e098a897c103225d43ae08090eaa83b1264227458b839e162a872c2c121c9225e01c889691271ac444952d98ae64b626adc1d51ab54ed6020951ca74b15fca9653878aee5282670c0fd19c14b2e2b993a4a573158c9da511382164b2a0a2c05f0289223e086888e90f703cc43d50f58bf6264262fc7132225153e0ea854e8c0f181c62f4f158e1e1b3a641c715222130ee02694d4986b1c3c38447a785a243d22a4c5610ad22572112c92d0d6e198c04a808f012619b44868987043a0a343d78c35044a30ec36f4225986a261c496808f012a198c049866d121a087414687a723a6499c4a288310122089479392b90b0215240cc8970844b30d44c3892d011e025433180930cda243410e828d0f4e474c93389450f5e1adc13c822519061b7a61ac987125a023c33180930cda243410e828d0f5e1adc3278f15186a1b7a78ac64f130e24b404780950cc6024c336890d043a0a343d391d324ce251441886f101224ae42c0854912e2154478a913d04494ae604786630126243414687a723a6499c4a287af0d6e4ae44b886d70dbd4dce2fd871ea5ef1a6c2a552d98332156295cc6f10dde4ace0cc85570d5a0d7a933c09101264e526bec4b305aa03ba6a6cd7d1a9a092c7e34d7d848a091c6be519b8daa1b5c4bb5193843a0a3288ec3050655444e1c28708a1c7189410a866727cd435e31282150cce42fe12d93e710a61e4a83bc02f003a089a837d2670002003c9ba506b86ca0d62814c00f07cd3ea69c382369f2750a432d4f9182c6) (q (ReplayFast.packedGroup 6 0x4eee0aa93bb2e731ab4196573785fa0dbc3e0402386ca026404d80dd01be4c740115297861a00d409b819509de4a5ab9ac10701712d762b98b5cab9f158cae7573382d20574689573186d24de2b97c4df0a115cb62c085c6ae57076c1cc4b5dadae156c9b781d501dd2d665ac85670ad62d728d0d1a1275d5ca60dc81b502425082b17c035032a58bab93c30522dd45567fb8dbb048e40e2824c36f22aa47ba56bc58d0b8d2b367ec8e49050a4122565cacd15ae1594565571985fa5c62b81c2112e055c9613f92f2ae47098497957218132026c1af571f8dce06e27e3c36f13ed386670c8fc705023ee202cc13b00b15c762d48d5b2e37076c1ad503fae3640fc71c82851f955c6eb8d827f051238b2b8dce1b05023eeab8cc36f069128a6513856b14515c5e195963f06795c56b7a9656ad9b065cb665713a37a1562177c0ed05dd5c4616482cf0cb50bbe06d82eea5df0114977570f82aa060ab86c1d322e939ae22d84ab0a49341668d8e791cd63412767d1db1a7b002c42649c38a56270a68dc15f1a3605a4767415f82ba057c69e43c98792116a3e0c7c1061d5c2e6c5905b0496405aa99c6b72a6550964279424ae130b5c1215707895e1002b82c36f07415c0e4fb93f323dd5c062048da6a14341fc85086f921495bfe0c98556adfb5bd4357550f8422556a86fd0df1a8e543c7d14be1842247ba5e0cbc117c15bee0ed8524adf3036406b8398adef0c6c29156f5860e5bd2b78c14f02f95b8627596d6a1bf5bc4b7050dda1be42ac37c90dcadeb0c2401a44d3894a134ab37c2d904852da6b3789cf0a722da2b37c5330a562742813d05121560d0c7a2481d8d7a20727bac061204d2df683e85b51ee9275e5be89d72cde2f1ab79c15502f95bc612882451ab15bbe0c981b2addb363482e824b20355b5627796d497bf15f427480350272144a5c7c58111352dfe5c78b7f17bd48e67b592390b515bae05b949aadd3055419856e78d5a0caa9cdc6b727352e3e5c78bd90a522fea5bfc52f0a562dfab72d07f20b60e747be56e386de0d1ab70d0012a1e35da837c06320dd5b7e5c684b7176d5b762bc9584a577048c95d56db8afe1222b6cc30906555b26b649001049e35da9b6c57f26d9225e6dd88971cbd5b5e2b98554acb747bc1b79152a907520c8f95655acb6159cb2a56d586121abab69d1090a3d3cbe1a18f2eada302ac0da56cf81de02ac98356cd89e6155ab65c1590a4d5b2612682571ab15b1e56884b7158d226e44d952ead8b1e6c3bc437d8b3217121bdc37b06f95b0e336857922612e961b580ab05da0ab25cdcba5173557a610e95e8ad8311d437a56bf89be158c44f4f959f2a0c3ab5ec62115f1583e10e960ead7706642ad56b982be3402a0fc045283d188e3118c04ad6f18b43178a40ad6b2ef42b28b96ad6718bc5194b6387b62d8aadec21d2b795ac62c692caad5f2ac410e8afaacc71c642bc85caab3f165cacf557b8f8e55ea44fd663110d1ebe3d7828e8dfb227c37e56ad8e2a45c2b55c71529455aa61b2839303220d6a5b1c3d916c513361ed83d916b5131626684c501dd5a9e2958bcaac17582c2f256a58d5e382e2ea8e0aa2d7137c43b8875106643848b58546ad47159c52756a1a28e0c540988512ad3f11142a2569d833256bab4dc3fb08715a663d487e0a80713b4a015203a40612e29c9c52b0ace1acc9c988632b9e177cab85697820a12eab4ac44b0fd21cfab49c53913d151e6a3c8508ad230f6c1ec8b6097c32f845e4568f816622caae1c21d2b855a3630f86cead17159c56f4bc18ace15845e05689830e06cab43c58127cb4f948ac52bf80ae4afaae1d5c315095a1610e82e1051555ce29681330e4e45444109572ad07159c09990ca8f5708743d5828cad030ce48885517843a545c14687af8f5e216ab2ec5672cb952062b385611775452e8a59480933f08544cf567fa2be59f69f98310acf71c3c61a84b30e1559e600f802f028159de2d283f70a49561e2619586855701ac155548d9e2a0c3c30f948caceb0f6c45095430bd547f68fe8520ace706cc0da967180a60502b37c53716e1174635a852d0ba159b63f09156acd713b41f983ccab730784adc86deacd313b43575667888a4e3ab32d1870fed598e4188546a8f704cca3d9480acc30ce4369565f863a0d62b2ec5611779596e5e2856b1751596643188990e01595e27586aeacab15a45cb5653896a16042db565182665202b27c3fb0881593629995c8ac970cd49e1564987f61852b23c5810e1559162d783a2973b07841d14b91973a2e42b21c3d51141136e26d86c8ac83137c434563f82aa0cca5dcc37922392e4e28c86ae97232e4c2b4856117212e4e5c9856517714e76348945a96b32d642b48b68a7274e743e3830f0d321a4c9c9546389be518ab1ec699061d58ee2d092ca96fb2df44eb56398a5614bc29989d0a98722845724b7d8a5a14c45be4bdf979214d45b94ac5979214e44f64ac38ace158c5ef49f785c20e7a4f5c9eb15922bbc2948ae093d727aca618535158527ae562852f15b1275e4fb89d70a5227aa011c099004658bab1bc30d06b12efe2b08bbeac6b1ac44315633895612b4b08563186ca06caa64c6b1299158be1ad835d01360c32b16c09901360d72186c30b061a00d2b15c099012e06dab14cf55073a3f2a8a8c6b722a1) (ReplayFast.packedGroup 6 0x1bac37686e12946172c0dc97f513e2278425a809f030e199423888370a8d27f6247960d07d927beb0c81310dd61bb435d89e709fe13e427e852f0a56274c4f9984513fa47cc43b8833309216042c689ef2d12151ac24c6eb0dc21a9428f98370b8549f693e978aa3f347e4ad158478cce604ac22c6eb27e1610e1398926b0831a94c1fc5a302b214828c2d1850bc560f60f6983b856e08d2c1cc741276960de2188cc6b06b173ca38583381fe5d3aa82c5990b8d2fc65e6950517e160be297982eb0632de4a828b6ab05f14d45e1582db0421bac37085c70b96166426358298a5614cc4fa582382621bac376962ab0431a94918581f8cca203ab0cd81f2c32608c2978533135660a430f86b93042288ac14d6b71479608eb0c86b914e1608609886eb0d461bb435283fb0a46147c30a861902a66082b0cd81f0d725864317982327da04cc50058238c5e18c4c149822b05704240dc58298d721a94511982787f64a52c11c6b917155866c0f86b92c3214bc60056198c3e04c437586a30dda1ae43529619170a609c291851f03b2609430a8619304312cc16c98210372042c0838440ac33607c09886eb0dda14ac299961930461474c1389d3037230ec0be5823b046609e1fd9824b0471bac37085c716f158665c186a50a3e148c0ec861f0d4610e4c1184a530425864c12c6b91445608e2678beeb043019c09886eb0dda58ac077581f8d76607c5e586b90d7618bc5ea581f8d7629528bec10522f960761fd8642b03719b42e9865ab0330864a415817888a4df29b0c6bb06d64d82978c2fd25e1605695d8034b0270874b0553cda79a53d2c08c6af06461872c07c26f2269603633f8614ac33586430a580b8432582ac04c67f18bd5cf6b9e8034b00f19fcb0852d988aa4b62c02c5a70e155c6e0ea971ab00719fc30b4fb389d60f226c1cfb31b0635527d9cfb30496091c7e74fb39f6609448055801838a06f468557ff8b62079abfec1f72711583e35e86672c1d5fee2719294aa5f160ca97561f822e06fcb0f57f98dde1bcc1565735809a5cd2bfbc05527a526e635a86b7137144de14480f7226d5fd637686eb03655fce1618238a6e712749b957f1850a119c54b57efafde3f6482e824520355fbebf7825304924002bf7cfbf049a3e8abf6c5f30bf63afa97dd2fb0d155fae0108086afcb374c6e48dd5093a07b41dd84072ea1288ebf397e514e1285e5358a23043a285abf4c211042a2bd2bf3d7e714d2188453757e78c5218bc5fe57e59802189460257e38c623002be6c24b1c495d3601e97cc9ddf095c03c4d159a2a05bc0b18ef49a27344c0b781631ddd344ebf18d129dbb5d340b78edcafc705946c0574d9aa205946864d7584965d326b6cd731ada104c6ba57e18402090abefc03901415f7688f9388afb704740c642758d0609d432d57d986d206d2bebd45504f55f560df81632ed15f4e20a84171d755f460ff860b04855f3ea2a9140af9b094403957c9af921ce2be5c2c310995f26416853caf8f0f0424a83e8af8b00e403a57c381ae03ac26a5733a4de249a733ce672e6633f2be0c7b921d5528604980911be1395e249849d1cad45f615d917d29415efe3f98748af7b014411357bb86d619b4b6e57b9821e10dc26c8c3b09a2128424357b78e2a172a976c10325d948060869200af6b013c0a057b3a71a0fa4bd8c00f002a08aabd7c25519f55eb6167925122154c3e206930eac1b575c33b538b88aa4e2ab05d60d0d1e582ab06d60d0d8d232e07e88cb00ed5eae24684baaf5317541fe8618af4f1c1c2d097a58956116abd1c587031a1dcc41f57a18cd64f82bcfc4590aa95e762778522a7b711dc9ed579b8e2a1b3abccc5a12dc15e5e33590faaf2b19bc1784017877a012c00b57938a2e5152923c05d248d5e4624d94f8af1f123ca7c5285821e01940ed9284af1b026c16880eeaf1712541e083e6af1304640de818ca66f10842339336af0f09ec1038658af0b16bc0e192748eb300ec3ac5783839a0532bc0c4ff07bd399e0b481631ccd5dfe19a9506aed75dac3f04edd82c63b72b23c36d2c8d5df607e8076aef7174c9cf57798ace56b2bbbc2c306e55dd62b48862aee70664bb8c36506b55dbe24e81ed2ea15db62228658aed71f2c1a4c2fd06915da607d81e323ba01d2bb3c40b21795d962be9142a247448c45b576380d6019c27585a10a4d5d8636c82fd0d415d7e6ac85fb1b0d4e5e1b19396aebb4e7c13995f0a73f19b49cf575b86665d663568522aeaf184cb37433b8e2e0ceaaacc5772ab10d460208350a9430aeca50536d816e4db2b55c5772d555aee2b996ba9df3076c77c4d3586c634d2052c0f7014952563359494a86710c4a19542981ea50a2ba2c70f2e895b362b996ccab271adcac957558e2a5a02aa0c30b20d521c63598870aa630184a98523781f648da97ec05f2a81120e02092fc8903120c3778480aea7470c11c57518bf648540d8574f883a00fc03a574d8f1a1ce4a5fc073000a08d29bac163297e104489581470026000c9ba574b812224c2aeec6b32bb95d2617682eb01dd5d1e2b28726ae8b1c1c16d870a8d13013c04243898d121c221c3c389070e03bab3ed67d2e095576055955cae871e9c30e5269813249a2ba0c097013a121ab80c3af1b3a5c046dd573f82ae0cbab9ed6f52acd5cee04c8097035d))) (q (ReplayFast.packedGroup 6 0x94c50958e183fe372c13f8ddb1bb237142da8033185e1004c4b860d0b8a377c1298a10b1bf10dc04557e580ca49849378dc92fca395c6e558dd81fe01dac6dc105097d51462068dda908763246e4810510ca4714421849d00c6634c2f69459289e372c16b94511ba263660e598d79b8263561908dceb1a71044430c49d07d918d62f78dd3309a10249fe88610c69634618e8dceb19f0ef46e9502d812640b2c66c093012a372c6eb84a12835632e12682450496377c6e38cdf319246ec6ec58c98bf612740828ddb1b8a621420698c7b14e2052c62c105058a092cc61c41126e5630608081c329a521ce122827f10e53c260ed84a500ca043ca0d82db0e0a4c5c04e92691bbe10dc7849314b1533714c3cc1bf3169534e2f8824d056e61e4006823529a61e42c3cc2b700c262a48f853598be24d64c3c58bf9b8262f628e8ddcb1773704c5cc31f1b9d62de6e2811303824c5c6e85359800200349ac526d812a123493658b58a3a3702c59cdc128561e3ac58c1bb037e06f46e08dc3024e15448ba98af86ca22cac56cdd106523702c55c39d1ba127f615d85ef081e27f2c54c8430ced629e8e283ecb14b337cc51c4151bb5485619f920c9caf395c6ef82491b8e4cac6e74e57b142100c6e98435086e375472b85fb0776485487258a1821a58e6b1c808ab13f008488a563982f2373a912c5fb077612741f74b698f9a0d221a7c34f06d645020c5d1e7244a062a4f2c36b015606e24b5c9e512d636724f2c405081636ca4ebc9d716d258e429d853513c962762da85ad1ead3d9e2d88f669533199c3328a98b13714cc29c8bc2b133095c1288ff696872d0c1b78b22b12f145c1004ec99efa34cc0b38ec89cc7059c0b6816f1cc5476607d91d8a26b0d8c89a5895b12a0a1413f8de8b12b378c1408ed6b1275bd419656ff8ae65bfac48c57f08fd623ec478eb108ce3762c47c46b08be375ac46c34304d14b5e07f92d72f55622e08181650b6a109425f92eb102962261dd93fcb10f219cc39d8731969621624785b5081a12fac41c021080162062499874b0ff06fc0a5546181e6518261cc6b9067a30e2abec6b92af961f622f97ab30f7204c403844aaf57117cbd55877a84261da5b2c6f916c961e6162824f24d961de35c833d189561d607f8427097e490403a5873808e312ac38c04719ad61be0238c0eb0db5164a2b82aeb0d71ae419e8c1cb0d3502497e97cd80260f9a6c6d7cd1fb2406c1238d8caf9b5f3412782491a8d5f367d182551ab144d689a81d306b15bb6b7697cd19ce093467257cd849e095c70f56ed9c765f3467956c9ad925bb223dc10b08f6134ac2ccf47049e34aab89c255049234b26c1c5a92e2603ba6abcd831aae6164c348d831aae61646a24689821e1a22518c5df16d5286e50d8a091461355e6c1825304aa09246ab5869849a3502c33c411080a3682c32c41b218d521e086808aa4d3521c9344d19870a3462954c579255149a69348996ae27038406e809d01325c4a934c61f0d9e1b943739268b0c7025c04d86e30dce0abac30c3612e41617e1c29338b0bb19b498950ff8cde43faa73c09d0136539ac2dd3150cb959f617e967c99ff187c20b8cfeb0b3093c12b82551f41615e8e2978ab0ab0c14b904dab8be636aac29c36b26a1614604d8099060a44d28fbd1f723dd613e04b809b1b96371c13f8dccb09b371c2ef8dd2b08b47141f4580d81360264c05c36106b95f262e9980caed70d8c14a82cd06be074c07756f38dba5866317980a89f30dac27c46fd86de1bf4b8255eda8b2181c32d552386de5dacb8255018dd61b842e551879856461c66952e1895a4b8294ec41d198d461e2088ccc990b10d42914c31aa461a742f34bab822e052211bc1ed048e08da574c64319712b6628e843a943f287c574821514f92a8e5d595ed154527be34e830e905f1ae431d44838862190a238d7c900e9011e23881312de6586402384ff198e11c402384ff0d4a20dc21a91ad195d011e23896190d721a940238c6f18ea05e429184350c85011e023882f13de11c4b0c85b5090605e465c8cb3086e20da241c9ef0b6a11c40ad96190d4a148c2908ad9187620dc61f8cd318c603d408784d3022e11742414ad9886a10cc66948378d72190a417c47102b6586456c8837191231f40bc8c57022e05143b1876b230e20bc6428c3b2a0230c2642c403086e14f42da8c84906f11c40ad96190d4a612c2018837197205e463181450ed620bc29e85b5253a334a41bd84b00a2089c0fc8223237620dcc22584b80a2089c0fc82230dda1ba461d910f05596116238815b080661140bc8caf196632c42da848f0a7a53e4c24d19f10516116352852295b31a946378c7518ce05e41118051044e07e429188378dda1ba421a888f18760ab2023d6190dd61b842d585cb008e20dc63a91bb18cd20de087847102b62b649498c3b010e31f4618803702f203d4b0f8c56808f1bac37085cb0b5611c4b0c86b9008e20dc56c8c3b0c86056c65c8c3f02f203d4b0f8c6295b311c40ad9619080610dc29e8cb9105205e453f814518c520de35c8c75086e190a238c83708e127be35d8bc314a2086456c483782da05ac09886eb0dda06e49558c1488e311c435c8a0088e31aec23889e889f35d241da44718a5e275429589f52c3213fcc24858d0b0213f427c89ef0262) (q (ReplayFast.packedGroup 6 0x127406b8dd31b8a03a4b7d8dd9086e022c0fa8dd1326204046e78dcd066a4d0ab7dc49d0776040c202993107d237443fd81d303b644aca0997831bb94c0611f81431bbe020c6e682532f7a371a896c0d701d2513c1218dc7003e00cc8d1808702b61d4c6ef82531b9e373419a92009a7b12746f047539b8a63f421b8ddb1ba637546ec987f225a5e3a037c0e919be01bca278dc731e237046e7831d260101be69e8ddf19be01740dd85ed0c1618346f08dd5093a01bc6e081d703a207646e88dc31bba371416386f9012203ec3a9406f9a7a377c3058de10c1a375424e806f19bd4c069808dc480df37546f085ed0376052c3b587ff07da0fbc037800f00265024163992a9a7b373c190831d1b8234f46e2530baeae375407482430c16377c6ed84130bda4c2c6ee81d91b823714c3f876b0ffe3ddc6e9530baeae375424d993f327149ee0eb96fa9ee3337c0dd81f71b8e00f4ca08f711ba2075c0e98dc51b82504c07d927a9ee337140ff8dcb057e0db466f81f73282024c6e3803d00ba06ec07d8073235e1ce439d877f0f723dc46e69943261637746ef81d91a7a3702ca1c1bb0b5e269c24d8dd503d2184c1cd93392f5965066e3825504a2377c9858dccb27f06ec07482432eae17b43058dd51bbe052c209993d8ed61ffc1f6593b9bb637140b299399b8207440d75937af22162442087fab26b376c0b78dc4a60334f46ef8cdf01f637440748c2f2602371c1288dcd2616378416399311baa183412194591b96625c0498ddd093e46da985c0d701d2182c99382f728b20d9c985593183760b1c24e992fa5fa46dc049800f1b960fbc2f69458a60334f46ef8cdf01f603a4a72944f1baa17b43058de1093a41be9bb8dd29a7b337c07d8dd1037634f46f0930104aa371cc9a8dd520de37740ea9413325d4c0666f80fb03764c046e3803d321e01ca980cd3d1bc2337c07d8dd1326a375420b906f00f2377439981d514fe48be9178dc2a4bf5d346e34d3d99be03ecc988dc303aa377424f9301037601746e9922d24be34f4399517f81f60e7412b917f06e964d60748613289d41be07d81bb01ae03a420b849b20de0ae415f8dcd1b9664ce14882f2b26304740dd8cdf325f497c6e9530199be02fc16082c70576372c6e88dcd03ae074c6e28dc11b86058c9808dc7007a09549575301871a50e2963c06b24d203bca0d82b305ae0b346e58dc91b9a07c496382350f221f749804585858a093c24584af094612a433d8ddd1bb2375c21480ff24da161425f592da4d2649cc95d8d11ba164a60ff98d50105649e15c82c71b9a378408884a724c13ea620b824f0be63ea2924c5ed24914a7e2558ddc810704341658243253e468c041817eb117621440d876aa53f370408682cb1bbe0144c268dcf324e4a7c08682cb011637646e28ddf24d201a46ed84390b6a059430983f913e6378407785c509260754c458dc2b24f374c2f68dc5021a377c6ed841f02ca649c04584331baa61fc8968f76b24f043494f5925a8ae63c46e35923891a64861de844ab23f123c40a91c529f118d66e983bb0c6907d616b810f1b8a06fc0438dd3003e0eec12185ed03ea052ac8ec4332fd64412c8dc7910ffe3dda97cd2f9029564662118dd2b22f0b6c6d784b1005a03ba963d2690be617c46ea92c71bc164560e5805f247a47248d991df002208ea91ec00b001a48f27c9cde101da0364249849d093e37646ea8ddd07fa0fec2e98f930b1a1362c89c1bf038262b2c88c2b505cf09fc17358bd822237642478491317a37528c5d18b00ed643e8c69228b1770b7425a8113321662ea921c4912485627e1ab854f00d6076c257941b01e230bcc4f8dcd021a50e466f8dc702c6643c6808dc8b21f5164191990d8c221abac85c10d1b9a10d4c838ddf049a6426c688dc8b20f37140408ddb02ca26aac4fc3570a9e076c617989f1bae15448ba8657229d627e6ed805f02ca1d2a962c10f258a641c6ea8ee5321217b42f89105313e377ac84d4f72526371ac83c2c50bf65d449128dd2aea31fec3fe912b2306476c0088234a58b100c2198dd51ba60eec24e92252ea21fec00892c4b20737040df8dd3320a10ccc8159059ba6043c04398ff3207375491299018ff644ac0a558ff80a2371c1228dcd31423704086808b1b8a06fc0ad82491bbe07b40308dd3004236bc6f082c531fe37649a985ed1dca08eac7fcdc1037e022c0ad8ddb0206443420c85b50926375c254974b1b863b3c25c845d29b63ecc2904ecf902a20443b28ecea21b123404a8103086a022c0438dd3285a00846d78de131fa372403082c51b9e05e46ed8dc10b6a10640df910cb1fb10d430693fb080163ee00d809d01a649a46eb8ddf010e10dc6ec843530ae3752c7cc065021a03bac7bc1c105722132c7ac093057e4722c79d18b047149ce15b82bd1b9a49cc6e558f1848e373c1908dc8b1df00fc6e95857a8a2040cc2b8815310a376abe8c2b3056a0adc15d8dcb1b925f446f058ed9b9a094408282bb28b20b9c13f8dcab1d307fc0fb98e906ce0abc37781b8b1d70ea46e758e983fe07dc90082a6b1cf124c6f058e5805607dc6e398e103fe007c04384351bbe6134c719261086637646ed8dc50b6a0df453058e39b96371c6e682a704fe638ac70c1ff1b96082c06d810f021a3734153827f31c210d46ef984d31c7) (ReplayFast.packedGroup 6 0x51c6ec806f1b9208c466f8dc5078a10d46ef8dd31bb617c42da8de121da07d46ea81471bb201bc6e48061037615743a9928f109a210440884b908ba44242a085a30b0e37723a9c06f327237222aec1471bb2375cc4783bd30f612e21e2cdc503ea37540a38dd900de372407580d708024f5c01083c51bae12040428095285a056c0a98dc12a6237440e981db1b8615746ee854316b508c6896806f1b920b0c1188752a25b374cc9a81471bb201bc6e4806103765d3c3998a7f109a02440058dc323b607446e050ed812602546e58f838caa375a0facf8303e93e66202930c83eb051c6ec81f51b8237140ec8ddd0b62376c2e2993b081a054c4e84f83828e376424781f51b8207446e18091037601bc6e480611b8a040c0eb8dd105864a3c42091c9238a07646ee80eb01d2100c6ed8f9907da50ec37b85ed0d1637820facddb1b8a051c6ec81033116475a0a3c06f1b92035c0a38cdf1b8a07d46ef90ed1b9a3e0c1248dcf1b8e4a4c9958ddb231a37043fd912b23ad3e0e6e28ddb1f061dac8968dc123af0594c3f512da1da37340a38cdf1b9e475c0fa8ddf00de372406b81d7265605e46e88dc723460b0c0f68021225a08d28ebc7911f071ffc7c1918d83ea377c0a38cdf00de372420184331baa374c2f98f76a1db07d46ef814719be37140378dc90376093415b810121da100c2198dd51ba617cc1dd97b325c648ba896c5ed0be644146ea50ed80de37240fa8ddf049a3e0e0a38cdf01ae4a4c0fa8ddf309a29a20fac14719be37140378dc9185e24c46e682b7020207d2498c43701d6035c07482f32686136487697c283eb051c66f843701ae07d419dc15b011507d60a38cdf086e3e0c6ee8ec3126202440058dc303a2074c6e0833b03e93e0e7c181d91b813e0e0ea8dc303b637440378dc924220cee3b3833a9d87126c8c68dd4867737440378dc9028e337c8dd8dc703da10dc06b80e91d8608ec12285ed1b9e022c6e6955726860cec3204931828e337c21b806f1b9201840dd928f22563e0c4988dc09f07035cb1c4f7582f2022a498cdc500de37240fa941303a654c46e841f58376476a0a3d12d1ba2075c0e98dc51b82504c0fa912b028d07d60fa8ddf225a37440ed8ddd265a075c6e081d32826371407d8f83126237548c68dc3012201bc6e4806103761ce491a8dc71eea4a3a8c6c49f092e3784c9f8dd69eeb01bc6e480e9057a0adcc464931a25a37440e98dc30122371407d81db1bba075c6e09413265a01bc6e481bb01d2126c1e78f75126244ac6e682bd0e72372c91a918d1b8d3e0e2018dd3007e3e0c1e7512d83ea377c0378dc9037603a416191d71b8207440ec8dc31bba371404880fb326a44b46e698e5288a1de4980544580de372403081bb288a21346eb849f093637846ea8431327f0f0c6d758e587364d0a896d93523ae37046e280fb03b237740378dc90376092c1ce912d260307a42d78ddaa25b475c6e08dc501f607446e1809103b237740378dc9058601840dd877b0ef2472c4269301225a37828ebd9350376052c0378dc9058606ec07580e90ed244ac3ed918331ca091c1258dc71b9a4d949a18291073637146e5837501f6024c0f88f630dee475c2f6910b1bc163960378dc9037603a4a9e8ec324ee03f46e3988d9b9637348c6c29126c907d60fa8f9181f637120fac1f500de372412781bb1f2237542f984172f660b0c3a9cdd1265a1d4c8c680789f2364d47c8532d83ae50aa7c8d32d1bae02540fa8ddb00de37241278f911bba10ac03c87330e6e29fca2187531ba14cb60378dc9049e07d40dd932d0806374c01f988d1bc26394c9cc2bd326319546e558e5b26a01bc6e48061037646bc0488dc303a262cac46c24f058a4d62996c06f1b92093c30f93d70bda374c01f842300ee1ccc8d288f11b96174c32a861683eb01bc6e4824f32324c046f080c103ea1ccc985d93500f13e460378dc9037607640ed8dc11f223742980c0c1019e01bc6e481bb093e37740ec98b2a45f033c0378dc90be608e20faca7f0f3603040378dc9037607d46e8912d1bba07646e08f919f223712896c0c1019e01bc6e481bb092e375cc5981d11b8619546e581f131193dc60808dc48ea706ec0eb81d326023702174c2bb05d107d60eb81d31b8a48bc6e0406fb1aa4c2c6e08dc500de5bec0fa406f80de3754996875280df3dc403780eb01d2639412180830c2237346e78de10576371403781bb185e0c7418c8dd10d5e0e7487587b10fa60dd437c85171bb91d4e0fa8dc51ee237846e0875301063734080993132551d4e06b801f225907d67b88de11b82035c07499391baa07d42f68243003e00cc3a98086b27301bc07580e931ca63c63068242a617370403781bb01d2337cc9a8dc501f6376c869912b0e7201e4039842b082a00f46ef8dd529ca371a7b8cf7126164cb66e096fb1b893dc606b801f1ee244b689691a29ee3371466f8dc102c6376c0be8f70a603504c8ed512d82b637046e2806f037603ac617817f063a0c646e8912d31ca4d7c98598fd1bc2020c1638dcd02020e74174932d0f6944b60bf815b1b823714c3f87630ee614946ea831d03aa504c89681ff28b24c2c2f685d31bc207d430a512d83aa370c6e8931f1b9501bec6b912d19be64d4037512da25a17b46e293010c1618346f08dd503ea5bee0b28dda83eb))))) (q (q (q (ReplayFast.packedGroup 6 0x374ca22941909d60802a22c493096a375cc478901077a61ea92fc4a90cc11f760e192428b0b17c4162824f046a1e4440d87dd0b0945fe31d8a231bbd220e249849d093237646ea8dd7013a22221bac6f71b8a06fc07880d31b9a0b64037806d02c6044c6e7831d1ba2649c1ce917f06ea377c3eb860b0e6e513c92f408383961cdc02f823131ea372c399919f0286002c009884d05860ae46e48dcd0106337ca2c85ed0c26220c6ea408383fe51643058082a827072c0b19357321e08c41e2c3c500e94d5e0e5805f046200040038003007a476c6e3876b0eca515c3ff85ed110637543098de12693124c16391c8a65b01846e580930e662134995cdd103823712980c58d22e94be6399919f080610c46ea8dd31bb60eec97c82cf1bc212742fd83e8a5f34d546e887390efe4d0c1cd8dc502de07040f152c584965df2947cdd50806376cc8f912ea493374c6ea83bb091e018c04e8403046201bc25592491bc237149478065021a63e4930926f059a37246e58dd10bf60704c2298f4a51f12d421d5249895612d403782cf31f210ea8f0c8450ffe374c8f0978f1ba9478620185b5046213046ee84910386395e25c845d0f6f395c88444c19ba616d4260843523c2337c6f0803f02de6202260c3c3080616d411884b50886636c260849308ba378432891090f6e371c028806b185e5c528f0c4030b6a08c425a806b05ba10d466f81131ba605bcba787390e7a1dfc40d8901013a62dc98b98ab03d1240611884b51bae623c24684b88f6f12d403582dd04161edc21a8dd323c2026c04e984f054e1204c478900a3c312d416e98b723c11ede6ef825324d201ac3db8dd131764c5a3dbc5b504620e7487587b70efe5544c5a51e1896a0b7466f811304a205bc98b98ab23c148d6258806f059e63e400d9269111e377a896c095092208c42588dc500ca01bc0b295311ba20b6c3a58dcd021a63e4c8b92691bbd1d2e0b2806103860adc3a54e578a82161a0d8cdc5086e0444045815b082637740e1806f00ca63ec8f58de1093e021c6e991bb1b8e17b491a8dc903da0b140d88dd51112440cc7f82cd0b5608d46e8878d0df24d5a0d8cdc502b6104c6ee81c30362628489641b19cae06c291ac111086e022c90083351b9d47ae16791eaa45f09141268dc72376377a908c3bb093a101c2f683e90ffe1cf401f91c39b8a3c2607d816f00e9395e8e192248e9f1d3c51fc1c31b891d3e2088231093a018c1608093251e21343aa912b0e661ffc51f874f0bf63724a2b8dc7007a01dcc928dc12f9a5e0a3a7c0930582127403182310e9d28fe03182310eaa1ffc9244a0b858209920e3c5ed038e372416582f70c760cdc6e741c79416337c2f6848f0462018c03785fb1bc212cc167910b25ea1bdc6e88a3f24de03bc6e5809903e2071c6e14a3f8586019c6e081cb122e37141cd816306ea1f5c3ec87652a764a3a505c06f1b8a63ecc2b8dd709564984c7c8dc9059e17ec6f04635a8b23722209cddb021e12945ad8dd51b8a01940378a0b1bbe49a420980ef147e373408086351e120b6416a8dd11b92372c0e0839d21da17cc478878d0efe4d240f446359b9a377c0878dd51bc24a4c6e382530c6928fe03284a5021e01bc6ef926901de375493082cf1b925fb430d90ed147d282e08784a516b637546e2806500de46ec6e38a0b1b9a49bc6e598fb1ba603bc93093190776101c1678dc91ba237840e0976f1cae44b6c828dc0941746ec08784a516b63754032806f1ba60eec203912d1bae02740778dcf2fa2371408082dd1b8e3dd46e081bf231a12746f082d905aa37246e582a7048a282a8c6d2fd07cd44b65ad8dd51ba6101cbe88dc50202043c04a84951b9e3dd46e081bf30d1282e13f8a0a96b72d6c010912d1bbe44544a7c021111e3734be88dc502020f0c6eb80951ba63764240988f091a376c2da84190972253c4089879109944b65ad83c31ba644b4240988f1bb2106c5b0512d96b6043cbf54b5b895e3714b83851d1bb637045ad8dc90c2618346f08ddf24d2475c896918d1bb144b6249912ca3af01bc15982bb23ad46366ef926900ca01bc08792932f1a4984c2698e2a25b06fc02f82310b6a109476784be96b714746e085172e0e37140328c2f16b6376489682312422377c30286091bc20b14ba5918d1b8663fc04c96fca42344b45ad8dd9095e3714037926921da463415982b723af63e46e6518dae0e17b428e8dc1037e3b946e88231205a5d2c6e5989f1b8544b65ad8dd91b8a14746e081bf2e0e17b406784931bc236bc6ef90ed25f13b9677297f2a1db09241268dc7221e37325adcdc5095e14746e081bf2e0e17b4032806f021e051c6f08daf1bbe49a4077814b05aa1da46e58753a3063d8a0a3cdc51b8206fcc8192c480df01bc0a38dd91bb610646e943c5884e376a0fad74f1ba501be6ed81471bb201bc2488ddd03b637440ec8dc11b8a0754a0982310b6a05945ad830280df051c6ec81bb1b8a01bc6e881d703a6076c6e094131bba5bec8ed876b103644ba037c1471bb208c40fa83c51b8a01bc6e4806103760b0c947877f0ea637040ec8ddd0b622d6cc9d81e896b7035c074839b073a0bdc6e6475380de37240a38dd9046215761619914878b051c6ec823100de372404880c51b8607440e98dc1322a3742118c1031b8907d62f681f51baa) (q (ReplayFast.packedGroup 6 0x5064c785413a82601bca6257b180de12bcbd882cb28265312bd8cc2f1b9a1474c4b8dc1285661e43998a7f04860b5c0a581cb1ba15bee037941324c153ae2108ddaa9af058cc6b54139b8a044496bcdd9255b373c190831d1b82504c6e8522f856e1cdc8ef987aa1a73dc425f412b9ba600fc213824b25ae375c39e881b0e6629fc213824b27ae374cb7d8ddd0a3a370486980cd038a04ac6e151af9b82072cc594635893a376c15d8f71082a18d46e580931d863724c6593729d87376c20a831d1ba20c846e0942b039661a231ac2bb1ee218d4a2c98cb1b91051e0a38dc8914f00f415d8f7126e601dc6e4873300d21e6c45349a19b960704c7a48a780de0aec9ff93731b965e346e44635882a4dcc31a43759342376c6ef85ed114e043c66f92ad1b9a129c6e783751b92092c15b8dc51ee205bc97c98f300f12686453810f19be4ab46e68ddf094e373c1ba8dc9049603646e28f710d161bdc88a8ddb02de01e439d87b9134210c46ea8dd321d6374497a8ddd1d86070c2d799369343190419c89a0a22b4be46ed437581b2182c345832106ea3702453c4a71bbe01bca6b8ddb1bbe373c9568dcd245e445466f82b700c237147b884a700de05bc97c80790e761ee46e9803f29d643ac6e888a701de46bc04c81bd1b85229e033817d114d46be253806f01de63348d991aea9d70b6cbf95115a22a10dc04580211eea056c6d784130a4948be253806f28763724125922f19bd535e6e4943b85b2182ca6252f98842374a956cddf094e30bc08882cf255a4be426a923f1b9e04449a187290cde0bca97cc60b1b9206c466f84031bb6374c01f8dcf1b8a03ec97c8f08a55b0b3c0888ddf094e01bc617910b298a37246e793431b8a0bcc33691331bb648fc201843719be374c07d816f007e4be403a523f89aa15dc26c522da85637049348f711b9a08c46ec806f00da3b944448dd5082e030405e99011dde0fb403485f31b913b9666f8f711b9a0b3c16582c91bc237246e585f1049e23c43c887ff1dca375420b943a9dcb337c7b88dcd0596372412782cf1bc217c41648dcb11e21e3442087d9059a374477291eb800a01bc28e8ddd0df248fc2c5918f067e15048d84ee59b8250ac7b88dcd059637241668dd1049e0b3c6f085f1017a3b92777c06f01e208c46ec92691ee237348f58de1111203bc6ea84a11dde0f046eb51e1a33e5e2a8d8d1751b853bbe20b93fc9d87126c6ea84311d850c0e08891ea8537371466f816306063bbc6e6806b1baa12546eb80c1019e01a46e48dcf01ca03542458c2f1a02371c179829b053e46c4883847309ad0c0e8d9806f06060b3c94351b3800a00ac00d802d013a49a46eb8ddf092a3754304843129d53bbe0348eee8607371466f8dcd2366058c06080cd091601bc07788851b9248b46e8839d06ea47842d5830303d2376c34580030efa184c30587371baa5f4c78451e19b8a0e7466f91b3019a122c0378c2f0b5247846e192290ed21f6c9568dcb0ca6595c9c6c3191b9d478661791e0a45b371466f8885321147866ad8dd7092a37543099897048546ce16c8eef910a37226bac6570d5d24062fd98cb07df4e34bd883ee800b055c002979c8ecf49346eb414989463762095c03f04624b5c25d8dd708ba536a002c1571b825ecc08a8005091612bc25484a31bba375c6ec81cd012a08c48d94005803a24040028dd90256563466f412b825637347b88031120210042f681572f66376ca15814922561ce46ba8dc90c1a377c2158eee825700146ec803112021004012802900de1d9c088888923d649bc7c940058062240420085ed02ae3704bd98231025637746ed922b19be47840a4942b084e37343b4912b29ae460c39c8dc900ea001411d522b96b605946e251e182ae0524895942b0e7261e2095c2310062240420085ed09de055c6e097b3022a30bc0e684912366024491e8dc31b9204acc86490182ae48ac89587391202337c8f08dc929ae37347b8922d1bb250acc3ccf7103e948b6218942b1bbe48b46e954d7805e01bc3b382cb30f147864808cdf245644ac39c87692306100cbd9987b29ae37340608766920348ac3b5881b080600a42198dc51bb2374c6ed85b5120247846e68767246a639aa6bc40302ae5ecca6b824f1bbe10c4a1581f51bb1535ea6b8076b0f7092c96294d7800a08ca915c1571b8248ac9b5c1bf1b8905260ab8dc1022a50ac0a4522b82ae370408a814c8ecf055c6e0805f2f660454018987b059e0b2c16682c91bc237246e88dcb0396024c91591c9046237643b384311bbe17c47b1918308661da466f942b26d51d9e20085ed29ae1d9c7b1587b82ae3704bd9811500620094014806f185e03bc44498f901e2376466f8dc502c606fc8ed94092256024400087391b8601d4095812d080610a48948ddeb0f3220c6f086130485613e0bc91a2afe743ac6e857edb1de491a9aad3551b9d5fae037824d049e3734c7c8cdeaf675eccc958309185e0b1c15f8de11b96194cab3460f8c1e1ababd9cdc9057a372c1628de1185e194cb6a5273858a378403784a724e55e0ec5c942aaedf073cba5c31f1ba15bee20185ad0922555e40d98daaaa362e46e8553b8b5a1244c3a553180ba16b42488231109a20448c0890108ba44242a080d0a83330bcc4b8ddd0406376c2d68de103fe00cc92f84010806) (ReplayFast.packedGroup 6 0x17bc6e48dd506ee3764118849305ce371c02881f7289e00d406c83b9078613046e98dd7080661f2173c00f1bbe08e42f78dd50be237242f682e701b2638412142e7801e377c11c85ed0bde37541bb8dd9092608c42f88dc928b2372c16092691b8a01bc26084031ba6376c2da84bf288a206425487b924c2373412982e68983021c9fd988286ef043cc8e4239898237641bb8dd5093a003c6ef8dd308120eec1f487fd230617546e482c5021e003c6ef82391ec609341248dcb0f6f37346e3878b859264ca2eac5d513220ddc6ea849d001e377c6e9840907760fa43ff80631b8a51646e582c132261d547b88dcd28ae1e2a2eac377001e377c338926900ca001430d87b700a207dc01a85d50c291ede338800f06ee186c6ea849d1bbe374c20483bb07d247140318dc51b8e1e2cc948dcd1ee2094c47699130f630aec8e4478b801e377c2608dd9309a371c1bb8dd5093a374c20483bb07d21fdc8e5810f1b96638c0f782cb0e970bcc13e8a0a8983376c1bb8dd5001e377c2078231093a3714c63988488274a7c6eb4377801e377c1bb84a3095237646eb84131b9a13041fc910f1ba61204a16984d08362d7a260c377094637646e284af1bba16c42e28bf288270ddc2548dd7012a37142578ddd0386128c6ec85b10462122c15d841311d250b425e441385ba036c076800f1bbe09341298dc91b8e1ecc1fc929286ef003c6ef83770826373412682531b92371c227c1f72f79104e1bb800f1bbe49a48eb8dc500ca01bc086926f31f249846e582cd1b92024c0f88dd100c243b40e084331bb208ec11891df26910dde0078ddf24d201bc1bb8dc908263734086926088270ddc6e48dc5089e3774c688dd103820e742098dd909261302209c10f0866022c0ad84128983376447688e922f9113e0078ddf24d2475c6e2992b093e1be4875867b100a1ec21bbc00f1bbe49a48eb8dc506ee37740e184c11ba21d2c6e68f71089e43aa3a5c3771bba13046e886f91b8a070c24f800f1bbe49a48eb806500de04349378dcb11e240b43c6823110823764219925309b1130624f800f1bbe49a46e2806f3182373416698f886ef62a40078ddf24d2475c1bb8dcd1ee2113c19d8dc129a6124c6ec8ddb086648aa227c061001e377c9348065000a1ed43d891df24d608d4a7b8dd703d6371c1e1805100690dde0078ddf24d2475c032806f021a49bcc7c8dcb059a3744478878d0fb21e24403800500de13043a5918f089e0dda3a5c39b11e21e248e581f106de483413e82f089830014037878b06e6113e6e1833f22ea15042a88dd70932633c227433b9b8a43acaa841b1856e123c20785f331b620548e291df2605051e0a38dc5037e0adc030800f1bbe3dc49348065084a490c6ee922b320e06c4249848d1bc2375c98b84c11ba25f0440c41b1856e018490d41479b8a06fc15b80611ee2003c6ef80c71bb610940b28ecf31b5003e0a38dd90fea370419d8de1001e375421a86091b5e4f5c019894f1bae5d5c6ee8dc9225a376a007c1b11b9a5f440a38dd9046237143fa8dc11bb6123c0df8165081a1d2c0079868867706c46e697d1028e37641188dc50fea37040df805f09260cec6ea8ddb02ca3b3cc42474b82ca1034bf9433b83623734be88dc50fea37040df84351b9e0cec6e4874b012a375c9eb85ed24791d2e21a87f51b821d2c6ee922b1bb51d2e0a38dd90462124c3fa8dc100be06c46e697d11b8a06fc3aa88451b9e0cec6e485b1097a11743a587b71bad1d2e0d88dcd028e37643fa8dc11b8a1d2c6ed433b985e63f418c935e83633714c7d833b0362378219dc1471bb23714037923530f23754c2b8dd68363374c0868dc531f6051c6ec888f010e0cec0108ddb0b6a10640d88dd516b663f42e28a3a8363051c6ec8ddb0832124c1188dc50fea37040df83e530ae0eec8c681b10a49223e6e981471bb2371421a8dd5251e615c6ee92491bad06c66eb84ab23ad051e3fa810f086e0cec20981471b9a06c42924147911e187c1ba8de10fea10dc087833b010e0084c7e8146911f5f447b8861f06ea378421b87f51b823714087833b0826377424f81bf1baa4bf46e99225325e37223fac7f51bb210dc08796388363128c21b81b13106223a3facdc5000a01bc61787f5038607040de8ddd1ba2370c28e8dd530ae375c25598b10aa2116c8ba835529b91fd66e2806f1eea373408698fb221a61e43fa8de11bba12ac28e8ddb24925f948878dc6a21b37146eb9857221a37523fac5811eea37346e9987b096a1fd421a888f0786376c2e298fd083228ee51d98ff1b911fd62488dd330f608c46ea840507761fd41f35879895a0b3cc7c510d9bae37147ba8dcd021a44327bacc2f30f237546e7843502f23dd404480db0a360c6c0109128b0f361e46e9587b9b8a16d46ed5879877610146e2848f0462376c2da8dcf1b8a0c7c6e883e7073a1fec3bf81e6afe706fc8c652cd891e101496654519b8a123c2598ddd28a216c4c6d519d9baa372415b80630462122cc648de1095a12cc6eb8ddd012a0f04a288a3f23395f4e6f084ad1bae12cc6ee9451078202540318231091607fc6e582b52f6646723d9cdcd1ee2090c0fb81ff1b8e372c12987b2af6707340e798aca8275ec46ee84910462515c6e3803d282612c4a0c8ddf0852095403b873d103612fc2d68ddaa833))) (q (ReplayFast.packedGroup 6 0x337c16284bf048e371c6e782910752372c995874f2382104a2c2c00f19be371407d848b01da039c070805d00de0dd494384a124e637846ee8dd7038602548df44bf801e337c11898c28903003c66f8375095a1d9c6ec433b8292122c6e2800f19be03eca6b906e85574ab46e24239985e1ca46e741c7882263720a4c1471bbe071c93f8de1029237242fd8dd50bda18f420181491b92051c6ef81c724fe3784162806f00d610c46ec8dd3047249bc1558dcb1bba024c1fb42ab80de01ac937800f19be00fc6ec82311bb605246e4849305560274077851d059a50ac996807485573764a2285b51b8908e625784a91bba375c04a83f6838f05246e485ed028e377c0078cdf038e4c9c1798de105660b3416485fb1baa374c01f863d028e377c0078cdf080610c46ec8ddb0462124c99691c2838f05246e48147001e337c02e806f05d608e46ec82310556071c6ea806b1ba600fc19d8dcb01260af40f883f71bba12bc0778099013a370c6eb851d091a0ef445f8dc087ef374c6ed8403001e337c51f9530867701ac03783f724dd071e1558403028e05246e482eb04723764118827d1bbe003c66f85fb091e071c6f0833b1b9619541488dd71b8e091c01e927d00ed0cee6ee8231001e337c02e8093057a07c4c758dd1039e4792155c1470bda18f46ef42398bda377c03783751bc217ec6ea84a3111210c40168400829317b416581491bb24d0c8b2917e829317b40a38ddf28b2372c03782391bc20b2ca6281491baa003c66f874f038e377211cc2cb264e0bdc1b3866d30d9051e0078cdf24d2051c2f6823905563724b7d94570b0a371c01e81491baa17bc20b8de100ee12b439991e11bad0526165800f19be504c0a442ab828e49a403785f10be637846ea82cf05550b9e11b803d2315051e6e7814705ce039491042e7801e337c0348dc9049e019c9168dd1058646ba0a3d269001e337c037814705ce093c11c8dc91b9e4984190831d091648b46e98423067637549bb8377a9ae371219dcdd31ba2378425784a909460fe46ee870d0902623c5b242e7828e3784934861f001e337c037833b097e372430d82e724de03bc6e58ee5059a23c46e8878d234a1f64420873306ed12fe19d926900de498424583ff1baa12fc6ec84a1094a64b46eb8ddd001e337c04a84172f663e4439244bf801e337c20b8dd3259a00fc3ff873d31b90cee934800f19be01bc19d8dc92df60b2ca2b8dc70b0a12fc6ea8889282637622c2c00f19be635491644bf801e337c20b803d09164e1219dc1471bc249a40078cdf00de0b14173926f01de372c77282cd11e237443c691a50fb2210439984bf1baa127419d44bf801e337c1bbd919001e337c03c91eb28550b9e1629269001e337c03780ed09160b9c19d8dd5111212bc2548dd91bba375c214926d0b0a07240e781f11b8637446e58357287207b46e3433b882e1c7a173c00f19be5d4c7774147a4d201bc167814701dd08e60078cdf049e09546e494571b8d051e0379269060637640078cdf095a375c2588dd5249a1ffc39e87fd2306122c2148231028e37240d898d5285601d20d8c00f31de337a0a3c00f1f52337a007c1b10bda0b9c00784bf1b99003e17381b10bda051c6ea82391bc2003c6ef926900ca01bc19d8dd9094e03bc6e982d905aa10241dd8dc91b96093497188f086770b9c0d885ed028e375411c8de1001e377c934806500de123c207837705b203bc25694511bae20541e0984485cf06c40078ddf021a37340878dd9028e3754207848f0bda61ecc6398da8363051c6ea800f1bbe49a41738dc90676036406d810d021e5fac6e68dd930f606c219dc1471baa003c6ef82e71b9217cc11c8de124d23714032806f06ee0cec6e643779b92051c11c8de1001e377c934806500de0ddc07784a7233a37621bbc00f1bbe09340a38dd50be608e46f08dc505aa0b6c6e58dd106ee23c225fc1471baa08e46f0800f1bbe49a46e2806500de0cee18182cf30f237640778dd70462123c20784b3078237741f485b1238a2054a1684b885cf08e46f0800f1bbe49a46e2806500de0b64a2c966f289e644c6e5801f1b8e0b9c07791a3010e056c20198e91b8a08e46f084a71bb212cc6ee85b10462122c04981471baa018c25f9243102e0ad43bf8dcd03d20e6c17742e78126051c6ea8063001e377c078810d021e37346ec82b504fe094c2479176828f08e46f082e7028e0cec6e387bb1b926384b3747bb801e377c11c8de1246a373419d8dc704a61eec40a91df056e45a219dc147001e377c11c8de1246a3734173810f1bb203647b88dc500a2513c6e48061056e09343dd88190f7243ac19d8dd11b8206fcc8593d70112375c0ad848d1d9d1eee0a3800f1bbe08e46f092351b9a0b9c0878dd91ee212c46e287f50802100cc83912f317d051e0078ddf0472378491a8dcd05ce043c6ec8f7124d2019400285ed0c26372415b824d028e1ed43dd91df103608d40f581ed1b8e014401a87f58786374c6eb841b2f55051e11c8de1246a37340078ddf0c26372412682e7021e37646e2833b1b82376c2da81468bab014490e42e784723784258800f1bbe49a4032806f05ce03ba1bbd1df0f6a43aa173cdc50472378416d8dd105aa372c91a8dcd001e377c16c8dc9049a43ac91d87b48473003c6ef926900ca001411c85ed0be2) (q (ReplayFast.packedGroup 6 0x124424f84971bb237846eb82db237106c60038dd500d6003c66f814702923724125806f0a3a3774248849f092e37646f08dd706ea46e416a8dcb24ee46943998230800f06c40668006836305246e481b11bb2071c0a382b7001e337c1258f7131461c7a0e3c5fb0455001e0e3806706ee12540038dd686ef06c46ec81470292372415b800f19be092c7b883ef120208ae2f983751bc1001e0d88dd9001e337c03791b9314606c46ec81470292372415b800f19be092c7b893731bc20dd416a85f31b9623c43c891a50ffe1ccc1f580072589071e0a381491b920adc7b881c71bc2127448041c7836237640a381491b920adc0078cdf04963dc41ba85f3082e47546eb86551b9623c48d28733285601e20d8c3e5028e05246e482b7001e337c1258f7100de63148ce8411091e378438f85ed0362372c04d82d501de019c6e0822b1146071a115c1cb1ba2073497a8ddc838f017497341b1829237240f8848f001e337c20881470292372415b824b04661e448d28733258a001c9ae4149801e337c0a38f7102920acc16c8de105a2372c0e38dd90362375424980931d86373a0d8c1b10456183431e422b8362051c0e38dd9001e337c6ef8257085229020d8c14905b237840a381c71bb20b446e5809305ae374415983770806124c7b8800f19be06c41154377801e337c0a3814905660b446e581c71bb2024c12b8ddf078e0ddc6ea43c7801e337c30683f72f6237721bbc00f038e0cee1f2843a838f052416c8de1028e003c66f81c70676095c6ef8dcf086237546ed8dd3242218d219dc2d11b960b5c6e884031ee2003c66f833b078e1ccc1bb8078878f024c7b8800f19be0174c7b8dc486770b646f082d71ba2003c66f849d1baa10c46ef8dd326fe1cec3dc90eb1b8908e601e825100ee1cec3dc9910838f051c0e38ddf001e337c12b8dd308462902118d37f1ba5071e61781c71baa18349a983c7271a59a20e3c00f19be071c0a482d91bc2051c31a8dce8457636492341c782920b646f0800f19be374c9088dda829301a40a38f71001e337c02e806f029237648dc8dd7012a08ac6ea81c7092a0f0412b825106ea371c6e78de1289e0c7419082bb0bda37446e081cb0e5508ae0a48dd900d201bc25180ef005a49a46ef860d08624d4a0e3c1491bb201a40a3800f19be01bc0e38ddd094a03bc93483751bc208ac20188a71b8e539ca27422b801e337cc5188d2838f003c66f98a3092a02540a48dd900d2051c7b8800f19be071c1ba8de105765ecc39292470bda00f4a278dc6838f051c0078cdf00de49a407784a71bc217bc15d8a3f23a90526034814705ba01bc0a48ddf24d203bc3d9800f19be377c214814704ae071c6ea83f91481071e0a389fd0d0237820a4c147001e337c0a48dd5091e08ac2f6860b1bc20aec11881c704a2371c4218676838f003c66f98ef038d08c60078cdf0e66467cc69422b829237540a382dd001e337c037944f1b8e00f412881c70e761ee4c7682432fa653120a4c60d2832183403784b12989051e0078cdf1b9a051c6ef833b047237640a48dc905961834a094149847237646e6833b00d601bc2098149092612346f08dd7059e0274077414988ea08ac6e582bd0126003c66f82391bb208c46e6814900ba12048e444759b9e373498d932a882708ac6e581f1057a003c66f8dcf047237641188dcd06760174076848b095e12c46ee8de108265dbc0e68dc08827024c8f887a30e9508ae0078cdf0456091c3db422b847237641188dcd067601ac0a4806f1b9e11d49378413091612bc25484b11b8e37746eb8de103da0254a7b82c52306181c11544759b9e08e46ec82311b9a0cec0358149028e377c0078cdf00ba01bc6e58093057a23c48ef91830b0a11d4077848b095e47c46ee8607aede537c6e04475813a11d447345859b96024c118800f19be017416782cd1bc23744995934888eb1814304866088271e2c6e642399b9a01bc0a38ddf0676128c2098dc9047201ac9378dcb03e20dd46f0814905e209f47b187892396282a209c2cb0c1a531211cc1471bbe0cec251843106ea3784037806b24de372c91f943308ba052411c84751bae374c24c83bd08961204404433b8292051c6ea833b08260dd46f085850c0e135491f861b08ba12740078cdf047211d46eb8dd30816112c93883e88c370eec6e946079ba60eec0078cdf1ba600fc6ed8403093a0fa43ff873d238516166ea800f19be374c2058dd5028e104c6e983bb06ea378424e8149001e337c02e83e9238a4d5417b8dd11b8a0b2407d89a0897f003cc524413867637540a4806f1bb2104c6eb85851b96026c93792611b9212fc0338dc1001e337c9b591c10586186a2c2cdd50292003c66f8dd90826375c92687fd230616147b18dc88b0b0984209833b028e377c037860728761982209cdd51bb2123c0078cdf082208c419d814900ba104c25f8dcb05ee0b346e8932b314e63d225fc06f122e49ba209c33b00de02749308dc91baa05242098de13262123c0078cdf046201746e783a91ba24cacc7a8481a3be3d8a209c48f001e337c118805d058a12fc1238dc71b9e0ea46e28dd103821e2c6e598f523be439219dcdd501da0bdc92b848b0292051c0078cdf067637246e280fb0b0a37642098de1096612b42408ddd1bae471404a94430c3763ac6e84413801e) (ReplayFast.packedGroup 6 0x37140b1800701e205246e3803d002a0b0c6e882b71b9a0ea415e8dcb0256001403782f105264abc6e1835729f645d20a4c0150586374415b8dcd07520af40a48dca825700540078cdf0256372415b82c3057a091c6e68dd11b96371c6e783a9029104ae6e28015000e034c0078cdf00de63446e882b9324e4b5c6e640799b9a005415c8dd1056e642200ac015019a00346e0800701e2003c66f80791b9204ac6e281631ba6643cba7412b801a3704003800f19be37640888dc5110a373203cc0cd001a370400380f1001e337c03c8dc7025637640888dc51b9a058ca81974c825704ac6ea800f19be12442498ddd1bc2184cbd8407980f200340078cdf285605f44d5412b801a3704007848f093a126c6ec8de10536377203cc1f7000e03640078cdf048601e46e682571bbe53943058d3d1ba901e600380d900de04444418dd91bc2123c3098dd4802b01e46e498d1002901e6006800f19be50ac03c800d1b82001c078800f19be37140df878e80f300346e0800701e2003c66f805d049637340888dd91b8a058c0df8079109a1ccc0958003281101e60068dc11b8a06fc0078cdf02c601e2095c00701e2003c1e28cde802b374400a8dc91ba604ac0058001001a37040e5800701e2003c66f81891b9a04446ec8dc5083a058c8d341898256002c0068dc1001e337c6e2839d232104ae0068dc10396001c07880d9001e337c02e884d23921ccc3bc91c5031204ac6e68dd304564dfc1288ddf1b8e5394a278dd50bda4b320c4c00d1b82072c003800f19be37640888dc51b9a0e748ec412b801e0aac66f4015801a37046e881cb000e03c40078cdf00ba0054a9e824b1b9a04446ec8079109a1ccc0fa4079800e04446ec800d1b8203c40078cdf0016476c8958dd30e725d3a00ac00f326a337a006c00f19be3714006816f1bb50036c6a8dc9036201e4003800d1b8a03c40078cdf00ba00541238dc71b9e0c7c6e881c1058621340498dcb287206241cd812a8363001cc5e800c831363546e4800f19be00541238dc7001a052614882f0802b63546e4815500f24694003800d1b8a04446ec80f1001e337c02e8015115249dc39b8dcb317237440e082c3269221346f0848d1f05051e2d88588825763546e480790fa6371419f83791ba20704bbb40798e66001c0068dc502223764078800f19be376c0b781f4802b001c0068dc502223764078800f19be376c213816f00f100366ed800f19be4be40078cdf1b9a63546e4922f0efa00346ea851d1bba376c6e6800f19be001c0788dc502de070c2d781e91b9e0e74ba5400d9b9a63546e482b7001e337c125800d0e66467c8d284bf0256071c11a801507d504ae0068733233e12fc6e698d51b920adc0078cdf049646946ec848f07ce0054119400d801e337c6e698d51b92092c00380f11bb610549854007800e3754006812b095e28fc6ee412b831237640038dd500d6003c66f8147029237241258f7100de08c46e8941b1b9604ac2f688f1234a1ccc6ed978325d104ae0c48dd9000e37540078cdf028e05246e4824b1ee206c46ed942b084e04ac03c41b1831237640d880071baa05246e48147001e337c28e8ddb1bba109c2d6922f102a434a118c00d000e0ddc6ea400d831237640d881470292372415b800f19be092c7b88dd3007e107411592470e660034969422b807e1074c6e41898362001c6ea806b028e05246e482b7001e337c7b8805d00de128c0c4837524d203bc16a8dcb012608ac8e48737046108ae0c480071baa01ac251806f06ea49a407782db078d06260038dd5094601ac0078cdf028e05246e4824b00de0fbc1e3941b1b96062491d880883130ba40038dd5094606242f68401077208ac6eb81b124f2112a0c4c22b1bae001c6ea84a300de01ac17483ef078e506c6e581491b9207c40d88147056e003c66f824b000a23c43c491cb100e09a419f84d508ba11342a0818923610fbe0a381491b920adc7b8822b1bae02540078cdf0362092c88a97ec878f37441bbc1cb039e62fa174c22b1bae02546f080071baa128c0d881470292372415b800f19be092c7b8806f080610c491797ed1bbe1ed443285f1258e0ba433d83711ba108ae6f081b1000e37540a381491b920adc0078cdf04963dc41158dd106ee4f5c20184311bbe46bc9ac851d039e37721bbc0071baa17b41fd8149000e37540a38de1045637440d88dc9056e003c66f824b1ee264546e0851d1bb637740e783771bbe10ac9ac4377845637440038dd50362051c7b881491b920adcc8a8dc10a360f0c2518c2f22520c6c6e7422b800e375425181b100d6003c66f814702923724125806f28364b1c6e58ddf08624f5c2f688f11ba6469401f873329d64b120d8c0071baa01ac0a381491b920adc0078cdf04963dc4037848b036246bca158dd12836372c1158dd906ee0f1c6f084991ba6375c01f93d700e610c43998ddf234a17c4478422b845637740a381491b920adc7b8800f19be092c0d891af1ba2001c6ea806b092612346f08dd7013a4c5a1e3c06f000e375403583771bc212646eb91b90916051c0a48dc9056e3dc40078cdf049606c48d78dd128363e4a1bbc22b1bba051c0a48dc9056e3dc40078cdf049606c48d78dd1000e375403591b3262d08ae0a381491b920adc7b8800f19be092c0d891af1ba2001c6ea806b00de)))) (q (q (ReplayFast.packedGroup 6 0x1ac48fd437f86fe345a402c2190b911fd62d094b68fb316843ddc4eb27791d1e02283df2f7e028a2e4c6b710de1b7c42b87c70b91180e333821d10a61efc2e4c9ef0bc90ede2e6868f2932196a1a9c2310d524e2a134c539276108de35b96828227159c35b9572817b41c47f68245205d016e11b86e9017a0b6c0ed870510ca220c04c805b0226356c2434113898a540202dc11325ea08dc35386e10d761ba435280bd10860b6c0ed870510ca220c02d83690372048404c84b304d20fec6ad91e9262a06641a983a92e921e9c9fc916f003e05021a9c3b7063e148a089d2f5046e1a8c35386e10d721ba405e884310ca016c1b481b905b6076c3828883013212cc1348d5b23d2134498a819906a60edc089833527a90d4e0ed83a92e92190c3d38eff0c3109a637086bb0dd21a94090870503b60b6c259858d22ea0d5c98a94db08b6562ca808523022205dc1db4267ad222dbc1eb8b96846f0b6c0ed870510ca220c02d8369037204841bc970d017a210c04c823725ea1724b2b832506460c5cbd497150276013c02b82691b1a26aa11bc2db03b61c14432888300b60de42a792f50c12180c1928522817b1c1442798210e0a219402d8719228602f433682370cc6187c1b686711326224c48989333026263211bc0d506d22194259858127c20d4c38a92f52d5a19ac26a85ca817b1c1416d84b300d601a497d405b85b6076c382886511060e641b281950372099c00c806700d654a40a0886505b61c140ed839906ca220c0cc8f6b037212cc133982125ea17b4033806b2a5203542d58357067e0db40ad97552a7e4a0430f927f00b6441c98a8489111d016e02d806b00d2019c0328019004e19c4323866d045208dc05e87d90f761d1c48888e31126244a3ddc0f501e634ba05ec0bd0fe908de11b80bd0f763d8c15e81f126b51eee70088ed1bc902f605f80bd19c234e470f8e151c6a37a4673978b048e5d4211bc7d9046e03d467080f31a61099e13392f4850b5b6c22d426790861c140ed82db07320c1445f86e90b921abc28b870510ca0b6c0ed888301320e640cc819506ae0d940dc8f6b108622fc18286e92806234c33597a50dc603c42d5833f0a32138c2e592850222133c4738035006e015c142860b063a09a44ea83af1ada33a41338d46850b17b43dd4237850a08da3face0311da379a3ddc873046e0a143a387bb037e20146b987f502ca4b923ddc71f0f763da2402c1bf02c640ac91b8ffa8e8f3ee46a18fbb1e923edc0b79336850b099c14292b50fea0a0470c903f1e96344c99b8fc2850b35047d38fab1f5e3d1c0b1933684cf0a140f780a10e8e099a11bc80501421d0c39f91df0f3608dc95a8ed304cd08de76a8d11046e3b7a439c8f111da37946f18de910e6379a478c71f0f763822476c1bf11d21d840a548e982c6059467848e7847e5084a7f48d38dd21b8c09d9755006a382cb7e85cb047e145c26786430c3122fe16d81db0e0a2194441839903323dac259836503720d5c18280990ba6511c32f888f098a1222453c48f26e9228e0df81e4911f0f24a6d845b252a562a441c1b52fb2262a432c5730af23daa421c70503b60b6c25993172836026498e97d9291215cc8f4484182d64bb2415c16b25bd206617e8f94902f148428f81572861202624c99208fa7366c2318d988f771eec3e98a48900b027cc4a8ed505123baa3fac09f2a9e35aa3ecc039008601146a447d394721eec1ea8a3c8f7728dc51c47b78e3253023d9c3350765175614885d48f6314f4414882b233e1df41f380cd018207923d7c49b0b5e0f9cc24853c8f47442421d87918942116a2c3c4970b5e161a3c7c45f08ca493a3c6c4212f0a4774784478b82d64bb48c492de8f1304643ac476f836a014c0d947678e4e1a542f1474f824a560a3a5c5950b8a128c29246278cda5652311c5610b06514c2a3407980f2188c31686268c47188c60045938b265bfa395c66b2a4d104e10c841306291c9629593988e3f1c7c3928d31048e3d6a392c251048a34b238fcf4b1a56092c7a3467b86ae153a33bc051011118d63d785e48c3719b41398363055d181e42987bf297a17922f9c21905fa47422c4c6b7220116162c2858930b217cc2d895108be73ec41278d528b135c4c12a82491aca16c46b045858b0a3d647fc85b11fe516162c28589048e3d942d8903a8b1334fc2d88dbc8b0b543481a44bfab5e249c1bc812728b20cca240c151060a55ba23ac3db116d113634a90f288971b94244441786d606ca209d48b0bcd0ff636581710ede21fa1fcc4ed07fa148a1fbc6e70de654121f7c05700a206021e3d4cd17b904ae0958e3b1c3a09fc71843c58992445a1bbcba10cca2f8a1bac1d522e90ba6182940e855759bc32d429b8e320da41d9429392d610746d342699a2a3b2211ac11d25b508ce33682730cbd08c622a933284572b0c5df8bc683eb1b5c35a96be838f19bcb7541b18d560caa0c4c1010f6105261b483b4825704ac82082851f9d04ae14482811f79033e372971e8107040c9a040799df650d45c5406f8d1612b432f400f812e0d94007401582120a54a1e400f816658ba006c451000f19ac9be400580f200146e4992b000e04446ec80051b9204ac0068dc1001e337c6e28163002a033c06580f1058e4d5c6f080730e66020c92e40059b9e00346e0800f19be) (q (ReplayFast.packedGroup 6 0x19fc30e4ebf84a2358a73dc30527810dfe1b0837e9bcb37946db9767219139b632c865f05aa5f5a6f2cf051bca36a26d3cda706221a6434f93d09cc31b74a744c4f916615fc3788488943f013c04346119546287a1fbc15502fd04ae11f812b0c22130462783f71ca71b4c75e8cb8989f313c194812b02fd313e308812b047e055419686a702fe0fde02790c701a6021a0cec7190b8d04ae627831d02f205ec0ad83350672067461d8613089e13049008ebd054e04ac8ea93c90a2e3984a068e52833b313c0ce807b1876184c73686f10de64df4254918b005a12241fb90ec9cdb313c61d817b1e1a3c02730c005011e39847508ebf1cda39ec24f82c701ea46da786c6130dde4df4459918a9e0330ec0bd81b89d7b3af4b5b8b830c6629a275ecb8b2fc629c2729ce531f1e4e0c7804e619e1a3e7c73093831d79462e2548fb29c632fdcabb8bc4989f313c18c990c989f30ec623c17b0dda1bac0dc419d987605e40bd8613089e1304032808701a6036406b80db021e043462784ef063a1484b7a8335067238c4097990d0dd21b84375950105621c2424485a91ab60674bc38c47008e32fc66b8c73231632a2627c08701a6019411f8034988f311c6278005189a5fc462151d986d60ac28ebc40930c9433686090cd080a43628eacf0b1f3a397c9c18ebaa38f1d049b3517da2fa052a6fcc08f012a37e22a6c54d09560f228e1c2e920d645d28e0cab305c22d5a8dfc36306b146ce291953f0d5a469a8d8c2e1156146be049808f012a38a2289c4e90a2546a62b583db303d46761dd919ca34f59a4b9e519d80c612748e3519389fe1eba1f1c4ff00920f8a1c4c7110711463e35784f389e6463a8c8c75109da55e28c7c4f1006946362958a54878b19bc1e2518b873a46265a896b316a945feb9c8522a2fb1274c9e5163a68603b481d4f699ed224ca8a6c233095a4e7a89fc055044d44de5998b51232a300a896c6652735347e0f882bd04c93426c008d1f037e342288ac66d0bb609c432d510d8df2266a87dc36304e64ada879c4f3025d130621a98fd0c1a00cc26080d9048535f604d8d7ca1db035c07584d89ff7173c10c8ffaa1d744fcb2993bca1cb1aec99150d386c20d62863c065009e6052542c21d29092896ae18a25042a0864542464b8d52192c2ad50ad8926492a838cbd90a5a2fea820d041035d01ce01d80fb02d201ca837c2f120b14106a7d819ea07f024c15a91c8a077044426c46358cce0b8410a8634a05f15ac1ed95a708e940b63338665152d290e5648b131712290c815c2192a361894b014ffb8c4a179a7fcc2710bb608227f6c7bf0b713ef62948e789f7709841a54fb7a29a4eda704ce0908013a8e3588ea29f63199458e4fab8a5651fa7d4c67f26f93e66b7a80350bb6511a7b8c36f1ee116e642387e103c216e48af4f959fae416c12290168b73591c2dc4f93895a116a7c8c5950b8d3e0e731816b19eb059467a4f7585b60e627b8c3a123fe47ca7b5c63b1aad3da6341937c9eb74bac3be4f47a2120f242914f1b8a465ce416b8f889df7037cb7a91a931253bbe07994769dd7100c03b4ee5821e637a76fc3a10fc21f8c3df887927593b56a89947e9da7163427585209d9f4384a1f4ec98d56238a761cbd70ace2fe2760cf211e223c6c76088851a4138d65fb852d17a938c6376990d06652d0e5a18bce9c3f0b0c15f8ffc9c33082ca844e098b4a508a698c1bd1a6126362e9898c96bb19945ae426983c209a225fc309097d1e3601f878c9c0306fc9144de98ace57426f2c40f30cd378e31798189bc306fc8ec4ddf89265a5a6eec3692ab9365e2bc8d969bb7117cc914dd9822228e26ebc71927c516fe2478f9888f716fc23d4dd582224ca26e9c09724c5175e2e9980284eb175c13a4dd181e65f126e7c4a127b500b6034978c804700b40114dcd8e2a55626e5c08f2941067e0e8819e9173101445c4dc989565c726e3c3652c5d371625992389b871b5c9c94dc18786576a6d3c6b52b4136960ff954090e31afc4384d978dce2b5a6c6c6652ce935ce33395169adb199c8c947ab8cce1eaa0afc16102bd008e00d80229ad715dca514d658ae65bba6a9c56328c5351e18395fc815302a4aa64d3d8446089c0fc97f89a73015c8b14d3181ea0792697c32726bd1a260bd86889a5b15dc2e586e308fd345614097de9a23074ca0d43a7874e0eb437a479d82ca1e724b5c40931110a4e149896b082a547a149c2931a22108420c8da49a2342b42138d9685270a4c8574cf1a94e423a673c437274922362b483db0a564f323c7c88d2b9e20e43c7854484d35c148ff8268874b069c1d24ce18cde43ea3d9c3690f65337ea2c8358985f438c42a9156978f078429693f4977f1ad4a2e429b8e3215e41b493e905352df6337936096cb04c4b444b5fae520ac25aec56b2b992d6e358952c958714bcb214a3f872a1c22149c293218d28f631b86d2947707f49c44a39894e136251bc245226d27f65ae8457307e03ba4d0c211042a2bca4c6c67f26fa198433687a693171acc35a8b6a929f1ae47d986ae9267197c32c891385aa1a2a488c09323c924065be907e91e309e410448edab764f9a473c70f2d01238e196832f05ae5f82469cf5d1dc6058c6ac48bf9ffa0d0c806488f8d9a1bd2441c5cf08e921ce35a93b290cb0de418293c29087) (ReplayFast.packedGroup 6 0x1314071844508fd0c8e33f8b8681cb17b40728a42840b0bf456440e58ac60a848fc4079813e06ba035c06b00f2039435c98070ba6153c0ea940f0d5d01ae10286a500f21c3c1a08323300e19fc7d4886d088e01ac336979322810c8e072807980f2190c191434396ba55c2191d7c90bae44244c6407996c201e4427832316ce2dc45b686bf0aca13321a0c3c90a9a4cc2191c56b00f2213c4c58b8307b60a84c1a8b86840b081437783410686174c7d4910906450d0e0728341840a1bac37286ef0682174c33f8fa90e124424c08434196c201e4102884f06822db45b886bf0abe13321a0c07906822e2c5c386bf111a15e45bd4341909e01e42af8340840b081488483432c66116c1e580e506471ae4357867f0c3a0c8c61a434396c2081488483430c865f221a1c20516ee01e442782a10aca229c1a1863900f2213c4c582a109be2c445c58b871706099c35f85cf1e7641341a291848687159403c884f0542195c453863900f2213c4c582a109be2e2c5c38b8304ce173c35f8cc7230a0bec3574205840a0d0c22380e4868708145b0844706862dda223c5d30cfe19821a1c565109e262c15080790c722e0c45386f70542137c1ed904d069e3cec85b8447114a0d0c1a290a90e0a198486285cd0bb20b048c29707216617e433e97c6914b2c4c58786bf111a165c585434185422e144528b80840b08141a086b90e1e30d4a2a86870c9243f413d434196c208145bb834110db19fcb128fa886831594427898b054201e431c886d0682229e5b88b6d114b1afc421434189be0f6c85483411e7519f6aeb867c86830a845888b8b170e0d0435f85cf230921b603c884f05422dac5c28b810d7e1c9499c8b78899b0a84421420585a60814374866d2fad0d3e86190b70a863cea102c2d3069e09ecbc382050e0a19fcb1086b909990d3e138886d0d721c3c1a786f490db21b435186590e0a19fc266c0790c72333c6328cdb198e150c5ba84cd16cd21b61b6826121fa1c445c88b6113160a84563884f110e474c9798b0d160e2c245858dc31625213e3328b828fa709ccaf882328e5f5c4490c423184620d5c9c543ab896646f2118c66b08aa08c432e85d325e90a8636a8b8d075658ec15045bd96e22d8c5c244f3803213ccbcf803487631abc1d6c019239d0eae36b8b76866304cc2968fed06210a8636c8b1084431cbc2de40e780324acc9dc826f09e5039631e8f1481c71b5c87c40d5803219b487d8273046619743559135060502f6088926080d7174c33697430cc101a63e98cea803300640348917066e320a034c8a5003300644754067a122405c2fd90a480cb04cca4840258b02375a00cc01900ca0cd448b4019918224ac462802500ce54ac00c855f12fa259c29681332b5a251c76a8974804b2314bb1884f0049019e48b806900ce358a032c8c5003215cc48b80e701c6541c2d48f8e803354ac00c4027848a3062012c06b00ce56aa00cc8c5122e0064bbf94248033245c1b488c501ce009400c81410372009ca089821284a1c4c37a4027922e0da400c8025028206e4462967301c601ac033802700ca0a5c493952122e9019648b83690372038c035806900ce019401280bd01aa355c463871f0292187c1b6838506f245d427585270b023994733815d02d2343206ac91700d2019c15086f50d4e485c77040bd922e01a403380bd07620eb419840bd922e1c4c37180e701c601ac034806700ca3c344c9871f07560ccc35686ab060a503c29385411ab624cc2f6944b1a9a02f477390051abe04144534027922e0da400c8025028259cc07280d500d601a4033802705e6088449588c72eb6061c48b836d06f222bc484886c918f01a40328d0f118e33ec1228cfc918f091c1288e8a918b245c77483351182245c77483350af223144638131004e006411080e501aa0bcc68948c7804e006411080e501aa0bcc012952b028224ac4848d0e918b245c774833500d601a403380652aa619b489886a70d46552c199836d07520e1438f8d570c76400c46290e7118d400e034806700ca399c8018c5904963042801c16302ba303a732c8c5112a231a689c06900ca1c7c0338d131dba34141228e649dd3245c38c8ee11dd20d9c2bc8f838cda1bd2774c0e501aa01a40328019004e0bcc11090de9dc301a403386a7065d358e18283790665343e03480651cfa33e41258e7e93333a2c67e82471cfd264e035806900ca364c8018d7b048a352a48bd5531ac623ac03289931aa2266448b8d809327264c475824b122e3b824c9cd631dd2264a686cd0f048a34326b1c99300ce019401391ff27123e0c6b151ff922e264c475806900ce019438f8d1302de059476e82451a1d3b864c988eb00d23b840b38fcb048e4022770c06900ce3b5c1238ee09327264c46051fb86ca551a8eec36d2ee53dae8d28733258917462b385d09e0b150422d4d6380ce01947318d0b02c233da4c9c99311d52666034806504a209146b14993804e00648ee822713260ce407280d500d2019417b8f6a932747748fd833900d601a44c98f050ba6439c4cc51fb80d2019c1b683330d5a48c28f8c36d2c7d47ae36b9746a3cb173c20951e186d602dc33782b0911b199444651238cca173c89151dd80d601a403391db9f12148a7c7c06b00d2019c7c485269e1b01a403290de9e0b01ac0348f018ba6))) (q (ReplayFast.packedGroup 6 0xaa28a2c56322890be614e82f897eb13ac2c695b297771c646b548cb856e232a0cdc19b17761564356971a9777066c2ad4b23abb22e542b28bba96332c8c2b58b1897a72f4c2958bf495bb570456e49f3b13627ca67fc4e32d41224667f8890965b2cb42b48b188a071a5c28150f3a8b243ca8c8c1290659463e02a918d80ae06e28c2c51906652db61088a9c803304c400c414f829e04dc5b651438af21c648a145078dc6141a8bed8292d262f128a2c56b174144d68c68a62a2672fcc2958bd0a1fb047c19950f9928e45ba879c24305960aa2873c6bf180d43161659364a187298c2b38a54a16f036407684d69c6314d471850a983b616a2155d4590555429636c8b28a10b04dcb784f7583a63dd25c0c397170127ce4f9852b13cd4136332977499bf0c1466f963ea00b5164a2782a8a00713acc1f4fedaf0e19727ccc17f0306013cac64f8f82fe060c09d80869eab035c06d85a89e1b1aec27286ae872b0e540774ef587160e340774ee986560cbc1c5933e8d930aa489f82ac8c6718cc3168a6c8a0f1bbc2e544db8d7a15842c184da84d31b0c51182690c5e1b242838ee7a7be2952283c2690c5e187c36486c31d7a3c3453986bd1dea26ac299850727d91b2636182690c5e3af4531961b14aa4fb42b3852b07f649a430f8ee929b226ac09881552a7e3b9c30c438987121672283c1330d9255aca4988770bbe1a7c2834f3ba8ea12cc62f4ee1866a3462134c6c314461b0c75e826907f63bec5f18ee10af23cec9a78bca9e7727ec2b1964d15e53c361fd93390b2e55d429283290c313bee2c695b69deb3af4770c15524d2187c3a883fb0d52560430c85990b2a090407784c70102593a2cec7110b3a3b7626385ca82e3050c0b84bdfa3de4fcc903458f866a0a6a2aac58f08ae1552134c26917dd2db60cb90f284d31b0c5798ebd2fce17b41fd961b179614ac1348b5116da3b744fd4b6d86d2100c0ad81552b020cd45ef8ef5212216047be8c03037e45f440e426987f6187c5b689fb04d25f246014b6d87f649a430f850f02aa2f2c3a8953f0ace53643528619026208fc7708b6c9dd3159cae4426983c209a49d88b3310fe220442587e7279e457c5f1836d23f52f7e1c28bde9dcf08fc5b18ee180fe05f276ec5672c993b1e1c180ee9d170fecbfd4e6786c65d72584c4ed161139961b683b69c174a6c5204dc782ba587a6e1c56309be51e48b04d83ae5a1bfa6bec57515ad358e22c86589abf0dac69cc0b70afe06d2032c53300c934ae38c81489a2709841db4d118ad62d6a14dd4890536375a012c02511290d162bf83448cc319845c146838d021a0c0774d0f8d02538c254937c9a1b1acca384cfd83c230ba675c6672b71333e35d97648b3b16742e34bdf866a345a5c4c191131916962d280ee970f3b745c38f5502ce3b1a5c3cedd1a552e165c28b8708c6117c71f4b87a10a11ac720406980d2552422f846b19d92e16721909508ce421a5c0c59d0e152de62e995ee87130e541c4434188aa0d02035c06b09c653c403541f386d607ca5bad2a30551144e75e8cd6803300642894b71803235f25b6c01923652dae00c918e96cf00648d34b63803246425acc0191f312c4e00c8d38961f006477d49fd803227f2586c0191a210a6e00c829a8e9f00643a74b0b8032382a584c0192d49205e00c8816801f00640074b07803246e2181c01906052b2600c976a89f3006427c4a8580325bf2521c0191b05273600c973293270064b1b498d80325d221c3c019070d262e00c8dc692fb006494b497580325c521bdc01906f5259e00c8bde898b0064262494780325bd2495c0192d9d245e00c9586861b00641864909803249ba475c0192835231e00c942e918b00648a248c180324c5a453c019263121c600c928681df006407744c78032131a01ac019006913a600c84e880d701ac5b7484f86c6213a33ec57727e101ae438870f0d7201ac15088a72f2e2d645c1867d158e1b3c30f88051481229e03588a710e122de1c796130c9230d2457c3db1399229e387959e90e32e2c5c1887100d658ec1b28b7b16ee2b1c6e1884f0cc122961d6939e90e3533c035484f84e6584a33ec66516c119863338a9080d72dbc330806b162219f438786b921fe2e0c5bd8a910cce159c1508a85158d01ae33e870f00d60a845b78b61109e519c5bd968113aa044c563486d8cde44ca33ec06b0fb219f2386c39f04c20b74a59467d96de2e0c150866116b22d845c582672aee213ca2d86912bed1986a33806a8c731684a3a45f98cde56522f0c56b07b622343478691293e22da266cb5d29e90d0e2998342888f546ca4590e2868b0dac05b936d036e1114ab640e586d215fcbd0406b96de0394387968d01ca01ac1918b770ac62e0c5488ac70cce087415085c8868319ac7d443238e1e1ae487f4205ad022752072c0e516dd07ce33780b7055d03965bb806b17062c440728ebd1716199c548866b040a2e1c7d4867f303611441368ac705fa0c8cabb86cb2a4a21dc2f081f2864700644ac94050b3a5b3a102c4df158e1afc17e91d10bc221c2072cebd0ac6137c4c5806b17062c4433582a10dbe1f4407283231712174c7d4867f0cb6111413080e30b021c341b68205068d0c8e2b184df13160a8419183412aee53221a0c0190cd61c442bb93870e121c1c1ca83970b02) (q (ReplayFast.packedGroup 6 0x55c47140598162016298bd31721e51b16338976c8a071ac428188770d8a1a349ce4503903e140a9aec36f166d364e182963e9abb364c6ae8d4aa6b708fc1994ec98d523b229acc87721cf1b1c8f990e6a6af15f409f81b8a6ab15f41b483a92fb206e409c91c290cb0cd443253498a360cca9a0c3352e1d4ce611e923c97272e4c19653378e320e1479d8b8109f14cc62b48b5aa65b298c2b48a4aa6534ca457291eb15a127f68018ddd0ae60dac93089fd131a09b4154532ba9862b7a994ca810cd22b42993c10d05614c8e56f947f15c94c7637982b0a63707540775319954a14d454845038a06218a4fcc52b13f14c5ea2c823d16e94c3e05580b10d06358a5b9ca030a662f5a4ecd4592cbd14ee29d8b730a662762985c52f114119e633c8768a60714cc2664a138d7a1b548f9884310ee284caee86651419284e5098669149140261279008a5cf584c1c780cf25ce4a7cb1151b1954a159c54e4a659422159c5074a57a36229c24d6ca65135a14b452b52fd922e122292bd0af177e495cb53529fadce4a7c19952fb81a6037c17b948e8413082435746418c76110c3204d4d9a9a3c7a97cc09b012e034c06f947284130824274440f8c7e103c03552f5872e0e52975d2ab22760ab2974d0b7268547368e68d1ea5cf033c0d783570e111906320806b075e4d4c212806a9abb364c6ae82451af546c68d88b54a5c71144077428b85165a644fb52db8d0e1a1407742f980aa0be24e1c53913854ad695a8a68938b14cc4e252d7976619945fe52d3842a49f2963c4550ae24e2c2ac86a90e061caa960c665172d448e1ed9122a56b199452552b3942a19a452552afa4b263e28aad0391fee4554122932f20f14a5e94b8ab09b6319fc3368d62977f36c45f74b998a5a2efa2decb990b794ab635992c0a547196c32e85d908b54a7e28c831f0e154a5e3348bb4a51f4f040d0861aa03f2fbc3328ba89763491c4ea42bf857e0af480f4a9995322ec26b1cebf01360eb46b18034a50f1a3c93e5271896624ca92bcdb10cce14ac54e51d79666199c5455179965e159c59250cdacba2f742b18bc4951f2a3c3338b50a193199436f4bb1976219a45564beb8daa1b5c5f550b38b2603ba857d257156122be4e788af13a536c63338aa48c8b176c3224bf19b62171a533ca67090d19161d6864501363afa2adcbd50ac62f9a278c1990ae613c422c855a975f2ebc6004bcd8d1e45e2322c3ad0ca6191406f9270972b60c4c178bf0881f103caf98bcd217a1034859440f881e4332549cb950cca199c549440fa3ae42e420790ae979b106420390c887e30f0c1f88932975f19945da4b9997322ebc5e64b95953619a45ca52818cd64ccc13d8658975f0f541ec8bae97330f5c1ec8b98a22f13243359116a4ff278433289faa4fb1accacc527397ae14ac5fc52718bb23afc893868aa4df114c999526d895619724fcc53313f1498eb9a81b4a0e31e448848438940b41c45024e359c6a2802930c45726dd2efe36b8bbea4bb1b94bec4b358db22cd2816d02d155219a45d65253a4a626d292bc6671801494e33389faa49f41d481a82451fe549369af8522a493146c1974f8d8cd648f26d8c4a509a93676123903099e3150c6d84425a4923674215841f084a366a1d7d701075e3e346784b09aace2c2401a524b8ba6511a67dccf9048a33ea924cd9d2492108420c8db6a493368421390bc9bdb298c25b8a4a91d337b44748e0e9b3b3674924841b083a36ea924cdb308464362923c9f5096e2782921c575226148fe80b81671dc535a684e908b08d639223dac7b51aba17bc6b4523d80de196a13dc2d504f53ebe75f910b00de17648934ebf8cb6197404e83ac9b573e746dd81631e15367686090b90852367246ccdab11b235441258fca9b57402475f8fae8f6b17c46d542e581fa0adc17287b50e6e477ca5f4de5807600e4002489191223792678c3af2aa922b667888ad2a6a3622753cea71b1210346c34ea7882a3a9a91dc10f011548e625b8bb4915b22b42028d8490df1e4c12f469b8d6a21bc42b83d90bc61a6ca2d48c7aaee231a91bc1551da5231e4638b6ea28b4514b5a52358cca2d6a3b3c6c710ee21e44298766a463026c04b946ea45f1a6c2844345a8fe04c41a2522d8136025c1574bdb9876356255cc56910850e4e1c994810ac62f6a53eca7b0ace29f255bcab70ace2ae2915c36b016e4882914c057243929dea7693d5037128261258f6e9197092c46545a79412286c10a8a768b4b169c2d24dc78206371a908c0f32421489635b976081cf529407345e18a56178245bc6f1116d34560798d14889b1a3422641478922051a718c1031c612f0e0818bc28fa70d8c3e9464b8dde192a5c0c711170137e60488df8a443159c9d44a37856e28da3b3c6b30ecd486e36a92b08c5f1234c3e45f38c5e17ca392c5670e4942b615d90ac9593025c5645211808a4cda8ffc1c92f4527f627589fc889b1b6c22645878386161a3c4c16d0f1147e608098f68107070c04141478386051a173c24705cd473e214929c9c63123c9874bc383865ffa00bc095002d1d660b68758974f1b64a424b9f8cce5a124c9d62d132527b65cf8ba693b70f641eb89da8a7714bc29d89ec918f1b0c7184393a9022f0a1c8c3930722231a8dcc90906b146cea3f93cf251a354a8d3c6e30dce) (ReplayFast.packedGroup 6 0xf32368c6d109c61b9428649678d6615ac89144e789ce259c09f8514969f2bbc2b38ae0968f2d1c2b38b4e9bd3199c6f44a5d86d22972732c6d521492d9618293968bc72d942f14de9843a49f25b2c69716ca21626eecbf724722e2a6bed89d1fe1358e33593bd08aa2b2256ec6d507e9267e10e899e93d71b0c4f5875115b90fd610e83f49a2f05543a88b63047e3e221fac6b307e9344e33393dc974b1a0ca0b42f5b0560bd20a8c15107312e3e13882e8971305547c74b81821e12225b2c8251bd10f1605a83c482a3035c0a89600938b065c4e24b35b036197c34083c8965b2c3c1f98f1a96431ab45b34b198f7e1f2c5034b178afe57e2571c68300192b3e335911b0cb24ccc0568b70959349c432c4ac588a600d255cc0b70cd615fc0f991e104da4d0c24443ab95720d9452386a907552ae6335857f06ca2ae4ad88a469573066496342e98ae65b341744a9988a61764b3549f993f22b12543c4eb21d52a16265916c87eb1c9caff927c87e30fd41f84a7b827e5a3a53cca0f1625283650690fa94c31a0c5134a5d82765a3a529c5db0bb21aac335857f21a6003c32b8486948f1154b5d4a278cd6505c32c827725c50eae2bf84550e564b640cc819b0755284e5718ade9423190c66b4a0f8066557a1bdcba506f5271688a8d629387270c4e28b20940f45845b283489327082c1b683b70bc9262e503898a85470a8cb944641844600921c8c66725a502be335836304e6186c05a80af0c82025c18689932b360e4496d84510cb9281e13c899293fb199c54047d3816a5252362d52f0d8a52d2118c45504661f4c354823093bf1cac9de8671171d276e1398e6490a30f64985471da7ce3b3c428430b86161c724ecc6d51669167618289d8872b1c441ca459b8e22167406c839597024b6c38387090b360e52284c3db0a1127669cb95bf1a69274e2e98a84938345241b78d12934719943b3c3db0ecd23c613096e28ecf1ac43b3868f0d1a51c2220c6130881237e2668af2915f277c4f383d513a522364ed88ae8fbb3a8c3468699206d1c762ed88f08c83176493744e789ce45ca317c56322d515562bc81b289e71ad48d4440f82061f72176c3bd0c5d0ba69b984f2846308c496c423981fa08e2012c025301200942aa82e905da317c1678713070a1ecca3a98530b490ba6012855518be1b0c31d82cf0e260e143d9947506d20bcc92281110212043468b871d081e0ba43208ccf0c924d52174c1b9035e410437582e90a9e1c9646f83328c83562c320440f870a51d41b4830513b20ccc28e8441081d1c7631c80248aab00941c287130291136e0dc81212e1913363328ad080cb611c50a402584d20194012888d08c2586453944618cca2eda032cc03004b0194446846114ba00949988a1114950096446806508c200945978de314c511865d6871d0ad215542be806523e621dc41987bf111a13341b38b3322c22d6c098850f24fe14e43928be309b611840d98187276d1c96336936130c627f238ec02517dd155603280250d7a1b54446855514ba1c745078725148d1c7652e86bd0daa2ae436a91f310ee286491a96f314a11556266802517de2eb433691f310ee207c4c48bcb0a561c744fe8be280cb13343368d350c36377404b80b1141a0dec8a686ab075a06549e04025899a15bc4468a071426297435e84cd0b1e00945078555144e01944d14555a3e621dc6f1821914a62702012d6c30d4a19b46ee91f310f221dc36a8a19004a0bac2aa8a6094272234266866d2d863774352858f004a0bac2aa8b2314251556a4485790aaa42ca503ca0709992986358961923d6293a503d4892d861a9c3518a06948f2c5c6f18a46943315ac50c4a5d8cca284495a4a498466453422d4a198cca5782509c6bd0daa210c93f964d179528466f18b1c941f2c546f18a44940f19b46ee8d350c3645345648a0c911b2bf436193ed15a22234579961b140d283613987d33016399c2568b88911b13345798ad1111a15be35d856e911b1af42c7888c804b34ac1b68024940f2bb42f08ade911b2b7c98189bc8e3b4e4426d845f114115be3369242899b284c266856f153209a4c2396191431181e2269287108515be57e84cd942609a435e84cd0ade583c8168607141a378c94d8a870b9a57ba303c71d04d2583c30393831421181e816826923e621dc10c860702624f2238ed02d04d2583c50a91f310ee086438e86068adf133413491f310f21ac42b79328899b09a48f988770daa284c266960f111a4acc503488d84d2583c8169384899b13341348a0f23e621dc4299386899b09a48f9887710a61af453c8a7b0cca133444685330b1e26ba509cc0304d21b5435e91f310ee1efc554902d15e6210c5098a6117c22cb2509ca1304d247cc43b87bf10f21c643588b19149247ac6be8a5c942709a48f988770f7e2b3c5094b2d965a5a744f64b1984221c7418a4acfa05a2d6c591969d16322f84567856b15b5294e0998606911b22341ed86110bd5283e95986d523e621dc5098a072c1e2882503ca0d140e283c2b595e094272924529856b14254e1e4928adf07b62b429c2d61916b629ec2b58a7894c3298452493838ad2284a9bfcc891932091c615537585b60ed29b9c099013a15629b7c3692a29140e2b5852f07aa140a9b5c3652c2547f60ab84ef23f94d961088fbe91c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b845738d8d15e902a615097e92bf62a0a007c92730121954327969d0ba60cdc13c830530c2610cad7837906c2459406d82850dc21c6435794dd1ab60f24007898b015229ec4eb918f0912190c30b8ebd218a437472f8ff720f22894af54285924e0de41b086f50d76036c1b08149002a04440dc958b05090cdeb4e86e506f20d841da892704ee610c179810d0dde1bac8a192592f2e512466791650f6609e41828223004a16f419b85d30d5e0f249be837f0c1210ea1bfc44129590cdead781a504461b941bc8361076a04340d486eb060a4594767863b25ce3d54538858517ed0cc692283b4854329acbf48aaa81cb03942f98b8a8443158c5ad42058dbe574c4214151a2a64582072cac70da22dec0a889d501ca2cfc0f08205044215ec5c18959066e0dfc588820b043a2a440f9826f09cd08865b786d116f605444ea80e5167e07842968567040a0cc45c186b305424ac41108661096a4e92072c0e5040b45945b086d116f605444ea8b3f03c215a45c1866506621acc15092b082a34f645638b8314820ce410286d116f60cc44ac82a10a1e1b4c0aa83f717122dbc30f863d1f3204ec09b80d91a7e159c402890116160544304939f0cc10dfe1028b8d0da22dec19883a10f821f7c34982fd21c22c448ac85810b060dfa368c6b90e2a1b44bcb87ac8da31b443d6c9c116211b461028b8316c219942bc871506622e34150934f2f365ac4133861f228a1acc6c1868f1a190cc61b689db16222d948b28b83158e290410c8a0513aa0cc45b78133062a1f0c3d68b3f16ee2a445cf826123f606440ca91c286631b44563830524962d9441383310e2a2dea5bbc3052ee11b4650289d522ca2cfc6418b7b03c21b445b7852d1ef9281618283392785276e1028b8d06de459459f437fa5962dda19bc205171a0bf41b781e12cfe04cc5b7857d13b50cc619b8b3f14822a44108833913aa078450287e10f7e0c54098813327922dba102cac706622c441bf8b3f299e08121bfc33706fd0816387820516f61c3c1988b11071e1c242dc8b6f26d6194caf745b98ace04cc29685b917e31efc40f938286631c3c56382fd13822dec47389d51a322fc459f8b6f0ace0cc25f8cbf1158d346619b8d1897e315f44e08b7b00d62e348b28b3f03c2276eb02967c9383320c4e08337167d27069ef89c1299a2e324e0cac72eaa27545b7813322c21efc3f087bd23a60bf452087150d725c64b7192071f8e061c13082dd15220dac2bc94b3036a172c2e382a517e117ce0358269171a1af4363887717062b1c9ad8a91138217cc5b049c1970601ac5c6935b152219b413486bd0d8e21d487088771c16270458889db16c927065c182a100d628645b7866d171a27048208b3f0ade2dea705c6651c1517ce2f9820b2afe54e22f9c0b700d62e3435e8b83158e186c58885f314814e161058024a7070c4434f95d4a6e7283c524535b84d2583a9aad3f721e14d4e8d48b50a6731ab49ad529195420b8452f4a05a5222902392c6ab0e4927e64fc8a048c1f0b64bf083190c1d4cc615b824522d14ca63a191c5259a17b431d444b8dc6112a993c61f0da54c2e30f979a951b07b451b82453075286e0dc81b502425ed22d3c5a714362af41088a8ca5b34aac37286e7019e06d409090cbac365ed269fc5230a4a13ac7aa4aef855e0ac456dc2c91e052b3e37386e305e2489c48482ae95372a6cae28ada94a305940b38d3e948f145c89443af884a4d4c1d748f1a7821aac11943b78d3a23c41db419b86ca15cc3358455148e4b640cd86a50d52441c567446d8d6619a442987a910c62494236828e937f1adc86549a7937e2bbc2968ae0833b06748be49a5934a14e42998a50934b269429589a6833b16342b6819ca607146488f52e38a2e447a152c055289a5fdc1529106a58f0a44111518190ee21d441990e10d890aaea2c93390555398e246845f2301342e1aa940e9a0b29fc8cf849b2f9a0f3a67bc03f00ea60cc07d8f6088e711ccb604cf5a58e4b8c4d8415f9a0a398c67a815f02d6342a67ace6319ea33da971c2e113694b4e54e82e116894b1e17089caa53709b4157429f853e0bc2145c2e105154a468ab8a9097e315e415380ab17e149460769250a50f537422d5271a5564c9c045451189d21442937c2cd1869497e253868aa487222430e523989664a42449c269112545ce0309172a46b4ebc90782aca35329a41708aa8a32312ac2d4517383e20af44884b5f86d62d7a767d4592e120d62471c94711c600d2587c1571d9e2c3c121515d8b064574a3f45f98ae217e28add3cf22b651fa8b5d1910d5d3b7618495628aeb15d476e512382860cb288dc5810b8943ae36093e4a1a71ad435b8ade9f5f5c447d750b3944618ec7e750a586c65852826c2f11d7a190c7e750418d66413281bcbf71f1f159c5ea462389be188a56ec66715b908de10e823694b73e3c528856314b53e3e2b096a29bbb5a2c5764a7d969a159c5a24a6585c22a0250ec6110ace299410a8a1c94cb299410c8a7c842f377410b8a149bbb085410e8a2094cf299c2684a1d843a28724d7c6671429267e2e9868301de497c30e499d933e267410c89ae8b7b275c2de8ddd09a242e2767c3092e7d3a8e228989097f704fc2884bd997f6159c5ec438386d20e0c1d943cd8cd60fc41e6445397ee15a45da43cd88a6) (q (ReplayFast.packedGroup 6 0x400415d810f1ab201740858e210072023c7ae80f1098a47e4426900d037e3b8c0518467202615440cf8d1509970d5c7fe44c58222042c7108f5d0e561cd43a080d701b2034c646849d0932404480983c329b6154422e84c509964ed47aa93d71d1a145c2eb860525762c4a395c7350e8240048cc8fa28ab3204477843a598a61bd21c9c6b90e1e5e5a1a0c4550cd61cac6b18ac912661a942ac84a7074a4b0a115c781219a59541d5917921860d0411582e107263b0c5ef8ddc8fb721548714781acaa1f648664341868229f2145c365060a06648fd835f06da09841454393845609f450e86110ace2a6a1a0d0c306821e04b798ddc8683157c1b4834127c240da1a0c66b2ca908ae1a0886504561f6c1c94865acaa46c42fcc0b729290d068d89655068217e48664341868259523fac7f51ebe275a3eac1b704c24e523d6c1991cf50d063d687d51f1e0d023eac7d506811f6e36e88ac8fab1e042b386dd15be586486143418f5a46c41a0822b0faa1f645ec47d584560eac3ea8b4706d6157c1a48b4e86831eb48d887db068229f23edc7810fb60c141398864915b284cb0c8a5a90cb0dac36e81f306be082c0cc960b14250d063c086dd06822adcb0c8a2c86831eb48d887810fb61b741a08a132c16210e10587d686831eb48d888430f021f6c36e88651572082c8f6834115d52196b05820b1571210e3ed88430f022f045e4886510ee1efc456882315e122b65e086dd13f213f427d9161116a13ac0aa89ea90cb1b2cad189f916fe2f4c275982690870dac8f9836f10ee22043e587e71a720e7c16e81871f7652ca411d57f292d1f6e13490368faf55fc8b087bd23a60bf41b581f304c20d340c38d388fab2c9c2b38b308f6f09a444a47ada36243341b596550f5a066469c47adacaa0c8c3d647b38cda0dac15892c901622e3a3d6c36b0abe29f48bc87ad0ace2fe41a48aec8f5b0dac56f834917ad1e065e5856717dd1c360b48d008da3088c1788fce8c9b4fbc09891610f7a1efc8e987e10e1a4bca1a4c36f016e19343f087bf0f964584ab483488c9b481c16e8d3923c2061c70c45f38d6a369a2decbcd1a19161648b93a48a1b288c6864313862656a43e285e909d3209491744bf8f7e20cca6a44878d6e51a2242c0fb232d0dfe0998e6110450a8e151822286e74c4c3414361863e149219bc60b05b2513a198c04d2226441ca2684c918750a862a897a4825f1aa4355812e8427024c99241e79df2016a0e7d30d07da42342fd900e801f150c8ff4007801e09a4003833730860de48b2833f0c76088c012866b039e32247ec8fdd0e5242cc7ac810127021f6c3c08fdd1eb207041cd81e303ce14e47fb41cf800e0d844938279060a3b3c1bc83332b5e0cdc0079843044600943359165000e18ec15087b706c21174134892704f20c147678379067e0e6c5dc83350e52073c810900b1eca4e043eb87d50e6e1d040528e252556355c6b3807303423a420e7c269039e418c7c38245266228dc8d28e510e664aac6ca807303423a820e7c2690586084c1b981cf03823e7c7b98519048a14344d28f9c8427088c13487d70faa477c3a091692662355c1098f732556547471d42a1801e09a41b0892704f20c140038ecf04ee6184c2183790dc2330464c833105860a843eb91df22d24cc49bf92af19550a86134837919820cfc1cd8373038231d2007c007308645940078a230c760a161118c89015302a450b400f86c2249c13c8305000e3b3c432984306f24594199969d001e1b8c324866b0c9a288c38486af288e14646eb8284801f0de41b0892704f20c140038ecf066612fc4328bb9066e61848b287b70e52003c32b86af288e2d9c28d918f054206e4b478dcf09090a86bda863b1aae29c2007c361124e09e418280071d9e219419b86f50e261edc1bc83332d3a09dcc309165001e1abca238b670cb2146c150925f090a286c1bf4485a5560dfe21d85bc801f0de40038337308645945298a23269e0a12003c30506f2592c19b8927060a6184c21837906c2003c003837f0dd21b849be833104461a0c0128149002a0444242437fb086174c003800f066e249c13c8223004a19ac1118025060a618458482a18166121a003d16530125a745f5800f0ba60cdc4938279060a6184c2195af000e1b8c37087190d5e0dfc09881a1090e4a5c5d184e7050a4fb415089be89cf04fc274437f800e56bc18285d30dc2003c371937d066e249c13c986106c2064434181b9014e2d9a003c5d3066e249c8b280070c3e3af41bf94c10c9259221bfd1653086001c30f93ed05423af4201822306c20de4ad785d3066e249c1cd86bb18fa0dfc09097b5028252b460b8c67006e0c84bea8c5686ff052400a81b8854357ec150400786f2610c19b892704ee001c695926505e5001e1b0837930860cc400785d3060a61841bf866b000e29840a480ad0606526a1bfd80922ca5a742e983053086511c142400fad3a602419b892704ee0c14c30984306f20d848b2864f001e0bcc1bf86f506621aec077822315c6343c012861f1a560a121bfd5af060a174c4939861301209dcc21800f0caa193cb4e833706c245940c88a2701de343ca23861f06fe487cb944441915a03921bfc719004a0a165f5929717220a144d6837f134d0a165f59297172229c4054828506ff2014600428595a6) (ReplayFast.packedGroup 6 0x1fa43bf81e5019a070c80c94db3242404a11ac46b08ce40542dd9012838b103c14d804500fa12443fd874505024bbc0519011202a11742339013221215042dd8f1d038a08d22ddc4a30072536c80c8f5d0f1a16fc26a4491881e16ac03e877f11463d72140c3bb080e01142d5807d2f1e0f9cbc59015019a1274809901d1eba4b9413e8dd505024002207c07d007232342eb8403081e403c24885bb08ba11dc71080451022356421b843310ce406c8088ee30776219405187430e7e47143b28d0527fa46ac80c901d1e3a068c6ad870308e5219620785bb092211dc710885581ea3d72408cdd101e64cd22ddc40f0b7612422acc49d29f1124680b84910072156443385d7087e35648078f5d0f1a1d8628e9018892300e42ac88671ab2404c20785d7080601f421890110922404c2eb840f0862404424a900f007215644338d59007e017404a8403012e06847ae8f1d01f63c243c681bd0e66406442684a503b20acc0774559a02e3b8c809900f081e175c201807d0ab210cc808978b0fee1fec3a0912b23563c740d08f5d1c42011407a93468ab33b8c8098d59201e00fc2eb840300fa484471081a11eba3c749528f0889231564710440fa01e405c80a85d7080600e43b090191eba103c77188670f1a3562207c103092216b42078f1d023a1e72207c1a1081e38823b0cf5d0bae00e43b08ee310ce2b623b0c1bf202a405c03e92ed0ef61d049778e2103423d6c78e45d78bae403c80b8d590e8f108407245d78072287a2dfc4331ab116ee01c84a109ad15661e084950b76374203ec07d1eb91316a358a7888c701c4072442988520392192d17d1c6907362df901082e71db40b9407d82b600e42eb8d5900fa3b8c0ae92551d19020e235874680fb175c6ac8039202e05ac4338e8c807300e471081092002020c80c8f5d098a40542d8849110ca01f4aab878280fb00e471081cd0212400404190191eba131480a807d17860e74192900c881f11ac90192ee839b131480a808320323d742d881071ab221940788ee311a6228c3be873719ee403a065c11d1dc5020e2629015201e020c0658d5930661ccc8cf8a7f0b7e404428e840f1dc5032e041900f098a40540788107019638847ae90110a3a405c77185b5039a1d143bf88a28107020c7ae80cb2022147480b81651dc5020e807807d098a40546ac84632022123c4699017064a235480680831c41118e28e923e881f38047ae41479e121ce43bf927481072194262901501e2041c0848d5920023d741ce81c1202e051c0008082828f16d40b7925b1e1101f603e900e810701748fc855880fb405c0a38d59007238847ae816f00fa3bfc04140399eba403c0a38d59202e00e44328f090e6a1d040e6c4c525de40520a3c1071c42131480a900f08d6032c80890171eba16d403e886501e24bbc3a287490efe206c25c80cd25da0594068c51d1dc5032e80b900f1eba041c71084c5202a11acc8f8e308107041c6ac901110ca03c401f80750e66131480a919f0b7d01f62629015203201f42d6901680fb406403e9011010638847ae808f00c6131480a8865081e032c2629015092221940a38d59021a400415a8ffd01a220548e286552f16404a0a3c4c5202a124443280f1028e20543b041478072219439b88ac819740747ae806310ca131480a80cb225e205440881cd107a19d40a341cd90ca471443040cb9eba023c262901510ca103a041c07d202240640419013020e35642629015201e398c40988071bb5020e0849001098a4054248886531b63d7403184c5202a12444328815102247142319029010501f680c807d039a404c0658e2108c7042423140cba03201f40e69013019635640868463a0020aec15a88552039032e0e690130196131480a849110ca03c423187330e7a20f440d8e5688c73d7401c886511590736262901509220734409880708c522b6784901688c7131480a8ddb201d073643284c5202a03c425c84631c420424c6d900080fb131480a9019092201f47108107021240040688d591eba131480a886501e2175c02e881510221cdc041800100e9034643284c531b6405203ec4c5202a4064248886501e2023c03e8ee300be0734068407d80fa3d723b0c4b908d6403a03ed0190386023c262901509222194078807d01a3213406888110a8212e422e84630ec101f643284c501a6323402e8d59021a22b421a807d0b8a2374bf7969b07e6146c88f88e2915b17144aa4865898a405480b8419201d1d8688490128e571d840a244c581e20444085810f1c42356401c872b098a01d4777970b0f03108480744c5898a40740858f5d0f02070c0e0901900b640323c0c7390efe1cd43a087330ee21cac0878d591eba042c7108111200203c406c87811d1a0d44a1481e31a2a3e8c13e839d1ffa50dc0fc900d067e4fe49468f1c8f031cd43a084c5203a043c6ac810b1c42044480087811a2a2152140c28110ab19547fe47818e6a1d040858e2102224004809900f08ce4dec052827d05023e8c9148ffc8e57043c6ac8f5d0baf05bc80b44c5a02e403c08890010576043c6ac805d0216388401c808f1eba03c42108f090e66131480c849f03862132262c0f10222043c0858e211eba403c6ac803908423c2439587350e8240042628f1d1a2a02843c48ffd04fa48a474644c58e6a1d04399900f0222))) (q (ReplayFast.packedGroup 6 0x10cc4a841358106404c1de80a31d1a012403e83df0fe21d7409a423588ce4cea008c0832026025480b81bd201a070416381cf1ab2028c74680110426388407a846730721d32109c403187500460419013012a405c0de900d03820b1c0e78d5901463a3427f90190022040c07a8101202a38848008ecb203601343f5919f12d64044219910f08f63e8c28a8a30809b020c80983bd01463a3427f804907c60f7c2ef845d05f23e8a008c083202602540e082c7039e35641de80a31d1a13fc024807d23921d34935875b0fde472c3bc83df08ba119c710804d2e6a09f410f92df20020044a208a0b1ff9073e02e842101f645ec06541bda02e4064041901301463a3401c81db039e12944758ffd201e012427f83bd046a356402e842101f6032c39987350e6e1fa43f683df08ce388404b88c1203a084ca0e81bd037e150478e8ee31dea067a11ac0a31d1a405c80784ff2032020c809807d007208d480e8ef91182388404c84672676046478e4235814640640ed8039039e129447582352e76229a11ac08320263ff48078039200208d421b91bb1f464ffc3d2880b24f2202211acffd0582405c807901b083e08d4808843301c908d64b585ef2c19073e80b80a31d1a01f480a85b5039e356401d9874839f004c7109015020640640e7808320260bb480741cfa02e028c201840d29da1564808418d880a123c05cc3cf0ed61ffc9864083a01e073c1e184a901063c7405c90190392028c7468119054a388480b807d25be1d5c3b8818d0a82116c23b90150f163d720e7c0b92032405c80880a31d1a020c0e78f1c8173403c7ae80a31d1a405c0418f1d023201f496f875b037a1e2c80a829b03b208d2041c083202a405c80780a31d1a13fc02480b91dc63d742da8dc6817302e480c85510956027401c819f060a3ba205cc083202a405c7ae900f020616b403e81c303ca1e0c40d8419225d020e2388553191a00e41528e2101725bfc01c8b0708e2323401c82a51c4202e480c8477202e027422296cd1eba070c1dc82991ab203ec041429985660134b9a803504fa09b40f591151ffa0994b628298877316bc0518e8d00fa0ee41e1900f202213fc20387b088e3323401c82a51c4202e480c84770942405c0518e8d00fa442422d900f20220ee47ae84ff080e1eba05cc477013a15440ea82a1006200842ec81a722ea02e4336939f220e4b6c8f442a5a02e028c746807d0072027c7ae84710026406425082a51e3a15440ea8b07201e13fc2488ee3022e4cec22e8f4689231544248819f06ca4de485b42a59eba11c480c8013202e08d40ec829b0eb60a9214dc77d05350a061408f1c88e3111426a80a31d1a010480b807d007203d40e185af2612004c0f2845d0efa403c8e29791202210cc23844d59ab203cc041447189521352041d0172026028c7468d59007601f4041953b2029020e80b8d590072128404184d701463a3401d807d08ba11dc710900f08422042041cd590b56405c0518e8d007601f4807842109fe11c2009d015201e004c20c901680274054807807d01463a3480b92ef0e861d6c07c84ff25be004c04145598a3a05fa248d8af033d11f6771840f81463a340a287630e824ed4233900e85b7051477142a581463a3408c807d202e4b7c807429b80722c1c25080a31d1a1dd4946829b2002242416688be853706f401c8b070532407403e810103ca405c80780a31d1a046403e823525be16bc3ab9019233e14742ac9010853301f416782db2002087c80642818f12403a11ac0a31dc63a3408c807d201e4b7c95e8756843f04043fc41cf823201f480781cdaf22599496f41c5b066490473140cd894610c489440cb807e3c22051d017081e028c71081cf00fa403c06590151eba068478e81bd0b56040c0f2877d0e6e60cc6ac8783103647143bc84190b8a03340e681c5221212e422f9012819b01f480780cb202a028c7108f5d03423c740de840f0b56040c0f2877d0e6e60cc6ac877b0ee600e42a097db01990716249848d203a071480941cf80fa403c0659015014638847ae81a11e3a06f420785ab020607943be8737306635643c1881b0ef2117480b85c51a5a106425c8493203a071677c8655201a4c847fe40cba01e028c7108f5d03423c740de840f0b5601f40658d59007e03ec0f2877d0e6e01d421090168197028c71081a11e3a06ac029840f0072032c2518433010a05d477184d5023a16ac646847708fa404c88390190a86125c8ff40cb814638840d58053081e00e464690110196132423e8085220e05d429240cba01e0eec80b8063014638847ae81a11e3a06f404881ab00a6103c01c8c8d01720714889829d2882441c7d18ffd2032012c0f797910fee1c8443380ca838b09f42d5807d00723234800810103ca1df48e287852f22406415284a5220e3e8c26a8299009610dc7fe901b2fde07bc10f40a38146403a066c8671dc5028e42a90170072071477180a3046a3c7420785ab00fa10846e887390efe34c47ae40a3838a3b8c20785ab00fa00e464681a31eba028c8088407050211ac23390152026219c6ac878d1ba240643998739220e467c3bf81e50c8e03340e74281808a01f401c8811046b219c6ac40a39eba07147718045081e16ac03e823508ba028c3a2877f03ca070c3b042359eba011420785ab00fa08d4051873f0e8a) (q (ReplayFast.packedGroup 6 0x2b920e6c4df230107165328a20837b15dc5dd8ae9226100e692c8038830b137c1a241358afe0dac05b87d503e5046e015809b00360274114866d0cbd03467d996d2819302c415640bf9b1e092c82f40a3aebe363a042c67724e1020e1b7889280fb4f9c42d87c7061e1a642e440738ad61d9a024c9b3137608444d4402d80fa017c11182f1005a4d4c5548b5114d22bcc10880732166413419e8fcb00923a2c5e5852b02aa2fbc76994cd17c608846014049a05a0124601867f26224a2492b40499552084435e8bdf24161cb48eb822d06da364a016c07d00be088c10b8083010a00b432180e51fee4c642978579269e2a72016ca812c1640b433196f3014621dc43f88530f7e207c41995391096546c187813123ae1a7434f82fb02360bfc2f38049005a2acc05f9537154a475c485890d153a495c1e98723130a1dd48d98aa0817f15e4264847f1092111455080b9a2361512016d02d0cc6243c0168bbf222e02b41ca402d90ee207c540838f26221f6454e8aa12ca226d40aa963f26d62a14b5496770059028e81691f30d962acca66931124ad021602f807d0106085c226822305e2199c0428abf125e29943038fbf216641342af833d0806056c05191f315fa0e24745822a8147199c43b887d10a61ea42368797124a0a3c12f803f1021021602f807d308d020e0328a2080fb09a402f407385e24d4c9b28a6880bf2ac41788a57044602a4859904d1f7e0cf402f926927da31ec8579593231229c4039855f00fa0e246048bdf1672143c145855a80e729c487895e5174e09841b68b39060a41aa02fc2f10446295c0548c7b209a42cc85780731802017c558855f14ae0bc47df833d1f9616ac201899715f62d5453883890c0630243c987e117be097c12c915713ee2ce4116836d03820c141998177002239fa039c2f10446295c0548fbf067a01f40398c0080fb143c115407385e2088c52b80a918f642bc02fc5c915f5013634c948c80731c4c17983872679005eb9a8a1a80274aac50d400f809e05ec0a040099eba403c00b800f0026388400490150b62020c809807d038a2f6a00bc009001e40542d881030106404c24b80a31d1a100c8078049077a117c25c88150fde5e0480b400f801e020c809900f0012125c0e1809501463a3480b84ff039e356400b8f1d0072150402f804d033e4f2403984072022440c80b900f0106404c0518e8d09fe002400b8f1d00be025424b81c3001e073c6ac804d007215040cf93c900e6107c80d83651d964de2039c07d2e4e273a02fc083202602548078009092e070c00781cf1ab2028c74684ff077a01f420184330f5e404201cd00f0012405c0518e8d09fe16bc03e805f105200e4201853c8073405c02f882901463a3404190130012403c24b84ff0b5e0ef403e80390b0e14f441f8407100e404422484a324f1017e0419013001220f42c340178232150c41593712f11003e05f800f1ab2005c6ac900f0012028c746807d202e06142d784ff084227449e389ce802f028c746900f0092002403e840300ea1ce441690170b5e5052007c0832026403c1de800901463a3403e800f080610cc8089193202d003e02f8ee30012160404180a31d1a003c08c8f1d03a20214b70819e801f017c77180732002443c7d180c9017e403c00481c30106404c03e800f1ffa0b040f7901d002e37643bf85ab03c9003e02f8ee300e64004159900f0012028c746807d0136003c80e82c7201a075c4449011039a405a007c0832026002424b83031bb207442d5800f1e3901ce01c82b9056a0aec8068ffd203a026c953405f8106404c80780a31d1a00240a2805f1ab2103c7108c3b01463a3408b80832026125c03e8403086602e4808405fa2561ce43b2877d017e0acc0518e8d201e012400481c300fa00e4036807500e652bc20184a309b216ac02f81e8810b026401c82b301de129c80e82c70582132c806405f87360b7c9a19000802300ec0a340098106404c0518e8d2032405c00484950932404480e801100be356401d8f090e6629fc28e82da80bf4064041901300121254808848d202a10cc807851d009b028c746901709fe020c809807d1dc605fc08b94ed046a3882008d017014600e420187811ab2403c20f901b1b5e1474010817f01090026807901700121e046ac90190106404c20390110426388428e847c8013002480e81bd201a070480b90190106404c04a80a31d1a00e40268d59007603ec0088e1f16e20754140404d801240740de900d202e4064041901301463a3401c8c8d026a017c02682b91c3e40045b885d503aa3e8c78e811901a224c480d900f0bbe0ef441583e30fe61d7a068c0a31d1a4064004901d007206f4806813500be013470f8b7103aa3c7408c81c1202e40543c5900e80bf4064031901100be034209ad0190966405c0518e8d00fa323408180f5020240547109001012e0c0c76581d503b2406c9a6817f06623e8c80794490bbe54dc27f89e6809b002480e81bd201a405c0e08083202602543a68741109a1de409a8e2123921fbc03e821f25da400480a8ecb2036013480741358382028c746807d002650a410f81e304fa40041cd8dd480130024807401180ba45ec7844009837a403416381c1202e020c809809501463a3403e84ff039e3564008800900c6404411a8e21042604d422f90152792) (ReplayFast.packedGroup 6 0x20121fec853043230c21cac5370a622f12141d0df026d07fe0248ba6826f07fc09b870f0d7204f45178365050e58540d288b70de904de0328137265a0a1c0988a2114e209a495a87dc83ff04dc53992b514d21b54032813d145e4cb4143813114421adc1828727228e0c54105928f042d04f60328137265a0a1c0988a210db20bf495a9150826f288409b8a2f05fa1b642bf82870262019453191610f7a1efc8e987e1027a29c40ff87170e1e1b9c5198a7306925c1490396e3142a078414189ab0a1e08ac8a841ff826e04f45389681026e04f453886b9145e1b644d5931121fe2954510806514c629a44d78112827b28bc143813114420194531977904d22954a4b813d0a7226aa09bc287026228840328a6306ca19ac09b979721ca1ae452a822b2b5a29c209bc065000e0e54538839314e62884519866b06ca0a1c0988a63060a4c4452a822b089252ec09b89ab03c2456c1fe8a5f06da13acb4393b8826f001c143839514e21b84477813702760ce4182839302aa45bc9e1838905ae00d40ff8203047e3e32224c287026228840328a630a5a14a44d580e502aa0ce409d86d3147a2cb48b78a690c3e513c56e931714290ff61828365050e04c4510806514c647ec1ad8a5f030e15842c193cf097e211a1caca2114660a1c098806514c61b0cbbc8a55027a26ac19e853903c23b7c1b6830504d2448c1fe4287850e15f428a828780ca08ac510839514e2295414391350d6e09a4365887710f2207c4198449130a297c36b8727256a0614016444994e209a43658877144228bc24392b5144229c41348a2f104600b2143ca21072a29c4032913504560da413486cb10ee1efc3e58007145e121c8f7820b004a04d42bf8a1503660a1c9ca4395889a4f641ca844d0e2e112453986b900ca08ac52a8a2114c626ac099852d0d9e45c4534861f14de173c8178add149643fc50a444d944228cc2248a7314aa0194531844d135604cc29681e122b659f452f8985145d11361ca844d14de18dcb30444d94d228842248a730daa01941158a5514c611b49f78a15135e085c11b844d0b9111b6510806514c6292c95a89670226113630f96611355112652a8a2100ca298c3879165146616e447389aa872b103c52a806514c6039429486b9045628844d58133089207845198717089a29cc1ca8a5f22ba3b546f69797145d0e5636a83951441113652a8a2100ca298c38785b91a3228ca224c44901c90e569b78663072911264d58a55144204cc0328fbd14c5087e0e0821e81930dac064440f86720fda1fac66d25350fc62b5850887c70dacb6840cb8842032a1efc56326950eae2b1972e8337066c1d543d581722bea1e7c1d31a150036340800c877319b498743b7ae824bf21c4c4ed24990d4e3518ec885cb17641f8429b8ba61912039c24b05c90196032807307110196b0d8a55053628840398a71067226aca668a7302661c5435c806514665e5c51782fd22c20dbc3de87c516d2474c41296ab030e5b8c07282610a620d4ca3f8a5e80e7019403983678d8600b214dca212c3629545258073256615e414d8a71067226ac9858a4b256628541b394cd14e50d9e099856b0daa0fd4534429b8ad623bc1348b5b0a0629cc2cd80e480e75eec53882692c362954534829b14964ad4039429baf7629c41348a21016e0194538836b0af206e40988ab9041654e443b93f123e629ca032ca211dce15e48b28a7100ca29a20dec3d501c901960de88ef04d2019499b829b14e63444525406584d2019214dc2690e3223bc1b3829b266e43bc3518a7313be2d6c2b18a5e837b198c36e857914d24ad44d786270ade29c452a82692c9a26ac19a81bc872b1adc4318877066245945384389990629c21c3c7150ada2b5a1a2c36f076d08163588204868700f47b59330866309a48f942ff9dea2d9217ac81f10660612179c6e70dca0bd2176d1c114e50b7e67a89aa85b73bd48dc42b9a4a2489c08893431212579a15ad4ed1702022a159c21905c2180c43742a598120dbc5aa429b86ce3e0a14cc70f2bc60e3c182929e851f5c44950428b8c7a3f92140c24919c9096670e8e25048e33ca11ac6c12a3108a65128a6d155a084457b4221815231f2024c99d0091084e341977a83e753b450d41e3b00a13e20ebc2690d8d02e657981d715da4fac0f980e503c62be4ad18af303ae2bb49f581f301ca586c56f81e315f2173c43b885308ea2b442bb84c910664f1457284df0ac619ac23f8445017107ceb0d8adf0a5e0f643658877103e2d7499593c515a1078e9f581d715da2bccb0d8adf0d860fec0f1802d03e626f429983430d962b4443b881f10663bec995932315ca14040c241f387f6075c57681f31df62b920f9c6c315e6075c57693eb07f6078c016836b157e586c56f9581252a16042cb86ad15fa47cc44a862f03d30dbc55d41e38b1e1c64b0d8adf137a0d0c6b58ad083af075c5798af92b4621dc419881f2c362b7cb5e85e115a2159c0f48afd0daa5774540961b15be159c29581e283d3586c56f96bd0bc22b4457c95a310ee20cc40f85670a561f6457286d72bba078c54041d783ae09a4b0d8adf0a562bcc36588771066207c36185e115a2159c01681e3830a02dca4a8ae483af586c56f852b15e609a42f086cb15a221fc425961b15be159c295866b3012174c57e81cd150e)))) (q (q (ReplayFast.packedGroup 6 0xba432a8657129e148418d8e471c7a443472542e986d60abc14ad4210371039eb6b84590cda15cc1b586b9037204ec174827116260aba008c36b0d72039c38780110ae63e0a008c01101ce1c3c05b836b0d720a5414b857d1f050a5e115809101260a8414b895d128244b449142978122025436b8297271d0a86048809312b624fc8968920852f1acc41c82972c0e247214bc83b0fa220e435992672c0e24ea14ac01101ce1c3c05b8091012a250c4bd896f1252152493382250f9e4d8441c938f12c900460738011214904fe4a4897712da4e3c41d87d124ce24d2073c01101ce25fc73d837281cf004405b897f129a25844cd813f01ca12dc073836d06de53f44a2413f802225fc2b9899b129a02ac058808d0122024c3d6894527961f3c425811b2746167c80189690b0203bc5e388c30672055459640e78ae604fc05580b1012202540498f3d1e523cdc14b829505a60a8407384ab03b6290a150d72b0f6504fe6e787a080230044387813f054225fc0cc894d128a266c0d0809101264f2c3e7884b02365b844b48581178e103c46142a180221c3c150897f06e7024404a8093129a266c4a289711f6e4f2a150c13f00221c3c37180b1032a068e14d8232827f04fc008870f1ab61b8c05880b703465b341748457053607ec4a741a380221c3c6ad80b703461c3c6ad8213833e442435c90b10a4e4a1c0758da2834702dc38b80b1011a06546e08034827f004438786e3011a04fc0a3c0ab016202dc3d68191032a09cc69a82130e2e0a6c7d7413f811a00443878d5b0dc6068405580b1016e0dac09f81470e1e373c371803105ca11648ba819f05420a5421c86cd02fe14f421d413f8022373c0d180310bb211641e19175054219541b98c3b0c7a04fa1b9c6150d9a30ec22042a1a44e469a0d1c08d00221c3c6ad86e3016202dc0a3c147234e068c174925108b5068e05580b70d7a44540c9845706e6442a0a3c1a901620dac35c82710cae00d4874914e802306a435c849080035eec2bc97b700221dac1c384cf0af21c542d585c72972068c0d08001086e1b3a000c4030002154415083cb0a9a0484af18374800300040618095011e3964706814719d9068e04685790e2a171c26794b903aa131c37880bb0016025404993792e6a4f4c00e802105424da41ba82771d2a35bc8278759209500463b583872dba1dc400881a30be21dcc21b979a8be30d946cb819e80230d94b5684030b5617c40d5973527a600840088d970f4500460618091012a3cfc7388f13002234923b9c17d02be230a2f8c9910122023c0498df11bf21e9c32a8def1bfe17ec2f88df7086237f23b8c5792f6d1dae38a8d6b070f24b4bcd861f070e5b74112808f01261dac2b5961b12ca240c4a983d71ae51dae4b087150d725e5c486877112890e1ebaa836511861dac0998769127214c495c838712811dae1b2809101264f7c481876b127d1dc604880930ed7556c108806486f719b4139837a8ed31f349334767a2ca26523b1c60b2cdd1d8610888e08ebf0dac2b987b3231e0ba23aecbfb06191b1e2bf866b3122122405986c68eb71b0c134984707a90e061c08ec68a03140457640e18136027406f80e130b51d5e08884d10cde299a3a6d22305611cb68848e6a8e2f00cc35ec66d0bb609c435e4703806a0c34c074683a77e089a271c63d0da5046e287868302720c2408d84e329e51b1e04e8ac482371a0c08d46bd8cb63e4c32f468386d602c49ab451186120c141ba96cb22e9046e09c830706d619b408d922d0a21046e09c86ab023604e4183851087630e5cc02413982724f2209fc89101c904e609c866d06d6138c35d84c5245a04fc1d843af875e0392340c217155119fe1218d568bab36ac52885d48c8f091c7f04645af325c32038c07115d918be028843a8723173c31283908c4f312c37a46078336066493145758e3215d22f7c1f7227d0a062d78d7c84b309641408ce3049e3842140c2550501175e12497ae8bab34740b78ed08b83189447645bf8c4a42fa2ddc21904222a522cdc9bd02a2271a2cbc0612f95161e10c89fa884f109c072456f882a03922adc08b0112036cc4143138ad6086433283db062513e646c816b09f1154e111815f09a2039492380491a9e3f842108fee810b29dc37780848a7b4aac96882b08a6f0ac40288d3c8a1341dca104503843256ea280d161165d13e64cc8cfb04a2092c73e44e99f92401c124924e89ab0b3c93744cb9aae04da25fcead1b1112e609b92d30a5a2a941708b4c89330f641bf42bf8dbe4ab40f8c7c713dd062e34c896680e347bc597404185c201c40f0825f0f2a455a014d0a30132026c7a2905100823c2c190831f207242ac0f880290eee3aea014d0a300823c2c04d905106420c7c15f8099204e055404b8e5f0052062cb0d9420831740e47fb9155259e501a020c09b20a202647a290a323ce04743b1877300823aec0c5831d263e42aa0c5c0991e8a479c3b491830ec6472c04d9051005640e493b915510d609f468f404181323d148f38763023a027486a80971cbe026c82890a30082062c813831d207217041de90c0892f173c6f4449186d63e0a246c69303ad11f63ed89f688f7086418a841309d21f1223ac44d137911c635b8589174e1b7c16e820b0fa25c8c154446d8ac2160cb2c444d843204da224c6650ad2) (q (ReplayFast.packedGroup 6 0xc141ac8011027a031c18e835f032a1ae4046830b014e0eb401a820929ba08ac112865e814f030c1b2830506b2004409e80c7063e0c7419c959d2bce0d7c0478093014e379c709808f000a024c701815d0091029e19c80bb018a023404a809303524aac05980a701de267c4c880d51d2a3db47ff8d6f0e1a3ee206ac0210d7244243c884ad01aa152411286f50d9a10e42a940d58126184445d8d431e9205a474140c7860a0d941af819526d61ae404a808f0126410c71394dd1b9206a40d0904703263ed406380b30f220352063c0931f6a0254821808f1c4e031c06ac0d5120e1d84576419381263a4c35c8305012a410ca6e808f1c4e023402a80c7006a03540fb8aed2e4e145445d814d82662f1209ec0c3033213c41b286b9011a04f438795150c96089411584e50eba3c3209ec0c3033200440cd894d06ca1ae418291fb027a0d7c1b6831d067209e44c2886b029a064c46488cd11c222a446b88f50d6e078433485692435064e35c8091012a023c09686cd2a2a0bc43278d4c825b355c0968258829b15cc1b28606827f023c04988c9119a1eac472413d860a0d940468091012a15cc0cc8f3106be09e432b876f16d504b616492188187030c0088091027e04b447c88f72a461da4098813c827f004447d89370122024c09f412d818604b44a2413f9236556c10888d0825b0dbc096413d920e23ec0f0840f115504b6048809306961f2c073c7e11f8e04f206acf672089030e0618011122a25240488093126a543c47a40c788ee4f4a061c0d52c66031c06195912c225d1432a8397011a03bc04880931b963c8c0838109063e0c7476040c38186031c00880d501ce0244049961b0456089478880930122372c61a870f0d725a049558d210ca21cbcb6a8f212ce20b7c0b48e6e8187035400880c70e0a039c6e596330e1e1ae400580c30122024c2d08f252c3608ac11292a31e2215fc961847703563ca4737878b1e55039eb1986b90122023c3d386570caa30d40ed97cf11d615340568def1bfe145c30e90f51bed031e06a80110d72031c32a9611186a19ecbe740c781aa04b437b86b9018e0314047809301ce15440ea854f033e0dd4a0786af1bce048432880051c66380c33c814481cf1ae404780932b2258440e98da31c4e0c5ca6840d58e1e004435c80d501ce04fc008808d012202540498f2722820b4c00f802f006605347f6822516b208aa0a6c0950122024c7938011027e45040fc8f17040e1e9c78f80d50e0a19247a0872f1e263cb41228f3f0b5e238209fc01101aa024404a8093186a04fc7938f350f4e09ec32486531e3e07e43978f171e263cb4122839d11a104fe00880d5025b1c3c35c80e7834e06a40d086f5044a145411540d58d72025404780931c5237e406a9591186a153c32486531cd903560478095012638a46fc9141005e1912008c6b9012a023c049801101ce03540cb813f1c5237e40a695912c225c341e7812d2c4105360c98011027e37e40478095012638a406a814d1c9a5be4586414d812a04fc0478011036e397407380d51bf2067c6f581971cb6002c06380c3018a1be433c814c836f064c07380d5002204fc6fc819f032e02540478f751c9a149404a808f1bf2067c6f580931c52244c05d80c7012a023c2f686130aba388a0c9c0e701aa004409f81970cda023c04a80931c5237e40759175025a503c35c96211bf2067c88c8658827f065c06a80e7032603b40759633095a0e6409f84510425064e0cb80d501ce00440c98dcb03b252cc91381b683b3084c6e541b7a2ea00c409093ef08b5064e0cb80d501ce1954b0886b903264ebc09f940f1b4635d209fc1972c2203540738011012202540478dfb1bfe37d437c811b027d064e0cb80d50caa5844008836b0122023c0ec857f23420a5c6fd8dff036e37d437c813103250a5e1b58d37222a0044046818f116600d402b8ab883b3039c1e491090a3e065e0738011032e03ac0ea81d91bf2357c7a3419781ce035400886b90122023c0498197052e12acbd285a9006253741ba8df11be6195418b8c34852f1ae46fc9175281e153c01786af05d216a408d870f052e25ec4a5892912ca5a042dc88bc85d3023c04a80ed096612bc2e982e91321065e191866f0b5212ac252949a81ab039c0088197072603541b9919106350dce048808f012606441b9431b80220244047809306e6004405d800b011e024c18d83571c5e389c18f8e031bce0d563ce8e2c8637065c18d827729660b3c733431b8022065c9d2808d0b0a15fc3ab90fa81ab19ac04680d52935065e13981970022023c04983391c4d065e07380110d720c6c0cb9633250e09cc1e583551b95065e18d819701ce004435c808f01260e1c22082731b9638bc1e792870022023c002836b0126128471581b91c0616c42be8bc5117604cc57644418022039c18d83cb8c36399c3289372870f024404780931ab60dce1398df0863700440478095012609cc71442e99caa090c711419781ce004430d87172711039e3d680e6832725243b4893481cf039c008949481cf0dac35c811b0456039c38782252a29039e2b9801106d602440478093129a039c6f891a1032e37d2073c94d0022025404780930326039c71493af1c9a065e4cd836f1289039e6ad96e10ae64984275836b0022064c3369235032e046c046808f01ce) (ReplayFast.packedGroup 6 0x1ec0638f81021a043c61d8e491d3e022ca1487430eca04ac0a28ef68257392474f94290e8a1dfc84e90a31082070c28e90a68043031c0278f81021a417406d8c3b1c9232e4044867727aa00847ec8e9f08020d442f68743151a1d9400481451dee0c9c28d990c818f424c027810f018d02ce20680e481174174724808784fa0a24a54921d1fb1013e0458087009e422c74f8135214e02cc84990a30776056c27f84070f5e3e02059c135010e013c94980370042022c61d80b3080204ac8518fd91c9217b40048a8d20ba429c0ad8f8102fe070c2d7815325ca24245664135810e013c04581350ab2424a09ad08b214604b620380e4818f04b484e40b3810e013c61d81af01da021c0278e9f2116006c61d8e49018e424c096909d01661284853909708ce04d43a193b51f0104d68e29791214504b684580d5880a0392063c48b2116392425484a3212e42746b483bd2d2a4bba062c74d2f79030e6b38da90bf636fa059c4a5263502be29880e4814f02dcb9840958c4a5692049c1310269024635a9304811f0bd49d28847275500060498001012221dc06a81d70d1e0cc4134808f012a263c31a88f4812b024c000809110ee075c35f899104d21b2ca65875b12f614ac29c853512ca22f4745806a81270004048887703ae1afc4c882690d960cc404989152996241c29585390a6a240c4558e8b11f9024e0498001012221dc0eb86bf1322046ca658001012221dc13486cb12fe14ac4b440938002024443b812c8123024c0538001012a082c04880af109e0cc4182813912d902be04a820b0122024c3e580af24ce046c49f40af8236248204ac0950126029c3df8001109e0cc40eb95cb126902560538001018e075a048c095012220cc9c78093014e00040598193015e0cc44bb40b3812a0244419938f012620343e580c3018a067a057c4f5012602bc0c980b28127024c486892d043a261a049c7a9011e024c09f828d0cce261a09fc0a70f7e000447b813d891a0c3a063c7cb0f7e02440498693069a0c3c48c40a7814e0354000839b06cd029e08d87cb027a04fc053895b018e24fc11889650002029c09e8269027e22043f38963124220cc3df8001012202540cb820b061e582c34f86dd0a95029e09e813f11021f9c41987bf0336082c0d385f9014e55fc18a41a7812a0244419938f0f96067a0cdc095012220cc9c787cb0336067e4ae87ad1276499c48e419b8326065e06a859d0165064e06a839b08aa02dc8f0836b038e0fd49a1413f8f5203540478987027e240ca5888da827f261c3d480d5011e024c09f8d6d2962233209fc8ff11ee02540488833271e24143e59267033623e209ec13d130d030e4b787ad018504f640680c50cca117443c800104d204f4490896d027e611c11582a1109e240a09ec80d018a1f2c06a8091011e024c9e5893f027a1eb44c2890302621eac490413d8002199443c86b1027904fe00086b112da519c09ed1eb12c504b6198899a81ab261c496844d129a24b404880932ab6001c4a240c7a4ce2482062c095011e199423740c39252499c4a140b390661f2c0488095014e030c93380b2818720cc3e5893f24ce029a059d38f1281029e048809512424e3c491408d842204da00bc7c9240d0046170813680171acc8644001932a1d9c00080c30016029c1ab80b30caa30d46ad801106724eea008c13f0d72030c18280b329ba035409e80110016195caf180a706ae031c13c8277129a0d94062832d0a36444417986e5011a00d4b4796e50f22005c753812c818b04fc35c80c3060a02cca6e813d0016029c1ab8655186a356c13c808d006a031c1b2968f22121e4429280c523c60a4c096c7a301c9031606183650022035400580a706ae02cc09f86b9060a537409e80c704f2023401a968f250e0bbc4a6808f000a230c0628e0f1c9e0e7471c40c5897205ac70240bb872a0392059c00b0186029c1ab894d0022025404780b31c9a383404a808f032502ce00580c3014e0d5c06a822b044a031c13b894d00220d9435c809503521bd417980bb067202ca05dd07b1ef20e7482b40b3811e1b3490f92ab1186057c190812d050d029e063800b01860c1405d80c501220254bb880a71ce237e47988339063a0c7c90f92ab1e3e3b1478b96b91a49029e06381af027e1ae4061830529ba04f40058279011a00d4bb880c7016658c43729111063e029a09fc0c70186065476e40d58afa1454063c0110186002c13c80c701aa21ac19c8277129a0254047813f1bf20d5c7268e0d03270e741788e36827f04c40488095034248649558f2d1a4a3c5c128813e81ab024404a808f1e62068472040c78186002c13c83050d720234048808f29ba195c86392bb006a014c0638ce91be638fc1ab8b931c0e391c3c68e44818f0044061800b04f2023435c830529ba195c95d803500ae04ec02995e309ce431c327813106ca023c09f80c7063e0c841ad812d034a223a063c6b901860c14008800b027a09e44a68365011e029cbcb83930d8e1b348cd8dc905e212d429296ed28b20fec063925301aa1982063d0d30456023c04980c701aa22ac02482df21e103561ca88e8818f22c44ab85d112a5029e35c94dd0e59002e0618305027a00441b280bb0016023c049835f26d60d64063831f014e06848d78de71c0637241aa8e2e814f004411180c306ca))) (q (ReplayFast.packedGroup 6 0x31d40e78673180503e632a8cdd0bf633341628cd308060f0c37586e9002a30fc07c92c719120dcc61598f930821224838437383da091c96a936286bf12a425583d1199a17ec64c832119710d6e35d80710d461ba43528ac912664a0c32c43558d461aec03886e92e2248f41aa86bb0d72568c43b862107aa180c1ad8a9c86ab18841aa83db198d0d5631086bb00e24d6431086e90d461aec0389711247a0d541adc29119121ae422683d486ab207c31086e90d461aec03886eb0dc21ae41ea860315662a5c8f98341154207344288aa51ad603921a8cde3026d0d2e35186e90136027432f433199a630ac94e80e4863709b4b8892b6811f14b404742138af2084a047c583011d08de333823686271b7404a8219119d0bd605580b116ca0c1477a93c1229a06541d642f3ad8e2bb2177c36f140d0ba608d807085a70dac1a4428785e23efa102c2192c7a2012068c09b013a4cca038c0390d8601c4427802c80e30344038808700b221dc3df80b9164a55fc8b04087953a1d6c5e540718d860f54068805910ee1f2c3df94cd045600e4038820b010e08145df8b2f01261402102c0d12ef204c49f782d2810f1b0c02c88770d62121c59788630d2e00b4134922a80e3016443b87bf04d201c4102805910ee1efc8f7826923ae0c3c1b580b7010d034617794cd04560bcc14382e90cc640b480f88df0cca0344bbc898902620bd2174c6d905d10346361805910fe212c43b881f04d2198c80f88df0cca14acb268be324fe2284561846908ca03942db81550b0259dc06890d51f5218ea143c2f30db2016443b87bf0d62218c80f88df23de0a1c5d642f586d615cc6b289e50372105c96d80b113890a1e358886311be5de40988219050d0bce5978b1d04d2178459942efa99a2f1417786d916490bbe02c8877172e41045e541db8a5e076a174c05910ee08acb1a42d380720d9a164c6d7113d09ee0da94c70371078e38584b30e11052624380b8827b0da426d97d8807300e477083851e760da4389935103c500e609e94751dc2317c1c28f3b06d218e43898641000e15fca4e814904f615fc1b4924500722314056920906e90a8646f91ef1f610a5e8f78b32851b1844038427b859e4dd213ac22b137d030e3da80c284d728246994231a39a3d8a112d1f704b5084e1b29584841308740a241d7a2a21a7c439406b80b221dc13486b110c62d6c36b8be880b301ac02c813d82364c44320406b80b2046c1b3405984d21b2c104917d042609a436586c300b208243fa822b23e6231c20183fb00d656042c080b903ae14ac09e8bee83af02e41158bcb027b075c34881372c320864331813d106a5a7c7d4421380b253340eb86bf04d244cc3654209a99a01660eb86bf04d247cc60382690d9647cc02c8bd70a5e039202cc26923e61b2c1fd82310a66016427692951405016613491f30d9608c4299820904260894501836b245a0fec0aa97592f3a016401a823f1ff1016603f8058844b19b41044213844a08241b5945f0cda084a12cc3fb0d4a011c94a907730ed084e05c8259041609a48f9822504262fa411885630d9614cc1fd820903ae1a4409b8a032c320554ac09295027a11842c08595106a0f142a28b63088a07e4afa82752629096613491f3180508c613491f317ad089613486cb23e649ca109c2690d9647cc91b8bf50a7508261b3821302aa0cd410482690d96075c35f91f30d863b845bf8bd307f61d44ac0979d09d613b4b9c8f89215208fc893807f2681084e104826922fa1b2a104c58f04d247ccc2f8b730d95081e182838b048258fa09ed14710f204f2102c2050d1a1a648e841db8a6a2f12000c0010b2d0766000893c839f00040e741d3800212120e3c001233906260008188836f000485641a9800212f20d3c001236d067e0008720833700043aa419780021c8a0c9c00122ed05fe099953882eb2bb49788b2e82a70f6c10c866506261a7434f85e92a860fc20a2c6670b91010637b8040827f074c0ea959082732f8c020cbe9008204e42af93f1045504e6572806b00822ef41ec813917ba5d544f88531089a0dfa09cc06b027218c409b413997d22b940208bbd00d614a41ec81391a261a6c550832306ed04e61ec86950db6178a063d291169101065f4870f2d0245945a493df17ba2fa45728f150c3e01ac4f88a5f0432010408d8aa080d72fa40358be7018e039209ac3150dba1f0c42b8094818f031c57296ad17ca2f8c52f94cf165640ac33e8376818f2f8c8b28bdd026a2ef45a4870f018e2b9209acf150c3e04d2026c6db009904d65728a5f04322d24988811b17420bc4111929118f61122063d1110b720ce44f8406b80d6001c0638ae50e263b845f189f114be1d6cb79964d15422df45de40c7965653340128ba117ba15a4572820b06ee2e9a035c06b15ca0ddc5f19619026d01ae0358ae5165604e4134811b177a208c29583c680d704e41b1813500d625cc182961304d6031a09cc269027104d609a836682732b94550984717c504d6a67826917c62f745d085e102362ef2095c0d901b624aa063d6a90b09022e0998bf0810f1a7c910407b98da56e2027c04f0496095c81c404fa01241e2010d2bf2841000e61d8e49009e03c4087810d213a4174010815b00f6022c0ba80871f023bdc85185b51c9206fc97288a300064812045c04f0042) (q (ReplayFast.packedGroup 6 0xb0c1238c8b0c1632b424e83e90ffe1cf414242c3807a100c2f6801505861ccc8cf91a507d2096424e8c8b0c1632b2161c403002a0a167848c6a84f70eec01e84030bda094407e80770e66467c1f5425d880617b400a8cd7185232a4665803d04a203f4662807707761ccc8cf91a507d2127466c860b192e09660f694ee8473057435c8a1101ca55140728421082a330a0aec0cb02ba1ae4241415d9856335c1fd815d01c9088602383a4833b03940ae8cd6833708e464e41778dda517a065c015105e32ac615803b1912094407e8cc1198e04f437686e10d7231d41da80cb0e761ee40abd23304fa00b2065c0770196055a09ec13d1842012c60b4143802a093c1268c1a807700ec35c8a23007608841fd861f087d00ee11084030336005437586ed0dc21aec374803b086260dc6158cab007e050c1d297fd193205dc010827d119505de00a8cab02ee318cbfe8c99110a31d20a1c221007610c4c38403b8442096401d843e80e71b24111403b84421ae4352863b0076050c3a8403b8d72066c31d85ed044609f4a3580150dd61a8c37686e10d761ba401d85092ffa4e2412e815b0c3a31643a681f92966316c62a84a700e6042c26b85c7073a230462e403b8d72066c31d85ed0442100c01d8c4d188200fc00a8c4906420674622403b8d72066c31d8221002a1bb4370803b067a09ec18f83b484f71a943a8403b8d72066c31d85ed0442100c352875100760054190827b19220674651427b80760054190827b192e0674654427b864200ec111827d002a13fc13d8c6b1916032c3998735234a1d047b194291936487c61b427b8d760cd4190831f033a2d14647839d18d10966110840303361ae46118c2118560eec31d8c290bda0964608986f04bb1aec0bb850884b3088c00a86ed0d761ba402383eb181e1fec28493892256056c3a691ab0342304a110c83701ca0764615815d02ad076635c8ebc833732bc00a86b9193e307401f819b1972190c31d8431080617b46588cb503b2002496281e38e66467c7bb41d9802a327c07e86eb0dda1b8437483372ffa32ec313849d02da4dda0cec24b056e63cc962419b802a327c0b1c257026d05762158421198d055e662842319ad04f601f803d18fd03ee6308c7319a2325c65f8ccb18a2040c161848f03b103e665f831d1969030630c8a2280bf1ae45da40158336017c07c815d027a058c0ab815902aa0e6c00a85ed0dd61a8c35c86bb0dd21a940ce861d0a3e0b3c91c86430806078c11080470182319c621816f2ce228041db8024818300f40608c69191e05bc0e09768818307b412382e7018203ec97f8c70844331cc64b8cbf190e03ec161837283c751ac4c68222833b066c00a86b93039066e0ae816302aa005437586a30dc21ae435d94ad0c3214742e389d70336335a02fc15d02c6055400a86eb0d461b8435c86bb00be52b40ce861880bf058c0aa80150dd61b8435c86bb00be0fec0cec51d290e171c4eb8c2880bf1a9c0ae813d0656058c0ac80150d461ae4352861d0a3e0b3c91c864300be0434c27801b31f1017e0ae86a3002a1874167816302b2055437586ed0d76527402f843a827b058c07c83a9027a30740869886827b03e41bc83a902c6055c0aa8c6f0dd61ae435d8cb530e605bcb388a01033a04f20b1c15d01f21a9c90b832e82bb0054352815d0c1a148c19486ed01f21b8419083b282bb08b407c839b05ba1ae40f183a9066a0c841108cc118ea318c0e0815d140204dc0a580590eca21f43be87971bc209720aec6eb0dda1b84374816302ba30ac99783a484431ae40f18321002a1a943a88ebc83c7005407c86eb0d461bb437086b90d761a9465c92691d7a0fecb24929507060c0c009843c839f1ae41118220834f1a943a88179310d066e35186b90c3e52b475e40f98d4e1ae407c82cd05965c5a07cc0150d7200b49a182f725423c0c13e80f101f2066c07288371d7a31d466991871972184c19e831d064233740ad8cc118c6124c16381a683371ae435283fb252a0cf461c8cb3196222e465740f98d7217b435d86a501f2100c1fd9295067a61ac00482e72afa096465a40f98d7203943218ebd19a64a74615405f8d460c0c92140158d7218ec00a40438dd61b84a8240158d72288c02f8cb918ea0ea466081c10d7203e460286a30dc21ba40e7827d05d6078c0759805221648f44998cdd28b200549638c99187e322403085fb008603d466683c3033619cc604419b858e03ac3c3819b08ba211422d85410b46162c66d41e380be03e40e782eb19720ea41a586eb0d461a9c37686e10dd226340f1923d272e498400a827a839f1ae4142405f86961ae4511922719720cf40ad815518c6017c63a81bf029644ac39c81cf059e0c0c78192a1066230ac61f84031ba1073e3708cdd0e121c1c51f831d10e2169464c8cd301e20b1424981a680bf1ae491380f900be1a8c35386e92f5a0aac9cf920f2e2d03e607c834b304a073c1aa8c0b0d461ba4b8886bb00e21bac37086b921ce21dc40f83d517a22864c168bb301ca0d044288be486ab1aec5e8805910ee1ae435d807118161bac35186e10dd20f546038bf3143207345d9834117c9073e5fe80f98d72288c1aa86a30d7601c43749711247a0d2c1ad865519ba0d7ca2c8c99058a17ec66693d7078603e40888b07306e44140dd8cd71856) (ReplayFast.packedGroup 6 0xec66c801519520aec63080270d461ae40238435086e332c6628cd1020a18ec2f6861d038e072c07c40478d72335c511803b002a32a466b80270d46185c2278c8704a604da021ca23197100ee01386e90dda010c01d822300a2089c35280150e9a478c290802700861ba4376803b0446014411380150e9a478c083946b089e1a9c46083328077032c02380dd0076032cc11813100e6010c01380150dda1ae43748c8719ae10dc21a8cd11996331405482b10552041c95591e305aa31cc0ad8c61037e045c0c68cd5118203ec305900481bb032c01d80470d72321c66285df1801032e0398043004e1a9406e8435235a032a06ec0270dd61bb435d80130076010c01380150dd61bb437086b90dd205ec6218c49074a094c53585df189901ce0138c3b004e010c62380fe8077032c03984b30d7601c406e81770075037603980dd026204f40218027010205e425986a711820ccc16c80ef03aa5fd209ec0dd00e6160435d80710ce20394023813d103a18ca09ec0dd008e009c00a86b91952335c31f8c3b309617b43058c3d190e2a3464b40dd8086009c37586ed0dc21ae437480dd01ca03fc0bd8c510a5e04f432183a4827b1aec3168bca81ff009c37586ed0d7607ca06ec0730966010c01386eb0d4e1bb40f380cb02f205ec04081b32c560ccc0ea82d901dd032e01386eb0dda1aec009407380861aec01386eb0dda004c01386a502f21482021c04300e6030605280c1004e020465c86b9034e288a060ccb50d721aec19240a5804e1aec3528435014a148cc39811f2f6902960138caf196a10d421b8cb30dd61bb437086bb0dd21a9463785b5178a13fc94c862680e7010c01380a51972030465980cb196201cc65a40cb996603942028cae8183043c51c40a581ca32bc20f8cb48087540401386a30d7201dc21b8433197203040138077086e32e493482d90086131a03bc6b90c86394a039c027086a32bc01ec41901c900ee3758099013a03748de4027826e01cc01e803b0d72009c03b80a51832050c615864306760fec61140a58d721aec12b824b192a326432180a502b61424622816d192d02962f68c9130661ccc8cf92cd07f6324a03bc077002a00f4039803b0d72329c64d8c8b028632ac3218ca30bda00541fd8ca5259a1d4c3fe40778076005403b822303f2487c13e822700ae02946538c1b186e328c624846b083a51840b68ca8814b04dc03b81f9044e015c111827d243e01cc01e803b0d72029412b824b192a30cc6488c4519324d9c235841d0e924ca4a30881b192605b46ef860919b1029601d8077243e04dc111827d00e600f435c8c2518323034610814326ce11ac61587492652190c40d8c230806377c3048c2c80ef00f409b802780ee009c60b824b18ed009e128802680ef005460d8c79048e322a039c03d002a1ae431d8a23185632ac64c805f849604da01ec0150dda1ae4374803d0c76288ca2c8c2b1956017c0398c890552094450a4073802a1bb437481f700e5017e13e8223002a32ac644827f193900f603b805f007a00ec30686131856334c66e805d026e094465c8c89239e17bc18e8321198e30fc6608c6308d6072c0db4077807a00ec03b860b230e10f4072407780761a8c35c86150876190a02fc03d0bda00ec00a8cab194e306c306860b01fe32946568411193e0c741908ca118b60b1c0e581c7194500f601d80150dd61ba402f8ca700ee17bc6518489007a30da03bc01500be306c63c8255026d017e0b1803b184a1bac374813704a6305c2f78489181a308401ec46b04d2017a01dc0770076187c21f83fb0079026e27f84fb28c901de0ec803a807b609401dc6a50076128c0ce403b82ae00ec35c803d19ae321c218825d0c7500f60ae81570076029403b813d007a100c0cd8733233e469404d8403002a032c6528c8b19460eec12382588197100c128983d01963ddc648403d8076055c01e815d014a01dc09e8403063a066c399919f19623ddc657419b802a3c246358c6704a25df204dc40319023ddc63f4077814a05740ab8403007a00ec00a84311956322409e825101fa01dc399873514fe46943a0983d1932066c16b8c89002a32ac04d810b233230fa04dc09b267e2c3463185d523563192052c157080600ec0f1813d02ba10c464480151956094407e80770e6a1d042f6803d0dd61bb437086e9008e0e94052805304710296644801519561bb435c86e9056230fc01680a90c821174052423984720d0c64c42398d4a5c24017831d2e1e53ca0f1c157087e17b4417419d894a147a0aec03d0d7230ac31d81570d4a1d4418f8c1c82af1ae4321819d1855032e00a8ca5307a324a01ec0cb0bda00ec0ae8239080600f460b8c81190e04f463f81e3002a31e407e92c500ea31dc0b38c7d0642315a01ec2390806057406585ed002a00f460d8c2b183e308c0318c21077609ec1228157183109ee01e823918563084065815d1846005460d84030bda09ec60c991b307909ee6118c210776018c60f84030bda055e3058c2d093a0fa48e280151836055c0c48c1482af070460a403d8472100c0ae80150dda1b8435c803d04f6329465e825101fa01dc39d87b9076a055c638427b807a032c0ae823904ba100c2f68015087e09ec651825101fa01dc399919f234a60f4648860b10c2332213dc03d080617b400a83bb04f6))))) (q (q (q (ReplayFast.packedGroup 6 0xd0e7cb90ce86830dac964433d90862e9a19dc13d044d08ce18287ad27820bd401d818721f6459c0d1c7e10fbe20cc870959710d103260ca8273034608cc32e80c90ba65eb2156c4df0ace1e3a00bc0172e31061605b87d7041647bcaad87bd0f8a1efc1308831104a1f841569641030a0b74b22428b86c6579c5ba425f816e28320bcc66f0aee0572087c2190cca039431883d70bd62164401828b04321994072863107ae17ac42d879908ba3f4419d806d247605ec0bc810f04be056c74085251db23d3426981bf020216ac395433b81ca08641eb833a8517117425a80e507ca0a2c2168fe52866183419e8fc286770cec072433d84963e9a19dcd491fbe10547f1433782f64f52198cd230a863662149c29308760392197c36b2e51067e0cf87f686571bbc98e4093a3de45841058092864b519c01d4015802a585a181c0150921033600a80cc85d7005430742a3802a0a8a173c0150e490b9600a8a46858f005423942c3802a4c0a160c01525c50a1600a916a84ff0054262427b802a274a13bc0151f0509d600a8b9284bb0054b614259802a0e2211cc0152a2908de00a92c284430054954421d802a450a102c01510d9080600a8b6683e7005486341f1802a34ba0f3c0152f2d078e00a8ce083b300541d341cf802a625a0e4c0153219071e00a97dc836f0054bf041a7802a43fa0cec0152da9066e00a966883230054b2b418f802a4aea0c6c0151a8d05de00a93a082c70054394415d802a44c20abc0150401053e00a9454828700549af413d802a447a09cc015220d04be00a86ae814f1acc67540659eae3c3c2a18f50804f016443b87bf01720194097801b004e029c105805125a247bc06c80d70aea04e44e38539165d04e6493811b2439029e013812f26220092013c0a700ca04bc955813900a2089c89d92d11a7a07e40878027124e270a09cc0a700ca04bc09c8007138d04e601285330a722eec5e240a780ca04bc95580b900b221dc3df91ef22c2082c0988025014e14cc29c97311789029e09881370432012405389f2825f1b0c032833c818f1aac4a383f3018d03fe00a86a91641019605c86c3066a05ec0bc808101fe0194292802d0cda61445b2827305fe230493640658a4a16049e4805910ee1efc032813923de11340974139802a08ac038805910ea438443b8833165e4a54a9f97592cae14ac26e803b00d62ca433186c480cb16049e48065025f01c402c887521c244da032c6c300e21604036812f0c76174c032805910fa1e5c43b87bf04d208648f7825b167608b48fa889a825f016443b87bf04d210e403284c904325bcc150820481ff02e419a817b279201c4040817900fe01b402c887d0f2e21dc3df82690d8610d421980ff0b8a141c2c084af005a0b94070894705fe0194097821923de096c1168b3b23e21eda097c07105ca03844a386c3005a1604601826911361edc338836d222a089c1fd836b21e658fa07fc26901fe088c0978aa30a5656f454d412f9fca3a1c7ac8ff309fe16d45e240ff80e20fcc07f93a5020f005438b973b006a5b54097818f23f903feb9d80dd802a0fcc4ba8947029e0eb2069cef519bd006e00d80d32345031e00a96f70d5d02a62b8803b80764594054408586d6021201dcb4900762b92020c3650cda09cc5b282f513260aba01dc03b01520ce4baa8be300822fa436a8bdd018e598430f81372222112437186e50dce2e84287822b04122a8405b8349165612045b2838b076d031e054803b2eaa2f7419c8be301ca143c5de83d90a52422201dcbe313e2031c0f0803b01ba1b5435b82370cce041c07f857d043a455c67f87e281ff00ec06380ff0d6e27c406e86d5046e199c0f0821d2e6e041c5bc8a2a820f16ac36a822b2b72293a07fc03b13e22f8c06381e117ca30bc09b40c797c62f7405485790076087413e89f107365e6c30f8223018e0bc43018fcb0fc20e8c0b797b71dca3512039c4f5026609d201dc0ff17c62f7409b89f103c22a8408d80dd06d64d4436a8219177a5cdc296811300762cac331837700e60392082c2f50c3503fe55097bb015103eeb81813681f30dbc23840dd827202a2065c21105c21adc9aa9100818347cc44087e710ea438443b87cb2e3245247b89195240e020c0e482c10202127c48840a997c602a409b821915c902a657280a9005a2f9c02c88770f7e54e48f7813101520dac97d8be7026e2cacb0c82f511660dda054cbe317ce00e45f48ae5000e0d44595400b8cca1b5495681f1001501ce03980a5950a01de1b283051dea0d64bb88277032203ba039c4c31d45011e1ec80e48087022c423403b84321262013c7190b95005601386eb0dda1aec009801500e6009c3528c85004e010c0bd803b00e61a8c35c80472c92288a021c0730076009c35c8077086e10ccae3804280ef01cca8080c0802b01cc01386eb0dc201dc21b801502f2172c0524015804e1a8c01d807300ee10d435c80150dd210dc31d861d089e1bac37692ab09120ac401686410642073a03bc0270dd61bb435d8013007601cc01386a30d7205e465c80c1144646d4a8040738d7220dc75e8077004e01cc3448047808e1bac37686e10dd20882039c0e5008e1ae441b8ebd198e106466940478d72011c321804700e600ec01386a30d7210d431d861d064232d2039c6b900e6144c41b80738806) (q (ReplayFast.packedGroup 6 0x1f2c3df85d3007204e410388df061e0c441058131004a0dac0418261069a061c2aa4039801a000cc2e8309060e0bec356805910ee1efc2b680b90606164c1dc83110262033a00cc003001a00640bc857706121ab405b836b157209fc0dc4019816200360018307060a0bec02c887521c221dc41987bf0ba604dc36180190cd600341469281005a115401c803b00821b140e680b9010e15ecac4400d8032003400182e900d6046c01486c3172a1b0c3218307034e15fc38d804f14ba089c9d2903b23c1013e3358269026e0ad48518dbb0632058c027406b8ba6034435686c3079a09ec05a87d307f614440d3925d0e3501060148aad2c3a2bda00cc19300060c1402c88770f7e00a400c802504160a5c05c401980060c14014805910ee010400c89d906d619b417d87cb0f7e174c36186b116661c6c43193610472237c01d91ef0416020c13083471686137c083401980060c14020805910ee00a4c2e83070d5a01c4599857d0f7e1ac436c886311be2fec00c91608083000c18483070d5a00a4361855f045627b402081930cda4d8438d8bfb1b61000e001806b06d6003433585d301a2064401d944700e204bc26e805910ee207c3df802900ee03bc06b82ff0afe02dc0dc81310a023eac8c08bce81df000c035819b00ee00342e980d10322511c0ce80ef037e09cc8ba857f07c506fe0cd85d301a2003407780710d86500438d81a68337174c06880d901d209b45d24077800601ac2e9812f288e064401481790aee0dac2e980d1033a016444087e710ee1efc05b8ab91abe22cc197820b231e04c43a78155062a4ce455e80c72e1901ae001800d0ba60344a238191025e13740358077016319ac361821d005901de02c88770f7e0a34576861106ca01dc18a857f015a4e9a035c66b0ba600ec0388059005202c2001c1930006174c0c89447025e174c336803b09ba01ac083c07100b200a480f80b1a302300a001c5d30322066ca23819d025e064c336985d06d6292459a871704da08042bc825d020e02c400182f7052a0ac20c9c6c30c8200b20bec4d1052505764e391ef137900c6017801d00622c3a0a5c05d03a505268f988770f961efca418093270904ee8ee803a827300a459940dd8f7600ea063d0fb2b7e2d92041c66d05520a3c15740418d060092014c0dd04d2010409c80830082031c09d8b1d005219b402c887710660c145b2827327820db40c388930ce21974222938f0f5a00ea09dc071005219b409d80830082016443b8833018e2c7c18293c1030e1eb40649667007504ee02080c70106001c1348b1d000e00a433685e1165e15e40ae4083805219b4041813b067e016443b87bf018e05249c282a0829301640a488768277157c0ae822a81071b64020805910ee1efc03880c70d62020c23088630ad62b548f782191499020e020826902720104063813b0ac600ec5a0802900b222043f3887521c2465490380830b020b7433891150ebd04ee36c805911021f9c43a90e110ee1efc063802904fa1ac45a091952e0a481c0418863093e04040e182bb12be064ca8d88de827315ac4d14041818e2e5c0638139060a00a4c2892c100e2016443a90e110ee20cc42982690cda001c9e0810500821eb40c380c904162e6c01d844525ee179209cc0c7258201c402c88770d6239944318adf2c3228a402c88770f7e1f2c01480711cca41045e2825d168a031c96086b110c62b7cb0c836b0abe0bbc52c412ba65e4aac158410781ae04aa06ec11b0051034e18086a0818f00a49f780b900b221dc098844d2a7100a63ad836700b221dc3df8217000e2a2c8f780b8804f43841a240038052009c07280c702aa09a4361802d0c8630ec13e811b0006076c19b91d48053009c06384d101ca1b0c3218424804f031c0aa86c3005a046c038802702fa04ec01492f901a60fe41fd875116c6251c29295f509d608fc6e240d38d8600b40ad8155018e09a408d802702fa04ec842802925f204c4038871b06d609f4201863b01a6037413b81ad112d034e09d8155060a034c12c81a10e05037602c88770f7e140405c852b22c22c92069c36b02aa0c1466f838d0716096401a843f088609bc44482a680531b0c0168a0f28d64e240fe894703221c5a013c6c304d200b408d80d3018e05ec013807f00e205541fc875109d6041a013c6c304d200b4069802702f605540ad863b1f3a3aec7858bab0eca1df401490ab043e19b4167907880531b0c134802d0236034c013863b005201fc0bd8071018e055418b8259027210e406e81068273440c85b92850a49034e016815502b60fdc0c1813b165a3c0ca478d170c763bdc7c090a320ba06fc0a581010eca1df497681e5043e42742d79081250a429a063c6c3005a05543a592371e8e046c03880c706fa1664be1958122320fec03586631265031e08d807106d605543a5857906061b8c91880c7060a034c12c80ef0156279409d897d04de1d34145934331f23c1c1608292818f055491b836b0d86046c2bc83030dc648c4038874b1e8e4c1c49580b105ce148409c833b0692031c12093168693483c9d792c8818f5ba4b8b80c701ca44e461d842485cf01c43548f68840f046c03540d381b2081c069406b80e200ec02c88790d6247ac0358b231596158cb798a4481a7008c06942cf9e06480413682cd059e5c442c8981b05cd) (ReplayFast.packedGroup 6 0x8c02d80b5039a016408d856b012201c4a3287c70fa2074c01682ef06d6001a02cc0b50c9a03ec01c404f8456158c192402383260644011804f000606440718179013a0f5403b80470dba0bf4abf850a809f2a64071816303220dac2bf80b7040a023c52e8335009e345c02c408f832215fc10280c102f2031403b86dd03a6023c14d936c81c70f540c8836b024201dc36e866300b615fc0d380b7068a02d4060871104da03140c281870369034614d8932813b027406240ab81a216ac1ea80ab037e064c36c82fd2956113400140d1818a034403c93f081a3617c06240b9837a370a058d61b045502ae02d80b48047008c05a409f8d9207dc8d3403b851a0a540cc803a81373d0c86d854321a1021e6d685431b6900b600e845d010e0c9402d80b5039a00b40c9809a805b1174090802d06d6143c1ea8039033601dc2b58091174e16243e89724813700740438325018204840988579005a06cc0c38199016a4f1c03b809b0121021e043850f00ed021e02d856508ba15e401686b509be021c0c980ab01621b9c05c81870b9604c40d7809f096a13cc00140b989be1594b968546816300e400e81310af206cc0c385470b0202c437185c6816302d4090802d0442218c07380c08157007402d80b5024204c42bc802d06d619b420b8221030e030436f809b8fa25c641ea408783261ad487b802d8daa1b5c19280c0800f00b40df819b007204dc1088007174e02d203cc0790372199400140798abe016c03c8087020e04e41978ba680f30a3c2be953304be01e402d809b016a0dbc060409b8abe1b5c36f87e70de61bbc071839f017202c407782e108e2034203cc57d00ee15e42be828f03720f54055855f2a66097c02d80c503ea061c36b82ad016a519404d813100f2203a055c28f0dae157c2be9533110e20c412f81b900ee0f7c222802d08be1bbc7d4827102c61a143938821075604c40fa81870dca06bc05592f504821c2a138c55f0dde19642e6850d000509060fa81870d0e09040d741b98afe046a071c55f0dfe06e436b855f110e438437f869101c5097e2bc828f04be0d1c060425f8afe064c2c0855f051e1b5c372870b06da1bbc02d86f3024200b41ea84710169038e2af86ef01c61c04338981684bb145c14941d98dae1adc36f957b0591065601780330bb6065202dc00700b5065601a82791d7e197c2568f04828f26fc27f82be8193008c01c409d855201da02dc02d0047213c1b2809d04ba15e40118e7b032a2d94064838b012e43ec17b918f114a016c78340c98cda008c0a3861a813b0324147819906ca09cc478830306ba027414b837b0e35032606086d500061acc1b280c903b209cc9e0835d0d560db49cf80c5032619c423640c9818a000c12f80c901821b542b086b32c1103260c380c1276e111433680070191097e04c811b03ce1c6c1bc825e83b309cc33680b70afe079ca59871b03b209c21a3c58301890d1637b80b5039a048432683d484d3001c05a421d8b9e09a424b41d5911a22ba00ecdd702620da438c8345076a5cc4b31857906d206cc0ea87191f220874889801d021627349804345ae62598c08587190af23e44a448380867736f46788d288513390c82c82891fa90afe35982be865f000c10c83d48637100c1f04311880612ea03ac40300e905262018148860f100c1f342ff88060fb2072c42f01c90bd620580e485d3104407242e7883a0392172c62b01c90b6e31880e485a7106c07242cf8812039215dc42301c90ad620f80e4855314a407242a58a8216a2150c54122e900ee2ab803a8537115401d429788ae00ea14ac58d007506660cc803a851f15cc01d428d89d600ea142c57f05a5050e0a182e481ff03fc40b427f860a09fa082d8510209025e04b82f484ff5c8416d427b86120a12138d80d141906e636081b88033160400c426d8fb200ea134c6dd2bd109667ef9023048a4192127cc3b23b1090605585a484730f5c0724237a8f616e417e8b00843f2bb45978611174d081e67c824f1cf907962d0803a83b712dc0724003800630020e9c0031401073600182a4837f000c22941b9800630120cec0032d5d066e00192968327000c5d74191800642ba0b1c003132d0526001853e8273000c582412180062d5208dc0031769041e0018ac081df000c53a40d180062ad2062c00317ed03060018c088173000c59e40b580062ce2058c00315fd021e0018a3480ef000c5ea407182665192020c33507ed00e60018ab080530d5cac7400d8aee08da001c071001a010401c800300521b0c5118c03166605241ea407180ee00ec0438071016200e400180290d86288c5998b5106de5582038c57900e102c6006827d0072000c09b802917da25e45978b4b15da18a48a4948303de0302043c0290082300a03bc57300e300a401c800d06d6010400186c31446300c59983d516a2439c1b78b1910ed01ae1b5857f016e2ae402c918d044d016633685db222a09c418d806e809f02dc0d3803524ba04849f7400d801a02e201cc0390083586c0384039807219b433581928073000c01c836530aa0c1400387ad04e60bd49e095e721f6065491e97ad24a24d0c14d8b17254500e60038366804b30ec88780c48033160c06e400d80b221dc3df813700521b0c0168aa9000e2f8459940038032064c0068003060a006417d805910ee))) (q (ReplayFast.packedGroup 6 0x44ea079c03502ca0a7400280891d663794079816b022a01d20b5c0030112023c01a863728ae3a3c0b282911d2e09f4399879b1a3d00d6046800301120594742827d1d6605cc74c8137006a135478192a105ee340c0028de501e204540b540359d3205e401a808d0006022404786372f5a3ae40bc816517fe19b4af68e8f048e17ec68184351d5505e6001808d0112023c928922702ca09f431b86f72f5a3ae433695ed1d1e091c6818435021a3aac48485fb04623a5a0b9c13700060b7474281650112023c31b801704a209146818e8f28b20a9c19c92aa82cb02341788e9926a6088c10b8e84819f02349a9821914ca169a047c1210006023475b813702ca3a64367922724a20bc406793ef1116374c17c808e82cb093412b82531d1e340c2278e848113000c00b8eb31d4a1d1c6818165067202220b2c1731d32059475b8eb31d4a1d1c681812d1d56130474780511d0a091409b4173811a3a9475987471a0630ec086910f05e20bdc1b583f482cb3a9415a8eb282c34c2c00140dd81ba2e5a0a4c28f060504a61829771030e354c0cc412180060ce400b41199d9a04647cd411d802e047481a825504a6358499784e8823b005c1248247048a36dc9979074823305840b28e76822b05bc0b68e7681cb02bc02380e481f71dc400140e7af36000a068c08d157d026633580d0802f03ec0738fd5002e26f409b82190251005e00180e71faa4a2c09b801701320864601409980064a2c00b8afc806b086457e40178006023409b8121251603bc31b80e71faa005c10c8099006a427cbd6866d20b2091408e8008813302340738fd505e2169c5329058806b048407780e71faa04dc00b86710436083c10a8035013219b488a81490012018408c84bf208a196c03f84351a3e0eb4843908f0f3e04541dd81968293000c09080ef0c6e039c1b590f2802f000c0468137024203bc31b80e71faa05244d08af316a22aa488a801720b234d4122802d00120dbcb84907c802f000c046812101de039c7ea89a1155219b45a88af30c6e00d40c382dd2bda005c004802d02320a2a0a4c003011a04dc090928b01de18dc0738fd52f5a41641229353001219b408ec76304060aaa077c6d30005039e0018121147a000c94580350132048483b822304fa047484d80ef211e18bc292851f0936089c0e8828d03d607e40fb82a1208a002419f80e7057a48343cf91c5060e0bfc1e085fb212a4b8484f40efac360484077909d20ee10d48438d890292089c09e851b02e6060c0a04173a13203ec74e818109fe27a20a4c03f0242426407d805500ae390c74e80f309fe01d4a138148823b000c88886e50dc64264641961b006a03ec6ad9095023a14741608517210e11fc11381c700aa0fbc74e8b8526890476111827d006a0484847862f092a0f04113830703d607e40fb813d0fee4114004854f23960af490a40efa64e000a01ac0030da6023401a8fd501de0bc42d39059042e46a2077c003006a048451e80ef208a51640048137023302347ea8245097e2b6c82c40ef811a09f401a8fd5024203bc79981ef026e04740048061048a12fc82c8081086a3c0c08c9087211e0b3402583bb20fa065c3cf8262823b000c01a8121147a19b41b5811b811a4c5a01ad46b20ee283c08d803503ee07ec8b780ee8233047408c8ef310ce3a7208dc12101de4264799807f00aa015c6c490871c863a74079878881df048407d89bd026e03bc08d827d06c604a410c8fd5227a089c028803700aa362472180f302d702849098074825303ec4fd40ef82c604dc077812920b200c400181210c6e427483b82531fa904a60468309244e483c196827b2db204a416585d3036d058e945800281df000c07d80ef06d6586c88886e52ce50486001808d22221b8c3738121187600945778003011a048488886e30dce00947ea8c3b19064264178861105120aa40a6d61b1539009601282228243048484c413989c6000a095c4b10d1504866c48747210d046e07d80ee820f1004b0d958a81f7041c6c480fb1ef5041e7bd815b213205940b58ef31d3a047c86540fb82de4262077c08d05be41ba073c03301c70c3413791be81ab0234176828681930234111822905da0bc463d40c586d60032060d5dd2cd902d6023847a8157320c001409d854213bcab2409b859e035475b4093ac3659e2048c14d15d9023e2eb8206811b4594001408783b62a9203cd62709a101de03b8079011a023c15d80871a4d023e85a85431e71023621482d3066101e603c842905a6367a03ccdb5057642ea03bc33b069e0b9c04d406583325dc202dc133011605ca02ccd770e8e414a020c17b025500e6032828106863fd42a18f18805b04dc10c8b32804f1acc36f88871a1a1f440134023847215a4005401da38a40fa003cd8b21120bd48484003ac36016c05a86d9000e08ac01680770d6a008c36f87c70fa2000c04983d48007001c00180b50456008c1ea819d174d001e016800307aa001c38c801d00ee016c05a8dd7052a370c6b58046805b04dc016827d00ee046c2b5802307aa032405a807128ca074c0988041000d00b61ea8077023615ac35a80230156030436a86df0f8e001c01c8be104d1001e0118077000e0304055804f07aa016c05a833d000e03041ea8077009e008c5d383d5011a00e2003c3d502421bdc36a807700f2) (q (ReplayFast.packedGroup 6 0x1e7207ad249025d02b628d818c81432efc10f408d84460a0a03bc60b061501a609687471af5015e6bc90650ade41a2025c03f0dc61b9c0258157029e04f406c808d0126132a025c02f003e012c01f81810dce586c146805709a2042c459826f0281015e06b802f054200fc371802b003e45b40ca404b807e1b9c37281b5021602b41498517231601dc1464049826e07545d88068806f5b7c5fc403591b204da000d61b000204da00ec6090366064c1ff83170285000600e801700020cdc09080f5014200dc01f82930c0a063c3068509006a01240ea804b1a9e35841228d7f0396015a07ac0a1006e00040cb40a18002048400e80f5014204da07ac0172c360cdc14981812b1615e4b8385c28143586c28380170302142401f833705261834024804b1ac2353c1228d7f01260dac0df40699b364094024824b0492419a02bc137002e0cdc284967100925b6c0ea404b8e8e36747f740499b36191c81240378002007400b81370322586c00b8185066e00d401b8db721b21d1c85e403785b627ea01ac463017636ca000c001026d003e37286e700250006b0d8001003a005c01a817b001e4aac1b2811f14361b9409240358002012400e8035006e358419f8d7f048a353c02b9389141e41dca3582230e0607ac0fc8d9b034235c4a0f8cee806f000400e80930242142408240018092007401a8017024606446b085092b16353c08e8245019e36cc6bf8001299a34ec01b821915da26f40f0852d02f100de6a78d9b0096024c13e800304a633bc08a80f101421d0c3f7873f002e06141b580370cda023432a8dad00d20ef418d4037834e018400b8db903265e9c18182c5063e06946d68d0924d5000600b85091a9e04740c28d61048a35fc04981a71b36012c13e8247043609b40f68c27221607dc6dc8d91006e0b1467781c91a7603d40e080a10e861cfc8ef8001047619cc5018bd718062bf4230811317f107260e980928247012400e801702f64b74bda811f02460ccc0e38183024b00fc21a979c8093007400b804902f64b7406c961b2f6a59e409281230486072408f85228093007401a961b0092005c13c80cf088509e61658243032259e2046c08d16e908de046823680d70234035400389aa000a138c08d0515020e04680828427084c001413f827e000a026c04d000509beb30800280530234014426d811a51b2134d1710005099604682b884c7023416f425f8532000a12ec08d159d0956046935284a702349504251811a1b42126c40f00050926046829e848f023492842418646000a11cc08d25a508860468cf4843702349134215811a458a107c08d1571081e0469230840b023497441fb811a2a3a0fbc08d241d07d60468f0283df0234bd641d3af76000a0e8d7b700050736046934283970234bca41c7811a5be20e1d6ab000506feb6e8002837359ec00141b3ac22000a0d5cdcd00050676ac8800283373c540014197904e000a0c9cc350005064619c8002830b1b3400141838e1e000a0c0c715000505e60468b4482e702345a0416b811a0e620b2c08d16a1045604682f6820302344e440fd811a272a079c08d16a5033e31b800281270234178408fa222000a044c08d136101d60468b4c80bf02345ab4053811a2c0a024c0032ffa353c6bf82531b6e18dc06797fd28b20a9c0d592c8806f014cac59671128e43f201ac03500da110a01ac003006a007400b8637006e0ce402f97fd28b20c64190831d01123f2481e906100ea01248df82a7138e068479740898596024c1214075a0e6059c776405fa06201d402f816f1ec101d6818806d204a0974819878d1ec1017e0018017067226f409b81c70b0e3eb201bc01d026e017c1238003002e0ce44de961b0a1200da02fc137048e00d400e95390fc201d402f95bb0006023431b8b530c3e4f9c3328a8f274a2d0202fc003003a00d409b8017048e54e43f08637062a1f0c42b8089067227fc5ce805f17e5022603a8247045a187c9f3839f06da000c00b8339011e0ccc091961b0111023e00180170cc61b3408f808926224d8481640898cc61424b3880372db649fa03ac08d0006091c00b8b51067227ec5ce8bef00bf586c0018017067201b438a85790a12170c7f781671db6014628e8292807f1b3c001403580be00d201bcfef02de3d4a01ac035006e04dc00180fd002e095c1288ff31f5a3f8431b9709007e3fbc7ed83211db6059c0e5950300e900de01a806d052604dc1288fef1f5a3f847a9878d039e3fc201ac06d003a4e24bfe90251ec20a4c818878d058240ca00ec0030112023c31b8165006a03cc74c801d006e340c113805506d604dc1258e8f28b24ada01bc01d2f7a00d200ec003006e3ac40798e99006a0594044808f002e3acc366813d03ee07e47478e9700c20144681843502e63aac7528e771d6a5e4408081c309360072028c03503ee0454747403781e63a6401a80511a0600dc0fb805f1d1d00de044803500a2340c0798e9901fa11140b2827d002e3acc113803700aa3a94002988f10f61d0c39b8eeb00ea092c0b38e8f064239a2028c03500a2089c044808f086a3aac24a8179239603cc74c8035089e3a3c15b816a82f3022404784351d563a947448eb282e71534336830306d611e429b416b83d6059413e81f904ca3a5a08ac0f300be3a62079c003006a005c0798d030672) (ReplayFast.packedGroup 6 0x36414980130156058c152802909ad00c60f0817880530a6c08a401f8012023c37386e30156586c11580ef006e1834260945900de007c194851d064e146c0f890a106b203340db8017059602b404f80a100ce03d200fc0ef0012183404786e302c60d4c15540138012023c371816301de03a40ac80130c1a51641a9923c8027056493d917e8013004c10d81bb01d603a4077861f02c602acb0d80370daa04dc0048061003e047c34580312e1609ac05f82c500b2005c218802880b3040c2da8493178a2fcc5f78967035100a601480128063004c09b801f01de10d4014d27b02b25d6a00fc0130436035c04786e3015643b408b801700d230ec018929323b1004eb0d808f0dca1b9c0148013049a007c014961b011e1b943738013010203bc21a886723b500a6014808f0dce1b8c02c8207026e437c5078079005204dc86f961b003e01dc105970b023e03bc30f80ab006e1b540438bef179614b44fd4087845601fe93e88050b9e2be203bc029026e437c507970b011e1b8c3738059040e1b94055961b00f201dc80f927f0a5a4b045e54079a2de05541f7894680ef02dcb9440598052023200fc02900b202340568017011e1b9c37286e30156001c25184d90216007c8ec918f044d001e06d800680b3058c014808f0dc630ec01891d92526036433b90fb02d65ba2018c2232c3602ac04786e301de1b94bdc801700b230ec225803105e501660ed808701e201d409b82e120a500c609b8f950b7600f47e84029811e02ac0148215002e02b4123810c805303bc30f80ab2c3608ac01b86d500b21b0409b807900fe02640518029157620145994029823e024c123808f0dce1b94371961b02c600c403b911d04fe59cc01481092e5209c204cc07f026e03bc30f80ab2c3608ac01b86d502ca2014068407f823e024c0b1807f02ca1994035817280ff01e402c80370d82047c16e808f0dce1b940b1961b01460264599803100ee01fcb3940a385ba058c0778037067e0dbc90381f720fe1f7c0338730813301e408f824705ba023c37386e502c6586c01b803100ee59cc03f81f71f620a840d8809880ff061c88e819906da160c0d1839e80f304dc123826d05ba03bc30f808f0dc602acb0d822b006e1b545768bef00ea08642e48bdf203e029459740678b02160c2d6828d002e10c428f4059826e047c5fe811f01260b74077861f011e1b9c055961b045600dc36a80f315f208644028bdf25ae2cdc13293a4806f058c01b8059023e086c123809300ce023c1b586e300f202acb0d8bf900ee280c2968bd680f3374cc364077add25c9c0fb4067806e016410d824704da01dc00b80bd02c6047c0f780ef0862019c6034077896a058c02c8afd023e301c65b8037012604dcb0d808f01de2f5c30f8c0312ce08645db8fd7053a112a02cc16300b100de0b1803701de033c02cc08f0302586c601811117ae011c844403782c6301c077803701aa01dc02c80ed01d2036403c808f0dc61b9c29e807f0146469c47596e88147037c50790f880f301e406a813700ee016405182d5024602aca598120824712d41494079806e058c09b8077001210d4218970b002e02ac5fc85b504d500de03b805901da036409b8037022e01a400b80ab09b101dea2c808f0dce1b8c04f80d480b3058c02c82430406023c37182aa80b303bc02c80370156586c115816301aa187c09b8afd1806086403e8ce708c100de09b80371f2a058cb0d80ab022100de61d81632376005c055808f089600da02cc13721be5c2c02c816324be04ac00b80770c5e089c06a81f903fa19b491e4059826e5c2cb6480a300f20164218801702c602ac5fc85b51edd01e60b18009026e092c055808f0dc61b940918017086201e2091cbf90b6a34ca051c009014602fa090c163026e005c10284d1216e047c92f80d5024200240778431086e02fc60380a3814617eca8540d582c6088c11480d482435164a2791a7011d047e06780ee81c7023c37386e301de033c09b811f01c65c2c3069090823f416c61d80251fae0ac408ec21704a90436086910f1876097208ac1150cb9045eb8592931f2901be0b194590ec60b64101806f022b1b8c047407989464f5c03c41138302171a088cbf905522f5a07ac5b51efd03c60de81db1789038e05982e91b15036e06d8d870e8e420a06dc12d0ade3612056c0691b160b9c8444069807a109c6c240578666146c097404b866e058a019c05700d200cc6c0401f8096007c31e4077884e02cc6c34049821606ba019c2f520d9007e056866b003e02b437186ef00660a4c26885c7031a1ab411f91848067012c00f818d0c1a1ab49a4401f81c603c40e380ad0dc6023c071831f032208fc0258033003e1bbc015802f1616036c186812f00ee050cb0d85c7028213440af804880ef57d414980770222042c07a40f1809602b4371808f299a00740be40e38cd602b6025802b005e007c585823f01e202b407181c702c6007430e870506c1038e0858111047e0e3c08940ad8096586c078810b047e007c019802b128e00bc58580d7066658fc0978519015a050414695f5022a00cc015801f01c6088c03b4115813a06ba089c1c7061603d687d822281e308fc00f80330056251c025802f161603c406d961b052603d40c8814122da02b40af81d5028617145d8800121763e2c85c8efd022e)))) (q (q (ReplayFast.packedGroup 6 0x12609b827d0ce619d4024820b043208340288105005901461b7967d02a207740ef898312210126b0d83150f7e1f8433980070c3e04dc13e802b00922c9404b80c680930c543df87e1000e006c36a81d3034e08ac0398049203d00e61598c2f02d20872019cd410bf6352a015cbdf2cb65cdc11282e303ba45ca003c13700a20b94b0d803300ce015c0378007026200ac231813300d22f2c13382b327de2a72015c9fb13d208640238fe4800f04dc172806f00ce17b409b82e500560154b3c8007020e03b4123867e800f04dc17285ed0056015433880390bea01c46aa80c300125164003834080e3118c17a841313f500e66d48feb08c6161a015c02b0072156c757406f80ce2bcc56f8047026e26f42318069826e3f946d080850011015e03380510bda283c33b83ae80ab341c754846313f6011c4f440498092010a028c13700aa18940284055ac3600cc5e5806715e6039c4fd822b17de0784296804301161be4a05405181ce04dc01986d52c3608ac1c886c10ce2019c0288aed130227d40488bc5154a0864a9c8153222a22645d4803f06d61b9402a91590b0203fc8c7820e80ab0db41b78e67165d0146033813700661b54b0d822b072219c402889bd15022b7c0f0852d00aa43ac1b6836f1cce2aea02ac5810b060a3486e80150a410146033813700661b54b0d822b072217b437b82190892201433180e10096494c026d27f0dee01aa025c1e12e6e012c0218a9d164a2d941b6823280870784296804327e9012e2c086f90b06457c06e817f0fc1012637c915e807b1b544fd89bd13ea11244f04033806604da01cc02b2476026c754403580ce03f2019c0d12c36039c03a806701fa05e4296813302ca189410c80319fee00be2848eba800f09e4003402b866e001a00ec321000d006e0c28006802b0c7c0034013830e188c0cc401182f200160088a9c8007006c0018f01000e060c0018269003a066a001c007299a586c1158191000626f401589c70d6e0014120802f23de11d44fd4005800e5334b0d822b0056064400189c7137a494c0ff4003800e004c0cd94cd0322005435b80032c3608ac018803925563b940408049035e00d408c8137000a2f140bc8a9d047201ea002c06d0266016c0028e73007a10d40194031806200e601c81368063001c009819b03224aac7728049189e40b2001c007002a004c0cd819100064aac7728c4f006240b4024c007002606449e4806f01024aac1b5853716bd00c600993c9005653340188b2f03c2014a018c22b28ca01c401880908007004c00d815f006a000c0d7804909f204da024c007063e012c0ce401580920052025c0550586089a024d4cd15da01060f080d0802b001c01580130336187c0c8813715762be436c801500724aac9e48c4f15be2b444b38af28073001c00a801302be0c7c028819c802b001c009801b03360644772807702be1c7c18f8035037206740d78519002900d6003813f00560c7c09394e1033900ce73c8e7311aa39d2017c007005606444e386d924fe4482015c01b0055004e00d801300570e3c12f936b0ca6064a009c0070026060c13494cd2c3608ac0c8802b026e028401789bd15022be45798cfd01a100be003802b299a586c11580a1026e002409881912a721f84017925303f6475c0f08069074500be5d389bf16661a54026402b800e586c0c8850903060c0c336836b008206b4157802b0ca6064c18f813104c20db42cd8b87051e0904019402b800e0644b0d824103060c0c147958b0a1206b419582471e0a0dac33682af04c20fd40e681a502625334017819d06da166c0158033806a00cc17e802c805f001c0c8961b0482060c181828f2b1614240d6832b048e3c14336865906d601041fa81cd0526006c382851d00ae0bec0178b87005e00d6b0d818306060a3c36b8241299a08ac09881370066454410c901f046e2f2a019d4cd04562bb446f8b9915bd00be00381312c3606440c18303051e1b5c12094cd045626f493f91508027001c0c8961b2b16533400d81830096004c149821509a200cc0d3850904c602ec01a4013800e066c00e8012805700e40ba401b800e066c18e81930ec600ac0ce82d90b4a0794043802f1b4a0a840c8961b2cf2073c00d80490525021e0c183b08007000c12981ae80df001c0c892ab0dde1bc450d401b800e0644955801b00de0c74354819d0a9e06bcb3c958b03e5020600181f480f326f40f08aec80ef000c0e64015a99a042c02a84d704820052037c007063a0bac0c94069802200dc55994cd154a060c13185b90299019e0c88006806f001c1b782fd002200243e08037154a07840c88262806f001c12a951b0f7a43841b780092cb6088c00885790322098c0038191030207442e3803f1dca16045c3915906420c7c36082311f4900a60088a8a803f0604331857902ed005e181902c8027060c704400993421a02003c009011e1b8c0b18013000e047c0db86a90555001e0148139044600a400f808f0dca1b8c07780ab006e005cbdc8006806f024c07180b320aa04747e940298026002404786e70dc603bc01b80cf005207d4227824e806f513c08d4029803e001a009c013003e3c6c0aa92d9011d004e00f8f1b011e1b9c00482d12bce0c9c11e82d701be004c3728029025e080413a828d013a1dba014c01f2aea002416882d901da) (q (ReplayFast.packedGroup 6 0x67c18340318016006c5db8051156500be42c885b104a1f1cada402d8c4a173c0238412804b586c5e58c03299a16e45f74015802a04da010c63d00150056579961b004200b400a89fd0126088c06881c50016006c30f800915fa3f2c63d94cd009e2bb403f82690551008601680150126088c06881c50016006c004802104d2011c7e140218016034400a81c50126088c0048fcb0daa00b44fe861f00fe13ec7e14015804200540198024804f002c00d81e2804b586c56f800b0036001c57c8269008e034436a861f11be2b442b5866d005e009c55d4015ac362b7c01086f70daa002c00d861f0d66009400a803104d2011c01988df15a215ac2de40338016006c0d34031ac3600840128abb15be034436a800b0c3e18f457c86c112ce1bf456881c300ce01e2012d61b15be1b54005801b0c3e009457c8967034e2b42012d61b15be1b54005801b04d2011c005801b04d20d8c30f866d04ee09ccbbd85d30abe1824041865f041600948928293058e1332017c671000e5dec57c402dac362b7a010c00315f90066067800a8027158c14a8112801f061c0cc8d530b0620e444e87008017019cb0d819b001e26f450189e913f611d400989e11e9e15ac0054013ac36003c4fd89bd0336280c23a86d501fa27a44dc801304c6024c929822304a205841159101028e58a2009d61b001e26f40cd8a0301fa0a144e3830527de14249474011ac362f5a007c0e72c36004c36a800f002204cc0bc822b012204dc00c8a9d014e2f2a00cd61b0022003c09981790122078400981311796586c09b822b0daa05e435b82192e6e2c94182801925620db4bb88065030e160c0ec4019ac364fbc9604013ac36003c008813303362f5a007c0e715da0104b0d8adf001e066c009801595fa07a4068401381ce2bb4296800f06da066c182977100262bf2007d61b0022039c5768adf0a5a03440f0815b007e003c7c280151a35004600880211576586c0cd8afd01a20dbc36a8adf21a6039c1158aed03c20e8495887e51096237c00c8bc68043586c00880d115be066c57e8021060a039c57681e10a5a456c01640218022008402481368043586c0ad8093026e00bc74d802100123f3a017c1370022066c0b0961b04562a0457e80d115e62bb436a80a68023039c008402d83324f0200ec30500ca452c0944011ac3600440bc801d0a5a08ac006815b026e059410c94e90bba00c200ec0750023586c00886d501ce08ac00e81e12cfa04dc0158b251796086406089bf062a2a7496087bf016e1f84063402b83c214b4021915b01161604146876d02e2148200ec0e700221b54015801d177d00aeb0d8137178a01cc10c8bee803b0074008402985b602d200ec13701ce2fbc80f8219062a1efc3f0801d050a2cba00ec0b7018d0046b0d801101ce08ac0ad819b026e2f5c5fc852d03c2022c02d87e1173a626412b802e8023066c02f400d83ae1a5c34c947c800f001c015802d001a019c003861f0ce619d436a8137002226f44da803513f6494c40282b308fa30bc2d98371029500460068007026e00241118093005a019c33986750daa00cc0b78f4b000e003436a86750ce6019c016803300da0074816931108ba07ec36e86f70022038409b800905c2071401b804b0052084c5524033826e002411180930c3e17b402a825500ae018411685fb008a00cc2188d4f1a92017402681fb205a4c4438f80fb03ba016202ec4ff2c3608e2022c1370012088c04992ab1dca10d470b8fe704b203dc022846b062223cc409405784b6435c2df8793150240b4a9c813326222a7202acd4525563b9421a80568023003400381370012088c049802d00ce187c33186ef00aa01b49558ee5086a004402bce151f923f0c46a8fc480230024111809304aa01342df8131045a17ec28a801104b101563778663001a001c09b80090446024c016861f003a351402681310a2a3524008c4ff002100760068007026e00241118093005a187c0b68167009a3b5c00a801d1f823e8437c85fb1f9a14746ae404d801209549f3885b0f8e0c54024ca6501a100b60068067000e19cc01681370126088c0048fcb04420954024813700ce01b49558ee5086a386c7f78fe31fd203dc23585fb0622435c8e388128093236400e8b86805b001c015c01b0bda065a006c0070bda19c400680350cda019c00d86f7060600ac4e3830516ca4e7c9e08273002a446432e85791ab500ae00d83030abe0dac03389bd0cda1b5407c80670099003633686f701c204dc13e80070036187c33880490056586c1b5830300ae157c00682fd00aa05945e5836f026659fc02e400d800e006c30f86d500a62ccc592802d12ce2c74025800d165d01760e98bee80ab118c02e80070036187c33986c10b9e08648f787c30f7a1efc42b885f244a1f842f38055240e5c141df824b03ba062430091c5060d00ae003861f0056015e57986f70bda1b54b0d8adf12ce01ac568402b800e04dc360802b00ae08640b240578ce2012402981370036187c8f782250f7a17dc912816500ab47bc3e1885727ce19940b9961b02f2137c028c0a906050126336806716ca4e7c1b18273020a005451d8056805704dc336827d00ce001c00d861f0ce60124098813300a200ac02a8b6506c609cc082801500af4bac0af4055a6c22c92028c049026e0864b0d81331795) (ReplayFast.packedGroup 5 0x2c30f80b1006a0514011802d0066053200dc01b0291005e00d8016807f586c284403980360c0a01ad61b178900c600d961b054500beb0d89e8804b586c5e8401d80ce27ea007c46301c9001e00a8165000e04dc007800b2c36006c10c81790c3e033c023857f03ce014c40c830303f5003e00280f2800f586c0b28179002a05cc09b8153026600d2002c00f02ca019c00d8015001e00e400280250042001c2968bee800f586c09980070456022c44c943f06da0dbc5f7801d166500160e980048043586c5e54005801e00140018c02800b04dc0178005001e17b400a80670042095401c8133006100e600789fa8063002c04980670446005400483151f961efc02a87e102de0e8a017c00f02c9001609b961b005e0014592801b03cd00beb0d8179002a0dbcb818a9c800b0054016802f000a586c549402fac362db400a4005ac3605e400386c120921b54002823506da2c9454e8365060a032c2b28064805b586c5cb400fac3600540078179005a1b543608007007204dc3128219209200bc5498031100a0c4c17d803f172d00beb0d800f02f200b400380150d8204dc10c9049007200bc3328b1516ca025c87d836d05ba08d2017c015026e086431281d3005d00fe332800700fa1c742b2813a807304dc00d81a70036586c0078179005a001c00a86c10432412436a81e70063586c31281791512019c01c89c6805b006c0078015026e00b401981e70006586c54f8447165100b600a800f026e586c0168bd6805f586c115807c805b586c10c8625299a08ac960807c801f006c00a8137005a000c0998067001e00c44db802f034e278a017c015026e0864312856b005d00c600d80670432189433390e32056216c4e387c703ce0c3c0c589e2801f006c0338015005a04cc09b86250daa003c0f3896713c1003e00780070d82019c00a802d026604dc10c89c702ba41243e195df0111003e00d81a7000e1b040338015005a04cc09b82190c4a003c4e3815d20921f0c08088571105003e00a802d026604dc31281d3060a001c36a806712ce27745b293c106da003a00dc01b001500be332807c805b005409b802d000608642e080310c4a0864a9c85cf0db64794014831507a60f743de802f006f019c501402f8d8200dc35b830109c21a82016c015026e00c431282192a72173c35b8003005a00bc296803f21c602547fd86db07a60f7427b83150f7a010436080d3006d0106005801b17f22acc0628460807f005428181368063086409a402f805a189410c953902a6173c01790e31ff60f4c1ee94bb062a1f14412947f0a0a138401880379132217400386fb0bfa17fc24d8063045e))) (q (ReplayFast.packedGroup 4 0x6e00085790ac615ac14a803b03562c6a006c0010af2070c0898017052a158c0064011800a00940028bf3000e00440588003002a04cc0154011800a004a001c0050006301a007c001001e006400280110036301ca668bf2803700040038015000a00640098001001604dc30f8019004a2ff409982b302a62abc5d98285004e2cda009c06713fd004600080050032019c4ff8001003214b4012400f800204dc00c8015000a003c10c80251aa2019c4ff803f123d003e000801917f900269ae8c068003000c00086d50dae006c064400180220054007800102660072000c00f0026000c0088007002a300c00091a90011000600d8023175a06f405c80210be62ccc000866303b6084c5f74023804e0a14599402188ba06f426885f30af2005a004c1370022002411180931f9602bc00e40138022157c00980b0801f000c00581370c3e004400a8007008e08641fe88011132008436e855f016217ac0e880390226216c25a8223012616043e3800f061e0c5401b869309fa58a48ac4021802a004400581370006187c0148805041204c409980210046019c92940238016187c0e9803300ce00f2010c46127de2aca008c0030022008400a81370046002c2bc81d1002a04dc30f800700ce00bc23182b3029a0dac018810f006600b2011c2190daa) (q (ReplayFast.packedGroup 2 0x5400580130c3e04dc5fe8025056604cc557815319ce2eca004c06d0007000400c8005004a004c00286b50022002c09b861f00061bdc36a800f002a001c099800d02de59f400d80170fc20e848ab800917fa2abc00f8804802f15e400a81370f7e218c18a8017043208440198aa6801b004400a81330019) (ReplayFast.packedGroup 0 0x380010032001400480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39770 : (runProg 6 (evenMask 217) (s39770,get4 s39770 0) p39770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h98 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39770 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R Z7578 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4901 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R (R Z5860 u56 56) u114 114) u120 120),Z1814,Z1814⟩,⟨Z2637,(R Z6933 u80 80),Z2637,Z2637⟩⟩,⟨⟨Z185,Z3864,(R Z7739 u28 28),Z185⟩,⟨Z1079,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨(R Z1972 u98 98),Z6374,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u117 Z2863 117),(R Z7087 u98 98),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4212,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5515 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2154,Z6741,Z2154,Z2154⟩,⟨(R Z3235 u64 64),(R Z7270 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4664 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u91 Z1584 91),(R Z5693 u114 114),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2401,(R Z6835 u108 108),Z2401,Z2401⟩,⟨Z3473,(R (R Z7451 u28 28) u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,Z7603,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R Z5998 u98 98),Z1833,Z1833⟩,⟨Z2668,(R Z6961 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z268 u14 14),Z3895,(R (R Z7763 u28 28) u108 108),(R Z268 u14 14)⟩,⟨Z1118,(R (R Z5289 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z6498,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),Z7143,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4275 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1375 91),Z5544,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6767,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z683 78),(R Z4756 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5729 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R Z6861 u98 98),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3522,Z7490,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7641,(R u1 Z40 1)⟩,⟨(R u91 Z961 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1869 u108 108),Z6102,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6995 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4038 u56 56) u120 120),(R (R Z7813 u98 98) u108 108),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5350 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2056 u56 56),Z6594,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3029 57),Z7176,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4391,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1459,(R (R Z5605 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2295,Z6793,Z2295,Z2295⟩,⟨Z3373,Z7385,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),Z4815,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5767,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,Z6884,Z2488,Z2488⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,Z7700,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5172 u84 84) u114 114),Z1023,Z1023⟩,⟨Z1927,(R Z6218 u108 108),Z1927,Z1927⟩,⟨(R (R u117 Z2771 117) u125 125),Z7034,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4163 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,(R Z5380 u90 90),Z1193,Z1193⟩,⟨(R u57 Z2093 57),(R Z6716 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3200 126),Z7216,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z550,(R (R Z4543 u56 56) u120 120),Z550,Z550⟩,⟨(R u126 Z1530 126),(R (R Z5660 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),Z6813,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,(R Z7418 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z777,(R (R Z4856 u56 56) u120 120),Z777,Z777⟩,⟨Z1735,Z5822,Z1735,Z1735⟩,⟨Z2579,Z6900,Z2579,Z2579⟩,⟨Z3615,(R Z7541 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R Z7584 u108 108),(R u1 Z9 1)⟩,⟨Z859,(R Z5060 u84 84),Z859,Z859⟩,⟨Z1821,(R (R Z5872 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2645,(R (R Z6938 u80 80) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R Z191 u84 84),Z3874,(R (R (R Z7744 u28 28) u98 98) u108 108),(R Z191 u84 84)⟩,⟨Z1088,Z5225,Z1088,Z1088⟩,⟨(R Z1976 u98 98),Z6394,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2869,Z7094,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z363 71),(R Z4230 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5524,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2161,Z6748,Z2161,Z2161⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7283 u108 108),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z615,(R (R (R Z4684 u56 56) u114 114) u120 120),Z615,Z615⟩,⟨Z1589,Z5700,Z1589,Z1589⟩,⟨(R Z2426 u43 43),(R Z6843 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3500,(R (R Z7461 u80 80) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,Z7613,(R u65 Z28 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5105 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1837,(R Z6014 u108 108),Z1837,Z1837⟩,⟨Z2675,Z6976,Z2675,Z2675⟩⟩,⟨⟨Z286,(R Z3979 u84 84),(R Z7774 u98 98),Z286⟩,⟨Z1124,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z6518 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7150 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4291 u90 90) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),Z5550,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2253,Z6777,Z2253,Z2253⟩,⟨Z3326,Z7338,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4762 u84 84) u114 114),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1637,(R (R Z5735 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2451,Z6867,Z2451,Z2451⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7650 u28 28),(R u1 Z44 1)⟩,⟨Z974,(R (R Z5142 u84 84) u114 114),Z974,Z974⟩,⟨Z1893,Z6126,Z1893,Z1893⟩,⟨(R u117 Z2749 117),(R Z6999 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4123 u84 84),Z7825,(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5361 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,(R Z6626 u98 98),Z2067,Z2067⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7192 u28 28) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4419,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1470 u30 30),(R (R Z5629 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,(R Z6798 u98 98),Z2319,Z2319⟩,⟨Z3380,(R Z7399 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),Z4827,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5773,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6888,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3589,Z7517,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R (R Z7708 u98 98) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1936,(R Z6298 u80 80),Z1936,Z1936⟩,⟨(R u62 Z2792 62),Z7048,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R (R Z5397 u90 90) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2119 121),(R Z6721 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),(R Z7223 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z557,(R (R Z4579 u56 56) u120 120),Z557,Z557⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5665,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2362 62),Z6817,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R (R Z7426 u80 80) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z783,(R (R Z4865 u56 56) u120 120),Z783,Z783⟩,⟨Z1788,(R (R Z5836 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2585,Z6906,Z2585,Z2585⟩,⟨Z3620,(R Z7548 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R Z7590 u28 28),(R u1 Z15 1)⟩,⟨Z875,(R Z5066 u84 84),Z875,Z875⟩,⟨Z1825,Z5962,Z1825,Z1825⟩,⟨Z2655,Z6946,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5255 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z6418 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7105,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4246,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5529 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6752,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3293 126),(R Z7295 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4699 u56 56) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1594,Z5709,Z1594,Z1594⟩,⟨Z2430,Z6851,Z2430,Z2430⟩,⟨Z3506,(R Z7468 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7623 u108 108),(R u65 Z32 65)⟩,⟨Z924,(R (R Z5121 u84 84) u114 114),Z924,Z924⟩,⟨Z1850,Z6046,Z1850,Z1850⟩,⟨Z2682,Z6980,Z2682,Z2682⟩⟩,⟨⟨(R u78 Z290 78),Z4003,(R Z7800 u98 98),(R u78 Z290 78)⟩,⟨Z1128,(R (R Z5310 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z6542 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7158,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,(R Z4306 u90 90),Z440,Z440⟩,⟨(R (R u91 Z1392 91) u123 123),Z5570,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2257,(R Z6782 u80 80),Z2257,Z2257⟩,⟨Z3341,(R Z7356 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4771,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1650,(R Z5742 u114 114),Z1650,Z1650⟩,⟨Z2463,Z6872,Z2463,Z2463⟩,⟨Z3545,Z7498,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R Z7683 u108 108),(R u65 Z64 65)⟩,⟨Z982,(R Z5150 u84 84),Z982,Z982⟩,⟨(R u117 Z1900 117),(R Z6154 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2757 117),Z7007,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4139 u84 84),Z7835,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),(R Z6674 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7200 u80 80),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u91 Z525 91),Z4473,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1476,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1476,Z1476⟩,⟨Z2336,(R Z6802 u108 108),Z2336,Z2336⟩,⟨Z3386,(R Z7405 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4842,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R (R Z5780 u56 56) u120 120),Z1714,Z1714⟩,⟨(R u57 Z2522 57),Z6892,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,(R (R Z7523 u28 28) u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z161,Z3835,Z7718,Z161⟩,⟨(R u117 Z1056 117),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1950,(R Z6322 u80 80),Z1950,Z1950⟩,⟨Z2825,Z7062,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4182 u84 84),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5402 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z6727 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R Z7250 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4639 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1563,Z5670,Z1563,Z1563⟩,⟨(R u126 Z2382 126),Z6824,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,(R Z7437 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4880 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,(R Z5841 u114 114),Z1792,Z1792⟩,⟨Z2620,Z6920,Z2620,Z2620⟩,⟨Z3637,Z7558,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R Z7594 u28 28),(R u65 Z19 65)⟩,⟨Z879,(R Z5072 u84 84),Z879,Z879⟩,⟨Z1829,Z5978,Z1829,Z1829⟩,⟨(R Z2663 u123 123),Z6953,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,Z5267,Z1112,Z1112⟩,⟨(R u7 Z1993 7),Z6442,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z7123,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4259 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),(R Z5536 u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u107 Z2228 107),Z6757,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3306 126),(R Z7316 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4726 u56 56) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1603,Z5715,Z1603,Z1603⟩,⟨(R u107 Z2434 107),(R Z6857 u98 98),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3515,(R Z7476 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z7628 u108 108),(R u1 Z36 1)⟩,⟨(R Z942 u27 27),(R Z5128 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6062 u28 28),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6988 u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z296,Z4022,(R (R Z7808 u98 98) u108 108),Z296⟩,⟨(R u7 Z1137 7),(R Z5333 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z6562 u28 28),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7166,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4375,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1430 91),(R (R Z5584 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2261,(R Z6787 u80 80),Z2261,Z2261⟩,⟨Z3355,(R Z7372 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4789 u90 90),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1659,Z5761,Z1659,Z1659⟩,⟨(R Z2477 u64 64),Z6877,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,Z7506,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3782,(R Z7692 u28 28),(R Z87 u98 98)⟩,⟨(R Z992 u28 28),(R Z5156 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1914 117),Z6182,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7023 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4150 u84 84),(R Z7844 u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5375 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),(R Z6698 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7207 u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z4504 u56 56) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1495 u125 125),Z5653,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6808 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,(R Z7409 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z4848,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z5788,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6896,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3610,(R Z7529 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z166,Z3860,(R Z7728 u108 108),Z166⟩,⟨(R u117 Z1067 117),(R Z5197 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z6358,Z1959,Z1959⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z7078 u80 80) u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2140,Z6734,Z2140,Z2140⟩,⟨Z3231,Z7258,Z3231,Z3231⟩⟩,⟨⟨Z580,(R Z4649 u114 114),Z580,Z580⟩,⟨(R u91 Z1580 91),(R Z5687 u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6831 u98 98),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3469,(R (R Z7447 u28 28) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),Z4888,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5851 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2630,Z6926,Z2630,Z2630⟩,⟨Z3645,Z7564,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,Z7581,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z4902 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R (R (R Z5861 u56 56) u114 114) u120 120),Z1818,Z1818⟩,⟨Z2640,(R Z6934 u80 80),Z2640,Z2640⟩⟩,⟨⟨(R Z188 u84 84),Z3866,(R (R Z7741 u28 28) u98 98),(R Z188 u84 84)⟩,⟨Z1080,(R Z5206 u90 90),Z1080,Z1080⟩,⟨(R Z1973 u98 98),Z6379,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u117 Z2864 117),Z7088,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4215,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1253 57),(R (R Z5518 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2157,Z6743,Z2157,Z2157⟩,⟨Z3245,Z7273,Z3245,Z3245⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R (R Z4681 u56 56) u114 114) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u91 Z1585 91),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2404,Z6837,Z2404,Z2404⟩,⟨Z3475,(R Z7454 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,(R Z7605 u98 98),(R u65 Z24 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5086 u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1834,Z6002,Z1834,Z1834⟩,⟨Z2669,Z6965,Z2669,Z2669⟩⟩,⟨⟨(R Z269 u14 14),(R Z3903 u84 84),(R (R Z7764 u28 28) u108 108),(R Z269 u14 14)⟩,⟨Z1119,(R Z5292 u114 114),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R Z6502 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z7145 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4283 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1378 91),(R Z5545 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6771 u98 98),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3321,(R Z7333 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z684 78),(R Z4757 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5730,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6862 u98 98),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,(R Z7491 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7646 u28 28),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z5136 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6114,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6996 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4039 u56 56) u120 120),(R Z7815 u98 98),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5353 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,(R Z6602 u98 98),Z2057,Z2057⟩,⟨Z3071,Z7181,Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4399 u114 114),Z493,Z493⟩,⟨Z1461,(R Z5611 u114 114),Z1461,Z1461⟩,⟨Z2310,Z6794,Z2310,Z2310⟩,⟨Z3375,Z7390,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4816,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5768 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u108 108),Z6885,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3568,(R Z7514 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,Z7703,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1044,Z1044⟩,⟨Z1928,Z6226,Z1928,Z1928⟩,⟨Z2772,(R Z7038 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4166 u84 84) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,(R Z5390 u90 90),Z1199,Z1199⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6717,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z551,Z4559,Z551,Z551⟩,⟨(R u126 Z1535 126),Z5661,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),(R Z6814 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,(R (R Z7419 u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z779 u14 14),Z4858,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1736,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1736,Z1736⟩,⟨Z2581,Z6903,Z2581,Z2581⟩,⟨Z3616,(R (R Z7542 u98 98) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,Z7586,(R u1 Z12 1)⟩,⟨Z864,(R Z5061 u84 84),Z864,Z864⟩,⟨Z1822,Z5947,Z1822,Z1822⟩,⟨Z2646,(R Z6939 u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z192 u84 84),Z3875,(R (R Z7746 u28 28) u98 98),(R Z192 u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5232 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨(R Z2876 u120 120),Z7096,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4241 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z5525,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2162,(R Z6749 u80 80),Z2162,Z2162⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7288 u108 108),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4686 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1590 91),(R (R Z5705 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2427 u43 43),(R (R Z6844 u28 28) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3501,(R (R Z7463 u80 80) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R Z7614 u108 108),(R u65 Z29 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5107 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1838,Z6022,Z1838,Z1838⟩,⟨Z2676,Z6977,Z2676,Z2676⟩⟩,⟨⟨(R u78 Z287 78),Z3983,(R Z7792 u108 108),(R u78 Z287 78)⟩,⟨Z1125,(R Z5301 u114 114),Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z6526,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7153,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5563 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2254,(R Z6779 u80 80),Z2254,Z2254⟩,⟨Z3328,(R Z7339 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1639,Z5736,Z1639,Z1639⟩,⟨Z2454,Z6868,Z2454,Z2454⟩,⟨Z3530,Z7495,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7661 u98 98),(R u1 Z45 1)⟩,⟨Z976,(R (R (R Z5145 u56 56) u84 84) u120 120),Z976,Z976⟩,⟨(R Z1894 u53 53),(R Z6130 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2751 117),(R Z7000 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4126 u84 84) u90 90),(R Z7827 u108 108),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5363 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R Z6638 u108 108),Z2069,Z2069⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7195 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4447 u114 114),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1471 u30 30),(R Z5632 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z6799,Z2320,Z2320⟩,⟨Z3382,(R Z7400 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4835 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6889,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3591,(R Z7518 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,Z7713,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R Z5181 u84 84) u114 114),Z1051,Z1051⟩,⟨Z1937,(R Z6306 u80 80),Z1937,Z1937⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7049 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5398 u90 90),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6723 u98 98),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3205 126),Z7227,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z559,Z4582,Z559,Z559⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5666 u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2365 62),Z6818,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R Z7427 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z811,Z4866,Z811,Z811⟩,⟨(R Z1789 u43 43),Z5837,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2586,Z6911,Z2586,Z2586⟩,⟨Z3632,Z7550,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R Z7591 u28 28),(R u1 Z16 1)⟩,⟨Z876,(R (R Z5067 u84 84) u114 114),Z876,Z876⟩,⟨Z1826,Z5966,Z1826,Z1826⟩,⟨Z2658,Z6947,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R Z7752 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z5258,Z1104,Z1104⟩,⟨(R u7 Z1987 7),Z6422,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z7108 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4250,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1312 u28 28),Z5530,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2187 u98 98),Z6753,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3294 126),(R Z7301 u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4722 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1595,Z5710,Z1595,Z1595⟩,⟨Z2431,(R Z6852 u108 108),Z2431,Z2431⟩,⟨Z3509,(R Z7469 u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z7624,(R u65 Z33 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1851,Z6050,Z1851,Z1851⟩,⟨Z2686,Z6981,Z2686,Z2686⟩⟩,⟨⟨(R u78 Z291 78),Z4006,(R Z7801 u98 98),(R u78 Z291 78)⟩,⟨Z1129,(R (R Z5311 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z6550 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7163 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z456,(R Z4310 u90 90),Z456,Z456⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z5574 u56 56) u114 114) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2258,(R (R Z6783 u28 28) u80 80),Z2258,Z2258⟩,⟨Z3351,(R Z7357 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4778 u114 114),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5744 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2467,(R Z6874 u108 108),Z2467,Z2467⟩,⟨Z3546,Z7499,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R (R Z7689 u28 28) u98 98),(R u65 Z66 65)⟩,⟨Z983,(R (R Z5151 u84 84) u114 114),Z983,Z983⟩,⟨(R u117 Z1903 117),Z6162,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2758 117),(R Z7014 u98 98),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4144 u84 84),(R Z7837 u108 108),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5371 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,Z6682,Z2078,Z2078⟩,⟨(R (R Z3121 u108 108) u123 123),Z7202,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u107 Z526 107),Z4475,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1484,(R (R Z5644 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2339,Z6803,Z2339,Z2339⟩,⟨Z3388,(R Z7406 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z4843 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,Z5782,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6893 u98 98),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3606,(R Z7524 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z162,Z3854,(R Z7723 u108 108),Z162⟩,⟨(R u117 Z1058 117),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,(R (R Z6334 u80 80) u108 108),Z1952,Z1952⟩,⟨Z2842,(R (R Z7074 u80 80) u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R Z4186 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6729,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z7252 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4640 u56 56) u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1574 u27 27),Z5671,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6825 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3443,(R Z7442 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z825 1),(R Z4883 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1793 107),(R (R Z5844 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2623,(R Z6922 u28 28),Z2623,Z2623⟩,⟨Z3641,Z7559,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R Z7595 u28 28),(R u65 Z20 65)⟩,⟨Z880,(R (R Z5075 u84 84) u90 90),Z880,Z880⟩,⟨Z1830,Z5986,Z1830,Z1830⟩,⟨(R Z2664 u123 123),(R Z6955 u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R Z7760 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,(R Z5271 u114 114),Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z6450,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7126,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4263 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1370 91),Z5537,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2230 107),(R Z6760 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3315 u120 120),Z7320,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z641,(R (R Z4727 u56 56) u120 120),Z641,Z641⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨Z2435,(R Z6858 u98 98),Z2435,Z2435⟩,⟨Z3517,(R (R Z7479 u80 80) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,Z7630,(R u1 Z37 1)⟩,⟨(R Z943 u27 27),(R Z5131 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6079,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6990,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4023,(R Z7809 u98 98),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R Z6566 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7168 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4379,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1439,(R (R Z5585 u56 56) u120 120),Z1439,Z1439⟩,⟨Z2262,(R Z6788 u80 80),Z2262,Z2262⟩,⟨Z3357,(R Z7375 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z705,(R (R Z4793 u90 90) u114 114),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5762 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),(R Z6879 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3551,(R Z7508 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3783,(R (R Z7693 u28 28) u108 108),Z88⟩,⟨(R Z994 u28 28),(R Z5165 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1919,Z6190,Z1919,Z1919⟩,⟨(R (R u117 Z2767 117) u125 125),Z7024,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4151 u84 84),Z7846,(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5376 u90 90) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),Z6702,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3181 62),Z7210,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z546,Z4515,Z546,Z546⟩,⟨(R Z1496 u125 125),Z5655,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6810 u98 98),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,(R Z7412 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),Z4849,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5817 u114 114),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6897 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3611,Z7534,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z178,Z3861,(R Z7735 u28 28),Z178⟩,⟨Z1070,(R Z5198 u90 90),Z1070,Z1070⟩,⟨Z1965,Z6359,Z1965,Z1965⟩,⟨(R Z2850 u56 56),(R Z7080 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4203,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1235,Z1235⟩,⟨Z2147,Z6735,Z2147,Z2147⟩,⟨(R Z3232 u64 64),(R Z7265 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z586,(R Z4651 u114 114),Z586,Z586⟩,⟨Z1581,(R (R Z5690 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u126 Z2391 126),Z6832,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,(R (R Z7448 u28 28) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4891 u56 56) u114 114) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),Z5852,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2632,Z6929,Z2632,Z2632⟩,⟨Z3647,Z7567,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7582,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4903,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5866 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2642,(R Z6935 u80 80),Z2642,Z2642⟩⟩,⟨⟨Z189,Z3868,(R (R Z7742 u28 28) u98 98),Z189⟩,⟨Z1082,(R Z5207 u90 90),Z1082,Z1082⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,⟨(R u117 Z2865 117),Z7090,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4223,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5519,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2159,(R Z6744 u108 108),Z2159,Z2159⟩,⟨Z3257,(R Z7274 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R (R Z4682 u56 56) u114 114) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u91 Z1586 91),(R Z5696 u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2411,(R (R Z6840 u28 28) u98 98),Z2411,Z2411⟩,⟨Z3491,(R (R Z7457 u80 80) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7607 u98 98),(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5087 u84 84) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1835,Z6010,Z1835,Z1835⟩,⟨Z2670,Z6969,Z2670,Z2670⟩⟩,⟨⟨Z270,Z3931,(R (R Z7765 u28 28) u108 108),Z270⟩,⟨Z1121,(R (R Z5295 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z6506,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z7147 u98 98),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4286 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1379 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6773,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3322,(R Z7335 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z685 78),(R Z4758 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1633,Z5731,Z1633,Z1633⟩,⟨(R u107 Z2444 107),Z6864,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3525,Z7492,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R Z7647 u28 28),(R u1 Z42 1)⟩,⟨Z971,(R Z5138 u84 84),Z971,Z971⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u117 Z2746 117),(R (R Z6997 u28 28) u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4042,(R Z7817 u98 98),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5356 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R (R Z6614 u98 98) u108 108),Z2058,Z2058⟩,⟨(R Z3092 u64 64),Z7182,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4411 u56 56) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1464,(R (R Z5614 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2316,Z6795,Z2316,Z2316⟩,⟨Z3376,(R Z7393 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),Z4819,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6886 u80 80),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3569,Z7515,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R Z7705 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5176 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1930,Z6286,Z1930,Z1930⟩,⟨(R u62 Z2789 62),Z7040,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4167 u84 84) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z6718,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3202 126),Z7220,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z553,(R Z4567 u114 114),Z553,Z553⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5662,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 Z2356 62),Z6815,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,(R Z7421 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z780 u14 14),Z4861,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1765,(R (R Z5829 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2582,Z6904,Z2582,Z2582⟩,⟨Z3618,(R Z7544 u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R Z7588 u28 28),(R u1 Z13 1)⟩,⟨Z866,(R Z5062 u84 84),Z866,Z866⟩,⟨Z1823,Z5954,Z1823,Z1823⟩,⟨Z2649,(R Z6940 u80 80),Z2649,Z2649⟩⟩,⟨⟨Z194,Z3876,(R (R Z7747 u28 28) u98 98),Z194⟩,⟨(R Z1101 u30 30),(R Z5241 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),(R Z6410 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R Z7097 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4243 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5526 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6750,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7290,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4690 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1591 91),(R (R Z5706 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2428 107),(R Z6846 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,(R (R (R Z7464 u80 80) u98 98) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7615,(R u65 Z30 65)⟩,⟨Z917,(R Z5108 u84 84),Z917,Z917⟩,⟨Z1841,Z6026,Z1841,Z1841⟩,⟨Z2680,(R Z6978 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z288 78),(R Z3986 u90 90),(R Z7798 u98 98),(R u78 Z288 78)⟩,⟨Z1126,(R Z5302 u114 114),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z6530,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7154 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5566 u114 114),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2255,(R Z6780 u80 80),Z2255,Z2255⟩,⟨Z3333,Z7347,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z696 78),(R Z4766 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1641,(R (R (R Z5740 u56 56) u114 114) u120 120),Z1641,Z1641⟩,⟨Z2459,Z6869,Z2459,Z2459⟩,⟨Z3531,Z7496,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7665 u98 98),(R u65 Z62 65)⟩,⟨Z977,(R Z5147 u84 84),Z977,Z977⟩,⟨(R Z1895 u53 53),(R Z6138 u98 98),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2752 117),Z7003,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4127 u84 84) u90 90),(R Z7828 u108 108),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5365 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z6646,Z2071,Z2071⟩,⟨Z3115,(R Z7197 u80 80),Z3115,Z3115⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4459 u56 56) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,Z6800,Z2332,Z2332⟩,⟨Z3384,(R (R Z7403 u80 80) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),Z4838,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u98 98),(R Z5777 u114 114),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2507,Z6890,Z2507,Z2507⟩,⟨Z3593,Z7519,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7714 u108 108),Z141⟩,⟨(R u117 Z1053 117),(R (R Z5182 u84 84) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,(R Z6307 u80 80),Z1942,Z1942⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7051,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6725,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3206 126),Z7243,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,Z4587,Z561,Z561⟩,⟨Z1553,Z5667,Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z6822,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,(R Z7428 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z814 1),Z4867,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z5838 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,(R Z6913 u108 108),Z2613,Z2613⟩,⟨Z3633,Z7552,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z7592 u28 28),(R u1 Z17 1)⟩,⟨Z877,(R (R (R Z5070 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1827,(R Z5970 u80 80),Z1827,Z1827⟩,⟨(R Z2660 u123 123),Z6948,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7754 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5262 u114 114),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6430,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),Z7112,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,Z4251,Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),Z5532,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6754 u28 28),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 Z3302 126),Z7308,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4723 u56 56) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1597 91),(R Z5711 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u107 Z2432 107),Z6854,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3510,(R (R Z7470 u80 80) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7625,(R u65 Z34 65)⟩,⟨Z940,(R Z5125 u84 84),Z940,Z940⟩,⟨Z1854,Z6055,Z1854,Z1854⟩,⟨(R Z2689 u56 56),Z6985,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z292,Z4010,(R Z7803 u98 98),Z292⟩,⟨(R u7 Z1132 7),Z5312,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z6554 u28 28) u108 108),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7164,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4311 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1426 91),(R Z5576 u114 114),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2259,(R (R Z6785 u80 80) u98 98),Z2259,Z2259⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z4781 u56 56) u120 120),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z5750 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2472,Z6875,Z2472,Z2472⟩,⟨Z3547,(R Z7502 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨Z986,(R (R (R Z5154 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨(R u117 Z1905 117),(R Z6174 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),Z7016,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4146 u84 84),(R Z7838 u108 108),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5372 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),(R Z6690 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7203,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4485,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1485,(R (R Z5650 u56 56) u120 120),Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z6804,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,(R (R Z7407 u80 80) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4846 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,(R (R Z5786 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R Z7526 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z163,Z3858,Z7725,Z163⟩,⟨(R u117 Z1062 117),(R Z5192 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1953,(R Z6342 u80 80),Z1953,Z1953⟩,⟨Z2843,(R Z7075 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R Z4187 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R (R Z5406 u90 90) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7253 u28 28) u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z574,Z4642,Z574,Z574⟩,⟨(R Z1578 u27 27),(R Z5681 u114 114),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 Z2386 126),Z6827,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R (R Z7444 u28 28) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4886 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1794,Z5846,Z1794,Z1794⟩,⟨Z2625,Z6923,Z2625,Z2625⟩,⟨Z3642,(R Z7561 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨Z882,(R (R Z5078 u84 84) u90 90),Z882,Z882⟩,⟨Z1831,(R Z5990 u28 28),Z1831,Z1831⟩,⟨(R Z2665 u123 123),Z6957,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R Z7761 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5274 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6486,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z7132 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u107 Z2233 107),Z6762,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z644,(R Z4751 u84 84),Z644,Z644⟩,⟨Z1614,Z5725,Z1614,Z1614⟩,⟨Z2437,(R (R Z6859 u98 98) u108 108),Z2437,Z2437⟩,⟨Z3519,(R (R Z7484 u80 80) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,Z7638,(R u1 Z38 1)⟩,⟨(R u91 Z954 91),(R (R Z5132 u84 84) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1867 u98 98),(R Z6086 u108 108),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6992 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4027 u114 114),(R Z7810 u98 98),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5346 u90 90) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),Z6574,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),Z7170,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4382,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5586,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),(R (R Z6789 u80 80) u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R Z5765 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),Z6881,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R Z7695 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z995 u28 28),(R (R Z5166 u84 84) u114 114),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1924,Z6198,Z1924,Z1924⟩,⟨(R (R u117 Z2769 117) u125 125),Z7026,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4161 u84 84),(R Z7849 u108 108),(R u71 Z324 71)⟩,⟨Z1182,(R Z5377 u90 90),Z1182,Z1182⟩,⟨Z2083,Z6710,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z7211 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z547,Z4523,Z547,Z547⟩,⟨(R Z1497 u125 125),Z5656,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2347 u125 125),Z6811,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3417,(R (R Z7413 u28 28) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z764,Z4852,Z764,Z764⟩,⟨Z1732,(R (R Z5820 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2572,Z6898,Z2572,Z2572⟩,⟨Z3613,Z7537,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,Z3862,(R Z7736 u28 28),Z180⟩,⟨Z1076,(R Z5201 u90 90),Z1076,Z1076⟩,⟨Z1966,(R Z6362 u28 28),Z1966,Z1966⟩,⟨(R Z2851 u53 53),Z7082,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z340 7),Z4207,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2149,Z6737,Z2149,Z2149⟩,⟨(R Z3233 u64 64),(R Z7267 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4662 u56 56) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1582,Z5691,Z1582,Z1582⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6833,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3471,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R Z4893 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2634,Z6930,Z2634,Z2634⟩,⟨Z3649,(R Z7568 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7583,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5057 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5867 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2643,(R (R Z6936 u28 28) u80 80),Z2643,Z2643⟩⟩,⟨⟨(R Z190 u84 84),Z3873,(R (R Z7743 u28 28) u98 98),(R Z190 u84 84)⟩,⟨Z1083,Z5224,Z1083,Z1083⟩,⟨(R Z1975 u98 98),(R Z6386 u108 108),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u117 Z2866 117),Z7093,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4227,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5522,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2160,Z6746,Z2160,Z2160⟩,⟨(R (R Z3258 u123 123) u125 125),Z7275,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z599,(R (R (R Z4683 u56 56) u114 114) u120 120),Z599,Z599⟩,⟨Z1588,(R (R Z5699 u56 56) u120 120),Z1588,Z1588⟩,⟨(R Z2423 u43 43),(R Z6841 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,(R Z7459 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R (R Z7608 u98 98) u108 108),(R u65 Z26 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5104 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1836,Z6011,Z1836,Z1836⟩,⟨Z2674,(R Z6972 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z284 78),(R Z3978 u84 84),(R Z7766 u28 28),(R u78 Z284 78)⟩,⟨Z1123,(R Z5298 u114 114),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z6514,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R (R Z7148 u98 98) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4290 u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1381 91),Z5549,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6774,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3323,Z7337,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z686 78),(R Z4761 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1634,(R Z5732 u114 114),Z1634,Z1634⟩,⟨(R u107 Z2446 107),(R Z6865 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3527,(R Z7493 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7649 u28 28),(R u1 Z43 1)⟩,⟨Z973,(R Z5141 u84 84),Z973,Z973⟩,⟨Z1873,Z6122,Z1873,Z1873⟩,⟨(R u117 Z2748 117),(R Z6998 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z310 7),Z4046,(R Z7823 u108 108),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R Z6622 u98 98),Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7188 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4414,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1469 u30 30),Z5615,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,(R Z6796 u28 28),Z2318,Z2318⟩,⟨Z3378,(R Z7398 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4823 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6887,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3570,Z7516,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R Z7707 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1048 u53 53),(R (R Z5178 u84 84) u114 114),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1931,(R Z6294 u80 80),Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z7042,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4172 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R Z5395 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),Z6720,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3203 126),Z7221,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z555,(R (R Z4578 u56 56) u120 120),Z555,Z555⟩,⟨(R u126 Z1541 126),Z5664,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),Z6816,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R (R Z7424 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z782 u14 14),(R Z4862 u114 114),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1787 u43 43),(R (R Z5835 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2584,Z6905,Z2584,Z2584⟩,⟨Z3619,Z7547,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R (R Z7589 u28 28) u98 98),(R u1 Z14 1)⟩,⟨Z868,(R Z5063 u84 84),Z868,Z868⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨Z2652,(R (R Z6942 u80 80) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R Z7749 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5244 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),Z6414,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7102,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4244 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5527,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2185 u108 108),Z6751,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3291 126),(R Z7293 u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4691 u114 114),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1592 91),Z5707,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,(R Z6847 u28 28),Z2429,Z2429⟩,⟨Z3505,(R (R Z7466 u80 80) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,Z7618,(R u65 Z31 65)⟩,⟨Z921,(R (R (R Z5112 u56 56) u84 84) u120 120),Z921,Z921⟩,⟨Z1844,Z6030,Z1844,Z1844⟩,⟨Z2681,Z6979,Z2681,Z2681⟩⟩,⟨⟨Z289,Z3994,(R (R Z7799 u98 98) u108 108),Z289⟩,⟨Z1127,(R (R Z5304 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R (R Z6538 u28 28) u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7156,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z436,(R (R (R Z4304 u56 56) u90 90) u120 120),Z436,Z436⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5569 u56 56) u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2256,(R Z6781 u80 80),Z2256,Z2256⟩,⟨Z3337,Z7348,Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4768 u90 90),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1643,(R Z5741 u114 114),Z1643,Z1643⟩,⟨Z2461,(R Z6870 u108 108),Z2461,Z2461⟩,⟨Z3534,(R Z7497 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7674 u108 108),(R u65 Z63 65)⟩,⟨Z980,(R Z5149 u84 84),Z980,Z980⟩,⟨(R Z1897 u53 53),Z6146,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2755 117),(R Z7005 u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4138 u84 84),(R Z7833 u108 108),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z5367 u90 90) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,Z6666,Z2074,Z2074⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7198 u80 80) u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u91 Z522 91),Z4469,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1475,Z5636,Z1475,Z1475⟩,⟨Z2334,Z6801,Z2334,Z2334⟩,⟨Z3385,(R Z7404 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),Z4839,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,(R Z5778 u114 114),Z1713,Z1713⟩,⟨(R u57 Z2509 57),(R Z6891 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,Z7520,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z160,Z3833,Z7715,Z160⟩,⟨Z1054,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1054,Z1054⟩,⟨Z1949,(R (R Z6310 u28 28) u80 80),Z1949,Z1949⟩,⟨(R u126 Z2818 126),Z7056,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z5401 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6726,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3207 126),(R Z7244 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z564,(R Z4627 u114 114),Z564,Z564⟩,⟨Z1557,(R (R Z5669 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z6823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R (R Z7434 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z817 1),(R Z4877 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R (R (R Z5840 u56 56) u114 114) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2619,Z6919,Z2619,Z2619⟩,⟨Z3635,(R Z7557 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R (R Z7593 u28 28) u108 108),(R u1 Z18 1)⟩,⟨Z878,(R Z5071 u84 84),Z878,Z878⟩,⟨Z1828,Z5974,Z1828,Z1828⟩,⟨(R Z2661 u123 123),Z6952,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R Z7757 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5265 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z6434 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z7113,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4258 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),Z5535,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2226 107),(R Z6756 u98 98),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3303 126),Z7314,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4724 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1598 91),(R (R Z5714 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2433 107),(R Z6856 u98 98),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3512,(R (R Z7475 u80 80) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7627 u108 108),Z35⟩,⟨(R Z941 u27 27),(R Z5127 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1863,Z6058,Z1863,Z1863⟩,⟨Z2700,Z6986,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z293 78),Z4018,(R Z7806 u98 98),(R u78 Z293 78)⟩,⟨(R u7 Z1135 7),(R Z5330 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R (R Z6555 u28 28) u108 108),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7165,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z467 78),Z4371,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1427 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2260,(R Z6786 u80 80),Z2260,Z2260⟩,⟨Z3353,Z7365,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z703 78),Z4783,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1658 u80 80),(R (R Z5751 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2475 u64 64),Z6876,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3548,(R Z7504 u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R Z7691 u28 28),(R u65 Z69 65)⟩,⟨Z989,(R Z5155 u84 84),Z989,Z989⟩,⟨(R u117 Z1911 117),Z6178,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),Z7017,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4147 u84 84),(R Z7843 u108 108),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5374 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R Z6694 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7204,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4487,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1487,(R (R Z5651 u56 56) u120 120),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z6807,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,(R Z7408 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),Z4847,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R (R Z5787 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R (R Z7527 u28 28) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z164,Z3859,(R Z7727 u108 108),Z164⟩,⟨(R u117 Z1064 117),(R Z5195 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7077 u80 80),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5407 u90 90) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2138,(R Z6733 u80 80),Z2138,Z2138⟩,⟨Z3211,(R Z7255 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z575,Z4647,Z575,Z575⟩,⟨(R Z1579 u27 27),(R (R Z5684 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2388 126),(R Z6829 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R (R Z7446 u28 28) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),Z4887,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),(R (R Z5850 u56 56) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2626,Z6925,Z2626,Z2626⟩,⟨Z3644,(R Z7562 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7601 u108 108),(R u65 Z22 65)⟩,⟨Z887,(R (R Z5081 u84 84) u90 90),Z887,Z887⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨Z2666,Z6960,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3886,(R Z7762 u28 28),Z247⟩,⟨Z1115,Z5276,Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z6494 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7135 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4274 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),Z5541,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6764 u80 80),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3318,Z7326,Z3318,Z3318⟩⟩,⟨⟨Z651,(R (R Z4752 u84 84) u90 90),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5726 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6860 u98 98),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,(R Z7486 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R Z7639 u108 108),(R u1 Z39 1)⟩,⟨(R u91 Z958 91),(R Z5133 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6094,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6993 u28 28) u98 98),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z305 7),Z4030,(R (R Z7812 u98 98) u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R Z6586 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),Z7172,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4383,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1447,(R (R Z5595 u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2266 u43 43),(R Z6791 u80 80),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3372,(R Z7384 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4797 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5766,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2482,Z6883,Z2482,Z2482⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R Z7696 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u28 28),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1925,Z6206,Z1925,Z1925⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7032 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4162 u84 84),(R Z7851 u108 108),(R u71 Z325 71)⟩,⟨Z1187,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1187,Z1187⟩,⟨(R u57 Z2089 57),Z6713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7215,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4541 u56 56) u120 120),Z548,Z548⟩,⟨(R Z1498 u125 125),(R Z5657 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2348,Z6812,Z2348,Z2348⟩,⟨Z3420,(R Z7416 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z775,(R Z4853 u114 114),Z775,Z775⟩,⟨Z1734,Z5821,Z1734,Z1734⟩,⟨Z2576,Z6899,Z2576,Z2576⟩,⟨Z3614,(R Z7539 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z182,Z3863,(R (R Z7737 u28 28) u108 108),Z182⟩,⟨Z1077,(R (R Z5202 u90 90) u114 114),Z1077,Z1077⟩,⟨(R Z1971 u98 98),(R Z6370 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u117 Z2862 117),Z7084,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4211,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R Z5417 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,(R Z6740 u98 98),Z2151,Z2151⟩,⟨(R Z3234 u64 64),(R (R Z7268 u98 98) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4663 u56 56) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1583,Z5692,Z1583,Z1583⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6834,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3472,(R (R Z7450 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4895 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),(R Z5856 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2635,Z6931,Z2635,Z2635⟩,⟨Z3651,Z7572,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39770 ok39770)
