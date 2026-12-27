import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s40222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 104465953177622) (lf 57349)) (node (lf 11068532859376786292772) (lf 8634085116382599184408) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713566560397) (lf 123157516910646) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609002) (lf 1103496267310956556) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 909828291207708714) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 1053947873035026472) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 116561655005256) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 16845832224) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 1026920777309929483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389105) (lf 123156845821996) (lf 106115691389105) (lf 106115691389105)) (node (lf 1794139) (lf 8486484164185122619456) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 134703329247300) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476983971) (lf 7527046284777389129752) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278210) (lf 1035927976698888244) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 123710025179345) (lf 9371981929517390020684) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 7305604284502109274124) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3440987) (lf 972867685371379744) (lf 1204363)) (node (lf 846773498580074636) (lf 1008900880973791272) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 8412616117599299239990) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 1103489670777962516) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433745) (lf 10200743943) (lf 999906881764573252) (lf 1433745)) (node (lf 105015777091763) (lf 1035944469373550632) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400518164) (lf 119860995244116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2040053) (lf 138001058660388) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 15435874315) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 7822320301741961707564) (lf 14161584323) (lf 14161584323)) (node (lf 1126021967331868826) (lf 8043699260418551283784) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249018049) (lf 1130514569895690302) (lf 17249018049) (lf 17249018049))) (node (node (lf 125905692565667) (lf 1035911484024455192) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 954868679756480564) (lf 14564270279) (lf 14564270279)) (node (lf 15772475619) (lf 9150611997831264501844) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 7010528436916257636364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1351813) (lf 3457381) (lf 828759099465662500) (lf 1351813)) (node (lf 11745452199) (lf 128649974415400) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 8634031089679745056822) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718383) (lf 16845832214) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187981) (lf 136348770959400) (lf 1187981) (lf 1187981)) (node (lf 1116998273120780440) (lf 1144039658134208552) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135254830104774) (lf 136354475212896) (lf 135254830104774) (lf 135254830104774)) (node (lf 2023655) (lf 138001058676774) (lf 2023655) (lf 2023655))) (node (node (lf 103364428988556) (lf 1144024264971190283) (lf 103364428988556) (lf 103364428988556)) (node (lf 97926090784102505085681668) (lf 8412670155297269645356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913288357932668928030) (lf 8634085142770878251080) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178765) (lf 1130525565817438282) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1008918473160097844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 125909316706469) (lf 9150639022727563657306) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 6493992585651732906004) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13423018116) (lf 3285391) (lf 7305703377987562766374) (lf 13423018116)) (node (lf 11215908654132681310224) (lf 13690830888) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085524113) (lf 9371972910223507357750) (lf 123709085524113) (lf 123709085524113)) (node (lf 958547) (lf 134702523695130) (lf 958547) (lf 958547))) (node (node (lf 945853788618653843) (lf 1144008871808172043) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 140200686117039) (lf 100067101294636) (lf 140200686117039) (lf 140200686117039)) (node (lf 14564368537) (lf 9150485886046581620800) (lf 14564368537) (lf 14564368537)) (node (lf 2056427) (lf 1130517867088445482) (lf 2056427) (lf 2056427))) (node (node (lf 122058542669978) (lf 1117015862219309152) (lf 122058542669978) (lf 122058542669978)) (node (lf 7822338331541218279556) (lf 8486529189186280128556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 9371900864724097204300) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 828743704692031500) (lf 3162391) (lf 3162391))) (node (node (lf 10994736874783047434250) (lf 9150485864056349065240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 1026943867054456884) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 9372063010803357253738) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 7674728321559367811092) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3342673) (lf 765696601867157530) (lf 286727)) (node (lf 97318390292645) (lf 9150611964845915668504) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968260748) (lf 136351656640566) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411962027) (lf 134700106694676) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11610988677) (lf 3441021) (lf 909828291610361904) (lf 11610988677)) (node (lf 1387172460461703188) (lf 1026930672914726952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972369429) (lf 126457259802696) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 138002265882656) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 13690830855) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151800) (lf 136350985551916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 52232909840411) (lf 8634085138372831739968) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 138002266783818) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235113123) (lf 8412490000317058220056) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 13422362676) (lf 48933703852103) (lf 48933703852103)) (node (lf 140752589668568) (lf 8265123246295321624660) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211559) (lf 8191048000041778364428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3244383) (lf 104465953177632) (lf 1597587)) (node (lf 4228259887) (lf 1116987273641295912) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 7822338321638029361206) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324303) (lf 1103500665894404116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695883) (lf 1008889888743620632) (lf 1071971072872398928) (lf 1695883)) (node (lf 855785096552530086) (lf 1026940568519524392) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1098995421161226388) (lf 128657088397396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523817079) (lf 1103496268921569316) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579283) (lf 15704612970) (lf 10671579283) (lf 10671579283)) (node (lf 15235342531) (lf 9150485875051465343020) (lf 15235342531) (lf 15235342531)) (node (lf 6510321755) (lf 9371864833728054919240) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 1130525565012131902) (lf 3162371) (lf 3162371))) (node (node (lf 125355399856260) (lf 7527091320773662916632) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399365) (lf 1035933474257109044) (lf 14027399365) (lf 14027399365)) (node (lf 15772442787) (lf 9371999948313946046548) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 828759097855049740) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3408231) (lf 855785095276511268) (lf 13221601413)) (node (lf 16040452263) (lf 900819985864507432) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 8412697182392592056374) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372022478413690945710) (lf 138002265882646) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1712273) (lf 11543085063) (lf 1712273) (lf 1712273)) (node (lf 12953559213) (lf 11543150636) (lf 12953559213) (lf 12953559213)) (node (lf 53332287332377) (lf 136354743648356) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264583256) (lf 1130517866820010022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846487) (lf 981896878281670732) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 9371900847131911159852) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025195679) (lf 9150611991234194735176) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293453) (lf 1130525566220091472) (lf 3293453) (lf 3293453))) (node (node (lf 126456052375714) (lf 136349643374616) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 1144026463994478644) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808365607) (lf 8634103170363527299168) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 7674584206371291693076) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3359091) (lf 909828290939273254) (lf 221195)) (node (lf 106114751766673) (lf 15301640232) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 9372062982216054931510) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1130512368456482842) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 105557411659787) (lf 46732801122309) (lf 46732801122309)) (node (lf 864796144030826654) (lf 8043600165833586163756) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711885001) (lf 8412634137495366893632) (lf 16711885001) (lf 16711885001)) (node (lf 893021) (lf 1130534359763107882) (lf 893021) (lf 893021))) (node (node (lf 10625612834976808763408) (lf 1144042956669141003) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670172896167501956) (lf 8634112148975479734316) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690051105) (lf 8634058123372137234508) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293463) (lf 7453151215494289850380) (lf 3293463) (lf 3293463))) (node (node (lf 783720904639398026) (lf 8412634115505134338072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551710789) (lf 1144037459110920244) (lf 59928551710789) (lf 59928551710789)) (node (lf 15504023753) (lf 1103463281961631756) (lf 15504023753) (lf 15504023753)) (node (lf 3293511) (lf 8781587009179482718228) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7674611231267590848538) (lf 286739)) (node (lf 95119232770189) (lf 94561490010152) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8043645207327418089526) (lf 5436465227) (lf 5436465227)) (node (lf 1126030764498763946) (lf 137998641659924) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 139271) (lf 3359103) (lf 891817192172601406) (lf 139271)) (node (lf 34638307680279) (lf 1008918473160097832) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133264076869) (lf 116561923440716) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 134705073340448) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 14228217940) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 7822284272944942678060) (lf 1597507) (lf 1597507)) (node (lf 104576584825608357357895706) (lf 8634103152771341254720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099197104318) (lf 118759604838488) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 55528894275619) (lf 819738698689445912) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477229061658452036) (lf 15033172020) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 6913040483) (lf 9150566961834990714964) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 7231862344203410636812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 909831583300042784) (lf 1409392645)) (node (lf 7449468971) (lf 105557411659816) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8486421108292781178934) (lf 16040714443) (lf 16040714443)) (node (lf 13503584176538449985582) (lf 137999044263958) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927837191354318986) (lf 94560953106443) (lf 7674737351848366751806) (lf 927837191354318986)) (node (lf 1107989974287311014) (lf 1026943867054456872) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577716441) (lf 125358956118106) (lf 16577716441) (lf 16577716441)) (node (lf 8523800631) (lf 1130525563267301412) (lf 8523800631) (lf 8523800631))) (node (node (lf 981871590588432522) (lf 17046683659) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 8634031099575349706824) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 1130534361507938372) (lf 3252619) (lf 3252619))) (node (node (lf 30239321546787) (lf 8412535036313332006936) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335817) (lf 981894675969933364) (lf 14564335817) (lf 14564335817)) (node (lf 59930162274341) (lf 8634085152666482901082) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309873) (lf 909828289194442764) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3539303) (lf 972878685588357156) (lf 188423)) (node (lf 35737416622125) (lf 1008906378532012072) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448521) (lf 8412724203990356328502) (lf 14027448521) (lf 14027448521)) (node (lf 17248936145) (lf 138003205521430) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812111379) (lf 918828891312324652) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 954857684640104492) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526963769417) (lf 139653412798566) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130745) (lf 1130534359494672422) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228112411) (lf 1053954472319729740) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 8634058105779951190060) (lf 112713432342661) (lf 112713432342661)) (node (lf 140202833862863) (lf 9371999941716876279880) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 1130534363252768862) (lf 3244303) (lf 3244303))) (node (node (lf 162730472685604) (lf 8265006119719660945432) (lf 162730472685604) (lf 162730472685604)) (node (lf 129206509461699) (lf 1035944469373550644) (lf 129206509461699) (lf 129206509461699)) (node (lf 13208400238163494748198) (lf 9371981940512506298464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 7969741118750436147220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1269899) (lf 3375481) (lf 1071957877524906022) (lf 1269899)) (node (lf 864788446912544912) (lf 17046683688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 119859653066816) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 1130525562596212762) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 125351036878859) (lf 10268876947) (lf 10268876947)) (node (lf 9371810785588483047582) (lf 8633895976193365557292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136904298930389) (lf 8043735284817523802176) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105589) (lf 1130512369932877872) (lf 2105589) (lf 2105589))) (node (node (lf 1335331) (lf 864774695634141208) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 9371999926323713490988) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 53332555800609) (lf 8634085144969901506636) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195163) (lf 8781316788803793485836) (lf 3195163) (lf 3195163))) (node (node (lf 1053937981793255562) (lf 9371864807339775852568) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 1144040757645852724) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876169) (lf 137998104789004) (lf 1876169) (lf 1876169)) (node (lf 3490121) (lf 882795691481792534) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 101166075904032) (lf 1138821)) (node (lf 846773498580123812) (lf 900814488306286632) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 7527172402059630149686) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 1130500273425743892) (lf 7315742797) (lf 7315742797))) (node (node (lf 647199) (lf 3473791) (lf 999903583229689918) (lf 647199)) (node (lf 11437512784544503578662) (lf 1144026463994478632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632900) (lf 126457528238156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 1130494776941264932) (lf 991349) (lf 991349))) (node (node (lf 14563877013) (lf 15033524320) (lf 14563877013) (lf 14563877013)) (node (lf 5033746499) (lf 8486367059599694495788) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 9150620994035402981440) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067233) (lf 134706147819630) (lf 17249067233) (lf 17249067233))) (node (node (lf 55528088969221) (lf 954846689523826712) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490512069) (lf 16643981364) (lf 13490512069) (lf 13490512069)) (node (lf 15504023779) (lf 9150593983432754987092) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 7231871351402665394188) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7231871364596804927524) (lf 4630683653)) (node (lf 11879702699) (lf 119852807651368) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 8043735279319965663286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 137999849668630) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 1138728) (lf 7674755369545411149892) (lf 5435957261)) (node (lf 136901614297241) (lf 1144037459110920232) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060287918278) (lf 139652607492186) (lf 122060287918278) (lf 122060287918278)) (node (lf 16712130743) (lf 1130500274633703462) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684796045) (lf 918844280247222279) (lf 12684796045) (lf 12684796045)) (node (lf 55531042054213) (lf 9150503889449974857772) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825498701915) (lf 8634058121173113978952) (lf 69825498701915) (lf 69825498701915)) (node (lf 3449251) (lf 1130525565549002822) (lf 3449251) (lf 3449251))) (node (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1117002666804314164) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 9371972930014716657754) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 7969876222341210996748) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13490135185) (lf 3457387) (lf 8781532974780047196196) (lf 13490135185)) (node (lf 35737416572945) (lf 1116992771199516712) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206733) (lf 9371954895824997842998) (lf 15101206733) (lf 15101206733)) (node (lf 2105521) (lf 1130493676758532122) (lf 2105521) (lf 2105521))) (node (node (lf 12013707411) (lf 1026915279751708683) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070564040734) (lf 1035922479140732972) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12691792317210304249880) (lf 7822320312737077985344) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1040507) (lf 1130507971483648042) (lf 1040507) (lf 1040507))) (node (node (lf 6375858207) (lf 1053958868151468043) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 8486511174787770613804) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070879) (lf 8412670172889455689804) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))) (node (node (lf 25841543503907) (lf 7822320290746845429784) (lf 25841543503907) (lf 25841543503907)) (node (lf 8634004080183119200394) (lf 1026940568519524404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 9150639028225121796196) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 891813891221798932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887652990688889487364) (lf 3473785) (lf 828759099868315690) (lf 9887652990688889487364)) (node (lf 3557187603) (lf 981890277923356712) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 128655746220096) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 137999849668640) (lf 2023669) (lf 2023669))) (node (node (lf 14295441557) (lf 139646432870411) (lf 14295441557) (lf 14295441557)) (node (lf 175926223028272) (lf 109962706092076) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904298930377) (lf 9150539929242110165056) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 1130525564072607792) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 774702702281457688) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 918834384642424884) (lf 13893181639) (lf 13893181639)) (node (lf 12986944728738600517664) (lf 8634103159368411021388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 693631310576697356) (lf 3178785) (lf 3178785))) (node (node (lf 24741897609229) (lf 9150539907251877609496) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 109963377180726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030211084363) (lf 134702523580428) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391821) (lf 101166210138134) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 114361557975062) (lf 155653)) (node (lf 11068532859376786292748) (lf 9150593950447406153752) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724033677) (lf 125356540198966) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288167125515646877738) (lf 1130517865075179532) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11611021453) (lf 3375485) (lf 972878685991010346) (lf 11611021453)) (node (lf 100067571941522) (lf 918844280247222312) (lf 100067571941522) (lf 100067571941522)) (node (lf 14698569923) (lf 119860189937736) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 138001460477984) (lf 2056439) (lf 2056439))) (node (node (lf 10256524826167014998022) (lf 1116992772475125814) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197744817) (lf 125355869110316) (lf 141300197744817) (lf 141300197744817)) (node (lf 52233044189259) (lf 9150566950839874437184) (lf 52233044189259) (lf 52233044189259)) (node (lf 141304358887647) (lf 134703463465030) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013854883) (lf 7822194189957278826520) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1116992771199516724) (lf 1646665) (lf 1646665)) (node (lf 141302345490641) (lf 9150639015030982262860) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 7453178237092054122508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3473755) (lf 101166210138144) (lf 1335435)) (node (lf 1433647) (lf 1026915279751708712) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8633977046484216512566) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 1130514567077117972) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 10200743947) (lf 1071964475802632260) (lf 1695889)) (node (lf 101717107957927) (lf 1053958868151468072) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 123159530176596) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007269) (lf 1103486373316771876) (lf 2007269) (lf 2007269))) (node (node (lf 1270031589404983306) (lf 15436177510) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15235326147) (lf 8043681230626878980140) (lf 15235326147) (lf 15235326147)) (node (lf 1126021967331803290) (lf 8412634141893413404744) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105569) (lf 1130517868430622782) (lf 2105569) (lf 2105569))) (node (node (lf 125905692565637) (lf 1143997876691959832) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646791) (lf 981890277923356724) (lf 1646791) (lf 1646791)) (node (lf 15504007363) (lf 9371972926716181774420) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 7453250294686092181516) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1613957) (lf 3506533) (lf 7231916400593078714404) (lf 1613957)) (node (lf 12819226795) (lf 136347495333928) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 9150539923744552026166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773485287) (lf 138001460477974) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879456909) (lf 139646432772107) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 1144042956669141032) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777753) (lf 139653010145376) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1130507971215212582) (lf 16577781943) (lf 16577781943))) (node (node (lf 12617678988) (lf 954875280517398604) (lf 12617678988) (lf 12617678988)) (node (lf 112713432342723) (lf 8486457131592242069548) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321435) (lf 9150593976835685220424) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 1130534361910591562) (lf 3195149) (lf 3195149))) (node (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1026932871938015284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 9371999951612480929882) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 828752501322055700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13423018128) (lf 3309935) (lf 855785095410728998) (lf 13423018128)) (node (lf 106114751783085) (lf 14227767336) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 8634112154473037873206) (lf 14027399313) (lf 14027399313)) (node (lf 1007735) (lf 138001058578458) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 1144008872681259052) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 7379517379178834346028) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101272265) (lf 7822338327135587500096) (lf 15101272265) (lf 15101272265)) (node (lf 2056411) (lf 1103500667370799146) (lf 2056411) (lf 2056411))) (node (node (lf 35736342700049) (lf 1053967664244621323) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412634141899923931268) (lf 8634103141776224976940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9371954918371161129118) (lf 8265123241897275113548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 7010429357724455305228) (lf 3211543) (lf 3211543))) (node (node (lf 129204361732267) (lf 9371846792941266337816) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 1035951066443415604) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 137999850315814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 7674737328758622568468) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 909811792090497050) (lf 155659)) (node (lf 103915728511147) (lf 9371972893730832941080) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713499443340) (lf 139650191573046) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411765419) (lf 137998641578004) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13758472325) (lf 3473789) (lf 972878686393663536) (lf 13758472325)) (node (lf 11363716796102272647188) (lf 1144024264971190312) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51132995625029) (lf 128656283091016) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 134704133701664) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768341) (lf 13690830859) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231151792) (lf 139649520484396) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 50033349713947) (lf 9150593972437638709312) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106334) (lf 134704134553680) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8338730055520019054755) (lf 8486276976612030644248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 13690830900) (lf 48933703852101) (lf 48933703852101)) (node (lf 140752589668560) (lf 8412697198885266473044) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227943) (lf 8781343810401557757964) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3277151) (lf 111063023042592) (lf 1597603)) (node (lf 7449485359) (lf 1144008871808172072) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 8043699250522946633782) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291535) (lf 1130522263658627092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433759) (lf 1026904284635267079) (lf 7305793463174249873470) (lf 1433759)) (node (lf 9076653869361651925158) (lf 1035947767908483112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070629994644) (lf 136353669906516) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121147495) (lf 1130517866685792292) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698143899) (lf 16643981319) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 9371846803936382615596) (lf 14161633475) (lf 14161633475)) (node (lf 6241869909) (lf 8043735289215570313288) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 1130534361105285182) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 7822239225953552613400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1116998268757737524) (lf 14564270277) (lf 14564270277)) (node (lf 8634112179769926238370) (lf 9372062998708729348180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 7969786150348663422988) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 882806693040783396) (lf 11074183301)) (node (lf 16040583343) (lf 918834384642424872) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632368042000) (lf 8486484158687564480566) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2105583) (lf 134704133701654) (lf 2105583) (lf 2105583))) (node (node (lf 14027202705) (lf 11543085067) (lf 14027202705) (lf 14027202705)) (node (lf 1581245) (lf 864785690750517292) (lf 1581245) (lf 1581245)) (node (lf 66526426865737) (lf 139653278580836) (lf 66526426865737) (lf 66526426865737)) (node (lf 206716307161204) (lf 1103500667102363686) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 4228128799) (lf 1008918476045942860) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 8265123224305089069100) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321423) (lf 9371972920119112007752) (lf 15101321423) (lf 15101321423)) (node (lf 3326221) (lf 1130534362313244752) (lf 3326221) (lf 3326221))) (node (node (lf 126456052433063) (lf 139648178307096) (lf 126456052433063) (lf 126456052433063)) (node (lf 129206375243971) (lf 981901273039798324) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029808136231) (lf 9150612004428334268512) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3391859) (lf 936849888703545382) (lf 352267)) (node (lf 12953460909) (lf 15435874344) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 109964048269376) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 1130514567479771162) (lf 1007715) (lf 1007715))) (node (node (lf 10182836929063844724740) (lf 112159514787892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1144019871287656622) (lf 8264961094718503436332) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14564270233) (lf 8633995066380284166208) (lf 14564270233) (lf 14564270233)) (node (lf 1711434936395595868) (lf 134702523875376) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10625756950164884619280) (lf 774702701744554008) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 9150620983040286703660) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 9150566957436944203852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 7674512144379207122956) (lf 3326231) (lf 3326231))) (node (node (lf 8633859947400709554314) (lf 8486421091800106762264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1035953265466703924) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040039) (lf 1130484879725854732) (lf 2040039) (lf 2040039)) (node (lf 3342663) (lf 114354578259990) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 8191120065332397817882) (lf 548883)) (node (lf 103915460059277) (lf 819749693805658152) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 8265006136212335362102) (lf 5436465223) (lf 5436465223)) (node (lf 1126030764498567338) (lf 1130493676355878932) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 647185) (lf 3383707) (lf 909831590682116158) (lf 647185)) (node (lf 34638307581975) (lf 1026932871938015272) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076821) (lf 119860458373196) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 138003608223776) (lf 1859763) (lf 1859763))) (node (node (lf 1261056276323049494) (lf 14630469643) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4765294659) (lf 8043645201829859950636) (lf 4765294659) (lf 4765294659)) (node (lf 104576584816600607743361050) (lf 9150611986836148224064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9408965512754617893054) (lf 138003206307928) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078370853) (lf 10200973336) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 15301640244) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181475939) (lf 9371927890719907987540) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 7305649320498383061004) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 972885277557686304) (lf 2483134469)) (node (lf 4228243495) (lf 109955995041832) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8633995060882726027318) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 16844587030) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187857) (lf 3489988619) (lf 7969885257028256448574) (lf 1187857)) (node (lf 1107989974220161190) (lf 1035951066443415592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967005383) (lf 126458467762266) (lf 14967005383) (lf 14967005383)) (node (lf 7986798647) (lf 1103512761596231716) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094669) (lf 17046790270) (lf 10403094669) (lf 10403094669)) (node (lf 55531042021443) (lf 8412634126500250615852) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241820749) (lf 9150539933640156676168) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 1130514570432561222) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 8633895965198249279512) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564335817) (lf 1008916274136809524) (lf 14564335817) (lf 14564335817)) (node (lf 13134604257418382426180) (lf 9150593986731289870426) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375413) (lf 936849886958714892) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3359083) (lf 1071957877390688292) (lf 319495)) (node (lf 35737416605737) (lf 1026920777309929512) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206735) (lf 8486511180285328752694) (lf 15101206735) (lf 15101206735)) (node (lf 17248936113) (lf 138003608223766) (lf 17248936113) (lf 17248936113))) (node (node (lf 5570207763) (lf 954857684640038923) (lf 5570207763) (lf 5570207763)) (node (lf 69823216672815) (lf 981879282806980652) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287234073) (lf 136355146301546) (lf 53332287234073) (lf 53332287234073)) (node (lf 16711884985) (lf 1130500274902138922) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375596059) (lf 1117004867103031372) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 9150566939844758159404) (lf 125908377215173) (lf 125908377215173)) (node (lf 140202833862815) (lf 9372062992111659581512) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 666609712141336588) (lf 3260687) (lf 3260687))) (node (node (lf 162730942472230) (lf 8412580072309605793816) (lf 162730942472230) (lf 162730942472230)) (node (lf 129207314800843) (lf 1117009263874179124) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911075) (lf 9372063005305799114848) (lf 16040911075) (lf 16040911075)) (node (lf 3440961) (lf 6494019607249497178132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1400971) (lf 3408249) (lf 7231979452087373643814) (lf 1400971)) (node (lf 1466419) (lf 900825483422728232) (lf 1466419) (lf 1466419)) (node (lf 12470404363979179180050) (lf 123158187999296) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 811059) (lf 1130534358689366042) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 125353654517812) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019320927797406) (lf 9150404810258172526636) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709622493337) (lf 8265096213702441074752) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105533) (lf 1130514568956166192) (lf 2105533) (lf 2105533))) (node (node (lf 2617548835) (lf 981868287690604568) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9372062976718496792620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555735073) (lf 9150593979034708475980) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244315) (lf 738667307118805004) (lf 3244315) (lf 3244315))) (node (node (lf 1417261) (lf 8265096191712208519192) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1144042956669141044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040009) (lf 1130494775330652172) (lf 2040009) (lf 2040009)) (node (lf 3162443) (lf 891802890870751254) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 882795691481792544) (lf 1204357)) (node (lf 792728653582860428) (lf 918828887084204072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 7822320307239519846454) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 134702523645972) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 3506559) (lf 909834889216999492) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 981901273039798312) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632852) (lf 128656551526476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 1130496975964553252) (lf 958565) (lf 958565))) (node (node (lf 119309428007061) (lf 15301640199) (lf 119309428007061) (lf 119309428007061)) (node (lf 5570617411) (lf 8633941012189639344172) (lf 5570617411) (lf 5570617411)) (node (lf 122610245001371) (lf 9150639008433912496192) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067201) (lf 138004682702958) (lf 17249067201) (lf 17249067201))) (node (node (lf 55528894341157) (lf 981868287690702872) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 17046683700) (lf 14027399367) (lf 14027399367)) (node (lf 15772459235) (lf 9371954912317672259668) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 7453232280287582666764) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 7674593222366639472676) (lf 4630814725)) (node (lf 11879702695) (lf 123151745187880) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 138000118136854) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288604689) (lf 109955994943499) (lf 7969930296323065118788) (lf 3288604689)) (node (lf 136902151184537) (lf 1035953265466703912) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830153938) (lf 125359358771296) (lf 135254830153938) (lf 135254830153938)) (node (lf 17114783975) (lf 101166210785318) (lf 17114783975) (lf 17114783975))) (node (node (lf 10335977612) (lf 954873077803057159) (lf 10335977612) (lf 10335977612)) (node (lf 55530236715013) (lf 9371864818334892130348) (lf 55530236715013) (lf 55530236715013)) (node (lf 69825498701903) (lf 9150566955237920948296) (lf 69825498701903) (lf 69825498701903)) (node (lf 3514795) (lf 1130534361642156102) (lf 3514795) (lf 3514795))) (node (node (lf 88858040197222780681601030) (lf 112160387203096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 1144024264971190324) (lf 58829979623499) (lf 58829979623499)) (node (lf 13134604257418382180388) (lf 8634112174264247173210) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506485) (lf 936830091722407956) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10201727108) (lf 3506539) (lf 828755801064947750) (lf 10201727108)) (node (lf 91880723694654925561987088) (lf 1144014369366392872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 8486529194683838267446) (lf 123709085556881) (lf 123709085556881)) (node (lf 1712305) (lf 1130494776270176282) (lf 1712305) (lf 1712305))) (node (node (lf 14161191059) (lf 1026915282369413164) (lf 14161191059) (lf 14161191059)) (node (lf 106115691372719) (lf 1053936877918650412) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101272277) (lf 8265042170506912530496) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 1130511270018580522) (lf 1007723) (lf 1007723))) (node (node (lf 12819095707) (lf 1144030862041055243) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8634085127377715462188) (lf 125907840311429) (lf 125907840311429)) (node (lf 140202699612367) (lf 8486457149184428113996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 10994466657705893576714) (lf 8265042148516679974936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478226456714) (lf 1035947767908483124) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911015) (lf 9371999957110039068772) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 936849887495585812) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9887797105876965343236) (lf 3506553) (lf 7453277332776530870314) (lf 9887797105876965343236)) (node (lf 3691405347) (lf 1008911876090232872) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 136352327729216) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 138000118136864) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235077) (lf 139647305891892) (lf 117108257235077) (lf 117108257235077)) (node (lf 175926223028256) (lf 112161729380396) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709622395033) (lf 9371900858127027437632) (lf 123709622395033) (lf 123709622395033)) (node (lf 69826438225983) (lf 1130534360165761072) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11476967587) (lf 6715389545532692463640) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 954863182198259764) (lf 15503794375) (lf 15503794375)) (node (lf 12986944728738600452128) (lf 9150611993433217990732) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553))) (node (node (lf 26941055082509) (lf 9371900836136794882072) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 112162400469046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076801099) (lf 1130507969470382092) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457357) (lf 882796790993436694) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3260753) (lf 936853181466918934) (lf 548869)) (node (lf 11068532857727317475340) (lf 9371954879332323426328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114362968260804) (lf 126456051843126) (lf 114362968260804) (lf 114362968260804)) (node (lf 109412288176132714901618730) (lf 1103500665357533196) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 13758505101) (lf 3391869) (lf 855785096081817648) (lf 13758505101)) (node (lf 29140480991253) (lf 954873077803057192) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 123158724870216) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 138001863180320) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856673923078) (lf 12885426183) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 869299194305118384) (lf 126455380754476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 51133398278219) (lf 8412724209487914467392) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310388959) (lf 138001998348358) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15235080355) (lf 8043555118842196099096) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1144014369366392884) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564909264) (lf 9371999943915899535436) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227941) (lf 7674539165976971395084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3490139) (lf 882796790993436704) (lf 1597579)) (node (lf 3288719403) (lf 1035922479140667432) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 9150485880549023481910) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324327) (lf 1103496267847827476) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 10201686040) (lf 936859785516154954) (lf 1302667)) (node (lf 105015777091751) (lf 1144030862041055272) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109380) (lf 125358553464916) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007253) (lf 1130507971080994852) (lf 2007253) (lf 2007253))) (node (node (lf 1270064574955216906) (lf 15704342535) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 13624729795) (lf 8265042159511796252716) (lf 13624729795) (lf 13624729795)) (node (lf 1126020317460381850) (lf 8486421118188385828936) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105537) (lf 1103500668712976446) (lf 2105537) (lf 2105537))) (node (node (lf 94569074278532) (lf 100065759117336) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013061) (lf 1008911876090232884) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504007331) (lf 8634112170965712289876) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 7969759128750899150860) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 7674638258362913259556) (lf 10000375941)) (node (lf 16040452267) (lf 139646432870440) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 9371900852629469298742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773485263) (lf 138001863180310) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 94561490010123) (lf 14026940557) (lf 14026940557)) (node (lf 1116998273120780440) (lf 1144050653250650152) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287332425) (lf 126459138850916) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023607) (lf 1130512369261789222) (lf 2023607) (lf 2023607))) (node (node (lf 1302559) (lf 981896874993221639) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 8634031084182186917932) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195727) (lf 9371954905720602493000) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 1103500669920936016) (lf 3244301) (lf 3244301))) (node (node (lf 100067236438178) (lf 126454038577176) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410416455883) (lf 1035940071326974004) (lf 120410416455883) (lf 120410416455883)) (node (lf 1099004218327990436) (lf 9372063002007264231514) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473719) (lf 7231862348601457147924) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3342703) (lf 882806693175001126) (lf 1138699)) (node (lf 11879702701) (lf 14630469672) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 9371981917422762115126) (lf 15101206673) (lf 15101206673)) (node (lf 974947) (lf 1130507970409906202) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 425995) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200551833775) (lf 7527091331768779194412) (lf 140200551833775) (lf 140200551833775)) (node (lf 16711950553) (lf 8043699256020504772672) (lf 16711950553) (lf 16711950553)) (node (lf 1007725) (lf 1130522265135022122) (lf 1007725) (lf 1007725))) (node (node (lf 53330676293657) (lf 1117018061242564708) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 9150611975841031946284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 8412697194487219961932) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7231790286609372577804) (lf 3227927) (lf 3227927))) (node (node (lf 129204227498147) (lf 7822338305145354944536) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162635) (lf 1053965465221333044) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892581) (lf 138000521404464) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 7674755343157132083220) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 828753601236353050) (lf 286731)) (node (lf 97318390292621) (lf 9371981900930087698456) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362968211596) (lf 7379562420672666271798) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207851638955) (lf 1130488178797658132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 13758734477) (lf 3506557) (lf 7969876242132420296752) (lf 13758734477)) (node (lf 1387172460461588500) (lf 954875276826345512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51132995624981) (lf 136352864600136) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056403) (lf 138002668584992) (lf 2056403) (lf 2056403))) (node (node (lf 48929945346069) (lf 13691347020) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231119024) (lf 7379562415175108132908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 104576584825608357357961290) (lf 9371954901322555981888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099734106302) (lf 138002669437008) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 9150359763266782461976) (lf 1351717) (lf 1351717)) (node (lf 1477229061188665412) (lf 14227767348) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 140752589619408) (lf 8486484175180238897236) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260711) (lf 765688905285763084) (lf 3260711) (lf 3260711)))) (node (node (node (lf 873787397950750852) (lf 3318163) (lf 114361557975072) (lf 873787397950750852)) (node (lf 3154468903) (lf 100059182432296) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 8265060179407863906358) (lf 13893198023) (lf 13893198023)) (node (lf 69826438291503) (lf 1130525562193559572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695903) (lf 1143997876691730443) (lf 7674728344649111994430) (lf 1695903)) (node (lf 1107989974287311026) (lf 1117012562409111592) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14967054547) (lf 139652204838996) (lf 14967054547) (lf 14967054547)) (node (lf 8121147447) (lf 1103500666968145956) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 16643981323) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 7822338316140471222316) (lf 15235375299) (lf 15235375299)) (node (lf 6241869901) (lf 8412670170690432434248) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 1130514570298343492) (lf 3195139) (lf 3195139))) (node (node (lf 125355869642884) (lf 8043600154838469885976) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270277) (lf 918844280247222324) (lf 14564270277) (lf 14564270277)) (node (lf 1876069) (lf 8412724223781565628506) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 855785093665898508) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 891813892295540772) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 954863182198259752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 9150566945342316298294) (lf 14027448525) (lf 14027448525)) (node (lf 1958097) (lf 138002668584982) (lf 1958097) (lf 1958097))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 1548461) (lf 900814488306352172) (lf 1548461) (lf 1548461)) (node (lf 48933972287513) (lf 128658296356966) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693419988264583256) (lf 1130522264866586662) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375612447) (lf 1026932874555457612) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 8412697176895033917484) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114603743) (lf 8634112164368642523208) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 1103503968992739416) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663461) (lf 7379562404179991855128) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 1008922871206674484) (lf 129207314784459) (lf 129207314784459)) (node (lf 13208400242012121219142) (lf 9371972933313251541088) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3506547) (lf 972878685722574886) (lf 614411)) (node (lf 11879686289) (lf 15704342568) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 112163071557696) (lf 5704933443) (lf 5704933443)) (node (lf 1007699) (lf 1130517866014703642) (lf 1007699) (lf 1007699))) (node (node (lf 10182981044251920580612) (lf 119856096297012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019871287656606) (lf 8412535047308448284716) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16711884953) (lf 9150503900445091135552) (lf 16711884953) (lf 16711884953)) (node (lf 2105595) (lf 138001058758704) (lf 2105595) (lf 2105595))) (node (node (lf 10625756967207516225552) (lf 83566373699608) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56629748359235) (lf 9371981911925203976236) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332690018337) (lf 9371927886321861476428) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408153) (lf 7969660049559096819724) (lf 3408153) (lf 3408153))) (node (node (lf 1053937981860438154) (lf 8633995044390051610648) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51132458688525) (lf 1117018059967332404) (lf 51132458688525) (lf 51132458688525)) (node (lf 1892553) (lf 137998104707084) (lf 1892553) (lf 1892553)) (node (lf 3424585) (lf 765702099425329174) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 909828290133966874) (lf 548899)) (node (lf 97318390243469) (lf 11543085096) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8412580088802280210486) (lf 6376005711) (lf 6376005711)) (node (lf 1126029114627145898) (lf 1103473178103300116) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 385035) (lf 3408255) (lf 936853188446388286) (lf 385035)) (node (lf 65425170161687) (lf 1053954470104891432) (lf 65425170161687) (lf 65425170161687)) (node (lf 48933972254741) (lf 123158993305676) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 138004682096672) (lf 1728691) (lf 1728691))) (node (node (lf 1261056276323049492) (lf 14630871130) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 5033730115) (lf 8265006130714777223212) (lf 5033730115) (lf 5033730115)) (node (lf 104576584825607806998102042) (lf 9371972915721065496640) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067257) (lf 134705074077790) (lf 17249067257) (lf 17249067257))) (node (node (lf 55528357437477) (lf 900803493190074392) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125765) (lf 15435874356) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778806339) (lf 8412724220483030745172) (lf 6778806339) (lf 6778806339)) (node (lf 3424553) (lf 7969732107153134878732) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 972891874627551264) (lf 4630618117)) (node (lf 7449468967) (lf 112155286732840) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 9150503894947532996662) (lf 16040714439) (lf 16040714439)) (node (lf 16040943847) (lf 134701180551190) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731789) (lf 9328558120) (lf 7969930293024530235454) (lf 2214731789)) (node (lf 106115288719513) (lf 1053965465221333032) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577716423) (lf 128657491050586) (lf 16577716423) (lf 16577716423)) (node (lf 17114800375) (lf 1130534359360454692) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684845205) (lf 900825483422728199) (lf 12684845205) (lf 12684845205)) (node (lf 46734412161093) (lf 8486421102795223040044) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 9371900862525073948744) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 1130517868967493702) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 9371765728147973521432) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712329) (lf 1026930672914726964) (lf 1712329) (lf 1712329)) (node (lf 13134604257418382426148) (lf 9371954915616207143002) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391797) (lf 972878683977744396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3391851) (lf 7305793448880598712356) (lf 581639)) (node (lf 26941055115281) (lf 1035927976698888232) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 8634085132875273601078) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040730801) (lf 138004682096662) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812127763) (lf 981879282806915079) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672799) (lf 1008900880973856812) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526963769369) (lf 139653681234026) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812229816) (lf 134702523826218) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112407) (lf 981901276328181844) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 9371927868729675431980) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 8043735291414593568844) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 162730942472228) (lf 8633941001194523066392) (lf 162730942472228) (lf 162730942472228)) (node (lf 129207314768067) (lf 1144030862041055284) (lf 129207314768067) (lf 129207314768067)) (node (lf 15504007367) (lf 9150621013826612281444) (lf 15504007367) (lf 15504007367)) (node (lf 3506497) (lf 7674638249566820237332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1663115) (lf 3424633) (lf 7969876236634862157862) (lf 1663115)) (node (lf 3691421747) (lf 918839882200645672) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 125357211287616) (lf 1745107) (lf 1745107)) (node (lf 679987) (lf 134701180551200) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 128652189450292) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 9371765739143089799212) (lf 1581121) (lf 1581121)) (node (lf 119311307448473) (lf 8412670166292385923136) (lf 119311307448473) (lf 119311307448473)) (node (lf 2007229) (lf 1130517867491098672) (lf 2007229) (lf 2007229))) (node (node (lf 2885984291) (lf 1008889885857480728) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 12214255668) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 53332287299617) (lf 9371954907919625748556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 765688905285681164) (lf 3277083) (lf 3277083))) (node (node (lf 26941055131685) (lf 8412670144302153367576) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 1144050653250650164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136354878750920) (lf 1130496974353940492) (lf 136354878750920) (lf 136354878750920)) (node (lf 3195211) (lf 936838887815544854) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 891802890870751264) (lf 1335429)) (node (lf 846773498580123788) (lf 954857684640038952) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731147) (lf 8043681236124437119030) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 138001058529300) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 3539327) (lf 936856486981271620) (lf 1187979)) (node (lf 11437512780695877238806) (lf 1008922871206674472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974708232082422267924) (lf 136353133035596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958549) (lf 1103478676735262756) (lf 958549) (lf 958549))) (node (node (lf 14564139161) (lf 15301640203) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 9150449846254446313516) (lf 13356277955) (lf 13356277955)) (node (lf 120410684874907) (lf 9372062987713613070400) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 1130511271360757822) (lf 2105593) (lf 2105593))) (node (node (lf 55528894275589) (lf 1008889885857579032) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399367) (lf 900825483422728244) (lf 14027399367) (lf 14027399367)) (node (lf 15369789635) (lf 8486529211176512684116) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7969741114352389636108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155205) (lf 3391845) (lf 828755800930730020) (lf 1155205)) (node (lf 12819243183) (lf 125351036878888) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 8412670160794827784246) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 138000520839190) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 125353654517800) (lf 8191291228506517274698) (lf 5436088337)) (node (lf 105565532897432) (lf 1053967664244621352) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254427451590) (lf 126458870415456) (lf 135254427451590) (lf 135254427451590)) (node (lf 2089207) (lf 134702523793446) (lf 2089207) (lf 2089207))) (node (node (lf 12617728148) (lf 954873077803057163) (lf 12617728148) (lf 12617728148)) (node (lf 55531042086981) (lf 8043735273822407524396) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701855) (lf 9371927884122838220872) (lf 69825498701855) (lf 69825498701855)) (node (lf 3547567) (lf 1130517869235929162) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 954875276826345524) (lf 58829979639883) (lf 58829979639883)) (node (lf 15369789637) (lf 9150621008329054142554) (lf 15369789637) (lf 15369789637)) (node (lf 3522869) (lf 936830091722489876) (lf 3522869) (lf 3522869)))) (node (node (node (lf 109961364504708) (lf 3211631) (lf 828759099599880230) (lf 109961364504708)) (node (lf 11215841098488869093392) (lf 12885426216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 8634103147273783115830) (lf 14027432081) (lf 14027432081)) (node (lf 17248690353) (lf 1130496975293464602) (lf 17248690353) (lf 17248690353))) (node (node (lf 12013756563) (lf 1053936880133685292) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 1116987273641361452) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564368585) (lf 8412616123096857378880) (lf 14564368585) (lf 14564368585)) (node (lf 1007707) (lf 1130512369530224682) (lf 1007707) (lf 1007707))) (node (node (lf 14966579355) (lf 1008926172627337306) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 9150593961442522431532) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202699612319) (lf 8634031101774372962380) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 90068884478223274941366282) (lf 8412616101106624823320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 1053962166686400564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781959) (lf 9372063007504822370404) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 7674701299961603538964) (lf 3260741) (lf 3260741)))) (node (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 7969786166841337839658) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 1026926274868150312) (lf 3691405331) (lf 3691405331)) (node (lf 1794259) (lf 139650862661696) (lf 1794259) (lf 1794259)) (node (lf 2007267) (lf 138000520839200) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 12214255623) (lf 14295408773) (lf 14295408773)) (node (lf 175926222913568) (lf 116559775957036) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904298930329) (lf 8265123235300205346880) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529118) (lf 134702926594110) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013838499) (lf 94568200896536) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1008906378532012084) (lf 15503777987) (lf 15503777987)) (node (lf 12986944728738332016672) (lf 9371972922318135263308) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321))) (node (node (lf 59926672416805) (lf 8412724187497681911832) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 116560447045686) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 1130512367516958732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490125) (lf 972868784883023894) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3293521) (lf 972891874627551254) (lf 155655)) (node (lf 11068532859376786243596) (lf 8486529178191163850776) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 128655075131446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962059) (lf 1130534357749841932) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552868493) (lf 3416479) (lf 882806693846089776) (lf 112711552868493)) (node (lf 1387172460461703204) (lf 1008916274136809512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1744981) (lf 125357748158536) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 138001997414432) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 12885426187) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595545776) (lf 128654404042796) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 51133398212635) (lf 8486511185782886891584) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388927) (lf 134703731900490) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013887651) (lf 8264916047727113371672) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 12885426228) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958062288) (lf 9372062994310682837068) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162407) (lf 7969687071156861091852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3162463) (lf 972868784883023904) (lf 1335443)) (node (lf 3288719399) (lf 1053936877918584872) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 9371846809433940754486) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 1130517865612050452) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433739) (lf 864774695634010119) (lf 972891881070067792) (lf 1433739)) (node (lf 105015642841255) (lf 1008926169741606952) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109332) (lf 126458065109076) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023543) (lf 1130514568150859812) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033136959498) (lf 15704342539) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 8633977040986658373676) (lf 14161600707) (lf 14161600707)) (node (lf 9224371956382669815962) (lf 8633995070778330677320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248821441) (lf 1130522266477199422) (lf 17248821441) (lf 17248821441))) (node (node (lf 125355869642914) (lf 7379517368183718068248) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399365) (lf 1026926274868150324) (lf 14027399365) (lf 14027399365)) (node (lf 15772442819) (lf 9371981933915436531796) (lf 15772442819) (lf 15772442819)) (node (lf 3440941) (lf 8781415867995595816972) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3359079) (lf 7969786163542802956324) (lf 11074117765)) (node (lf 12819226791) (lf 12214255656) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 8265123229802647207990) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773485231) (lf 138001997414422) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1450129) (lf 94567328546860) (lf 1450129) (lf 1450129)) (node (lf 136352328261784) (lf 819749693805723692) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769429) (lf 128658162139236) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 1130514568285077542) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 981896874993221643) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 9150539918246993887276) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862875) (lf 8634103157169387765832) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260685) (lf 1103503968455868496) (lf 3260685) (lf 3260685))) (node (node (lf 126455515504802) (lf 128653061865496) (lf 126455515504802) (lf 126455515504802)) (node (lf 129206509478091) (lf 1053954470104891444) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892455) (lf 8486529217773582450784) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 7305649324896429572116) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106507) (lf 3482023) (lf 891813892429758502) (lf 106507)) (node (lf 12953460911) (lf 15033172008) (lf 12953460911) (lf 12953460911)) (node (lf 8265082710607389065360) (lf 9371999931821271629878) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974931) (lf 1130511268944838682) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 1138740) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551833759) (lf 7822239236948668891180) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272217) (lf 8265060184905422045248) (lf 15101272217) (lf 15101272217)) (node (lf 1007709) (lf 1130525563669954602) (lf 1007709) (lf 1007709))) (node (node (lf 53330676293649) (lf 1144039658134208523) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 9371972904725949218860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690051161) (lf 8486484170782192386124) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277079) (lf 7305577262904345001996) (lf 3277079) (lf 3277079))) (node (node (lf 129204361715875) (lf 8265060162915189489688) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 1117015860944044084) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711999717) (lf 138004682154094) (lf 16711999717) (lf 16711999717)) (node (lf 3260743) (lf 7969930269934786052116) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7453250302382673575962) (lf 548875)) (node (lf 103915460059301) (lf 9371999915328597213208) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 7822284278442500816950) (lf 1695823) (lf 1695823)) (node (lf 1126030764498763978) (lf 134700106776596) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 882809992917844030) (lf 7527046280383705464964)) (node (lf 1499191) (lf 981896874993221672) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 139651399532616) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 134704670638112) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233367) (lf 14227767307) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027620096901296) (lf 7527136367765052981292) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 104576584825608357357961242) (lf 8486529200181396406336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099733975230) (lf 134704671424600) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078338083) (lf 9371720692151699734552) (lf 29140078338083) (lf 29140078338083)) (node (lf 1477229061658452038) (lf 14630469684) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1859683) (lf 8634058127770183745620) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 828752500785184780) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3342687) (lf 118759604551712) (lf 1089541)) (node (lf 4228243499) (lf 426024) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8412634131997808754742) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 1103512760522489876) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 94560953106439) (lf 7969876249829001691198) (lf 1695919)) (node (lf 1107986675685277862) (lf 1144034160575987752) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14967054535) (lf 123159932829786) (lf 14967054535) (lf 14967054535)) (node (lf 8523800679) (lf 1103503965503078436) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194820755) (lf 16644137080) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 8043699245025388494892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321749) (lf 8486457146985404858440) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 1103500669115629636) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 8264961083723387158552) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 954873077803057204) (lf 1646789) (lf 1646789)) (node (lf 55531981545509) (lf 8486511200076538052698) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244337) (lf 882806691430170636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3506535) (lf 936849888569327652) (lf 13221798021)) (node (lf 1450033) (lf 981884780365135912) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9371927874227233570870) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958065) (lf 134704670638102) (lf 1958065) (lf 1958065))) (node (node (lf 1543675923) (lf 900814488306286603) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 918828887084269612) (lf 1564735) (lf 1564735)) (node (lf 66526426865689) (lf 136354877866086) (lf 66526426865689) (lf 66526426865689)) (node (lf 206716307144792) (lf 1130525563401519142) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2080595991) (lf 1053954470104891403) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 8486484153190006341676) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 9371981927318366765128) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 1130534362850115672) (lf 3211535) (lf 3211535))) (node (node (lf 1333091880732508196) (lf 7822284261949826400280) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416439491) (lf 1026937269984591924) (lf 120410416439491) (lf 120410416439491)) (node (lf 13208400242012121219110) (lf 9150621011627589025888) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 7674593213570546450452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155211) (lf 3252619) (lf 999900283486847014) (lf 1155211)) (node (lf 12953460881) (lf 16643981352) (lf 12953460881) (lf 12953460881)) (node (lf 5704933395) (lf 116561118134336) (lf 5704933395) (lf 5704933395)) (node (lf 1007667) (lf 1130522264061280282) (lf 1007667) (lf 1007667))) (node (node (lf 10182981059645284720658) (lf 123154631229492) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1144019871287591070) (lf 8486322023603420708908) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709622493385) (lf 9371864829330008408128) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056381) (lf 1130507971886301232) (lf 2056381) (lf 2056381))) (node (node (lf 87046201075363972919787536) (lf 10200875032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151028807) (lf 9150638997438796218412) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332689952801) (lf 8412724216084984234060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490073) (lf 8191020978444014092300) (lf 3490073) (lf 3490073))) (node (node (lf 1053936882281627786) (lf 9150503878454858579992) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928551710733) (lf 1144039658134208564) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040037) (lf 1130488178260787212) (lf 2040037) (lf 2040037)) (node (lf 3457353) (lf 792723697592205334) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 7453340374375221149722) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 864785690750451752) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 9371810780636921724982) (lf 7449747535) (lf 7449747535)) (node (lf 7315742821) (lf 1130494775867523092) (lf 7315742821) (lf 7315742821))) (node (node (lf 647179) (lf 3441023) (lf 972881985465417790) (lf 647179)) (node (lf 11437260579116744491030) (lf 1117004865827602472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51132995510293) (lf 125358016593996) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 1103473179177041956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 15033171975) (lf 12416393365) (lf 12416393365)) (node (lf 5570601027) (lf 8412580083304722071596) (lf 5570601027) (lf 5570601027)) (node (lf 122610245066955) (lf 8634112159970596012096) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 138003608961118) (lf 2105599) (lf 2105599))) (node (node (lf 55528894308389) (lf 918817891967991832) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 15704342580) (lf 13490512069) (lf 13490512069)) (node (lf 7181492323) (lf 8634085149367948017748) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 828753600296828940) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 828753601907441700) (lf 2483200005)) (node (lf 7449600047) (lf 116553870114856) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9371864823832450269238) (lf 16040845519) (lf 16040845519)) (node (lf 17114718443) (lf 137999715434518) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288473613) (lf 327691) (lf 7969885260326791331908) (lf 3288473613)) (node (lf 136902151184567) (lf 1117015860944044072) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568621060294) (lf 136354072559706) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2040055) (lf 1130496976098770982) (lf 2040055) (lf 2040055))) (node (node (lf 12684845197) (lf 1053947873035026439) (lf 12684845197) (lf 12684845197)) (node (lf 55530505183301) (lf 8633995055385167888428) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034767) (lf 8265123239698251857992) (lf 53332690034767) (lf 53332690034767)) (node (lf 3318163) (lf 1103500669249847366) (lf 3318163) (lf 3318163))) (node (node (lf 56628540137507) (lf 105563317338136) (lf 56628540137507) (lf 56628540137507)) (node (lf 1777865) (lf 1035937872303685684) (lf 1777865) (lf 1777865)) (node (lf 13134604253569890156580) (lf 8634103167064992415834) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424565) (lf 7453340366678639755276) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490135173) (lf 3441003) (lf 7969876235535350530084) (lf 13490135173)) (node (lf 35737416605713) (lf 1053942375476805672) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432137) (lf 9150593966940080570422) (lf 14027432137) (lf 14027432137)) (node (lf 2105553) (lf 137999044313114) (lf 2105553) (lf 2105553))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893667069982) (lf 1026915279751774252) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426767385) (lf 139654620758136) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056315) (lf 138001058709546) (lf 2056315) (lf 2056315))) (node (node (lf 6375596055) (lf 1035944471856726100) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 8412724198492798189612) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587355) (lf 8265096220299510841420) (lf 17114587355) (lf 17114587355)) (node (lf 3326223) (lf 666609712812425228) (lf 3326223) (lf 3326223))) (node (node (lf 1400875) (lf 7527172385566955733016) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1008926169741606964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577847527) (lf 9371981942711529554020) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 882806691967041556) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 3449251) (lf 8781532975879558823974) (lf 1155085)) (node (lf 3557187619) (lf 954868679756480552) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 126456722931776) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 137999715434528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268876933) (lf 136348770959412) (lf 10268876933) (lf 10268876933)) (node (lf 35738356162593) (lf 105564659515436) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762026649) (lf 8486457142587358347328) (lf 136903762026649) (lf 136903762026649)) (node (lf 140754267570364) (lf 1103500667773452336) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 2886000675) (lf 1026904284635398168) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 900819985864507444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944728738600517712) (lf 8486529206778466173004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326235) (lf 792710503452557324) (lf 3326235) (lf 3326235))) (node (node (lf 26941055131661) (lf 8634031073187070640152) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 105565330604086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1130500272888872972) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 972867685371379734) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 936838887815544864) (lf 1597573)) (node (lf 846771849111306380) (lf 981879282806915112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989319) (lf 8265042165009354391606) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 1130507970007253012) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302673) (lf 774702701744422923) (lf 972885284000301124) (lf 1302673)) (node (lf 11437512784544503480342) (lf 1026937269984591912) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726246480931749908) (lf 139651667968076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958517) (lf 134702523777060) (lf 958517) (lf 958517))) (node (node (lf 118759605084308) (lf 15301959780) (lf 118759605084308) (lf 118759605084308)) (node (lf 13624713411) (lf 7527172396562072010796) (lf 13624713411) (lf 13624713411)) (node (lf 1126021967331868874) (lf 7822338331533634011208) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249018081) (lf 1130512370872401982) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274378863047984037892) (lf 1026904284635496472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 918839882200645684) (lf 14564270279) (lf 14564270279)) (node (lf 15369789603) (lf 8634103163766457532500) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 828755799320117260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3424613) (lf 7969759141945038684196) (lf 1220741)) (node (lf 16040468655) (lf 126450682724392) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 8486457137089800208438) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 16443179030) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 126450682626055) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 1117018059967332392) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830153926) (lf 128657893703776) (lf 135254830153926) (lf 135254830153926)) (node (lf 17114783927) (lf 101166210834470) (lf 17114783927) (lf 17114783927))) (node (node (lf 12617728140) (lf 1008916274136809483) (lf 12617728140) (lf 12617728140)) (node (lf 55531042021381) (lf 8265096202707324796972) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913153249393756454942) (lf 8412724213885960978504) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3383707) (lf 1130522267282505802) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952419553286) (lf 119856968712216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979607107) (lf 981896874993221684) (lf 58829979607107) (lf 58829979607107)) (node (lf 15369789605) (lf 9371981937213971415130) (lf 15369789605) (lf 15369789605)) (node (lf 3359031) (lf 6272631656766815633428) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13422952580) (lf 3244399) (lf 7231916401692590342182) (lf 13422952580)) (node (lf 11215908654132681342992) (lf 13422362664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206729) (lf 9150611981338590085174) (lf 15101206729) (lf 15101206729)) (node (lf 140753461969072) (lf 1130500273828397082) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 1144008871808237612) (lf 140200686117047) (lf 140200686117047)) (node (lf 16711885013) (lf 8486403099391829803072) (lf 16711885013) (lf 16711885013)) (node (lf 2089211) (lf 1130514568553513002) (lf 2089211) (lf 2089211))) (node (node (lf 14966841503) (lf 1035947770391609434) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 9371954890327439704108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587343) (lf 9150539935839179931724) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 6493920523659648335884) (lf 3277077) (lf 3277077))) (node (node (lf 10994736874783114616842) (lf 8633977029991542095896) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8634058124478159274122) (lf 1144034160575987764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 9371999958209550696550) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9887797121270329483274) (lf 3187075) (lf 882806693443436586) (lf 9887797121270329483274)) (node (lf 12282388643) (lf 1035933474257109032) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 112163608428616) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 16443179040) (lf 2007251) (lf 2007251))) (node (node (lf 954846693886673028) (lf 12214255627) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691421873) (lf 119858310889516) (lf 106115691421873) (lf 106115691421873)) (node (lf 9150593986187708924056) (lf 8412697187890150195264) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 14093884496544902529086) (lf 138001461477438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15235063971) (lf 7379472332187444281368) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 1026920777309929524) (lf 15503843527) (lf 15503843527)) (node (lf 12986944727638820388896) (lf 8634112166567665778764) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 828747003226963980) (lf 3277089) (lf 3277089))) (node (node (lf 11068262641749675245580) (lf 8486511163792654336024) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 119858981978166) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261609034) (lf 1130514566540247052) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3178833) (lf 792726996127137814) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p40222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c8f4817923de47a412387390dde1bb436f91eb230e05140af815b061e0bac1479200a3ff47fc04d51fda3fa026a901c86f0ec9480603791e523da3bb4023805b021247c61158e411d02398c02880d5017604048f891ff8eca21bc3a851fd8ea647ee88a8100a30f091c37786ed0dbe461a3d8c09b0ea21cc43b281068e6f026c3aa825f0e6e1ec28f6c06900d639728f4c2470dde1bb436f91e923d947e643f8760a3d347a4123809f038e47de01e91f58bda017a8e3c051238d47ce084805aa3e3390478b80510846026a8f7c2a503891dd64308774a3db0bbc17982a5061d47a6377824700de479410c91e8a3d71bbc37686df013e461a8f4c01d00de1bb432f80c5011e115c02f51e78dc21b7c5138a2b0c4a28928f2c6e1030207c28ebc5c706ed1ce639c91d70d1a1a0c01e805f23c70e8c8f0c3b70979477e0a781008e731bbc39c91b582b604fa39cc73923b608f436f91b505dd47764408770a3b71bbc37091d9843a0884039824323a5475e39c86ef0dc21b7c04e809f01420bbc13480c1043a475611091d382f607c28e8c87f0fc1473e3a887310fca0dc278dc8810e9d1ce639c8f1a8e571cac8e6c77902d5472e0b4809b233f467c3bc51bd8dde1bb436f82eb05e608f418747398dbe46f439c8efb06020bbc8e4c09f04e11ce68d98ee90e7207d475a81f72382381a8e3c0d5238b026c3a891c38e621d9408151c1808e1bbc06081a500b6009c08b813d237f056c8c051bd814246cc7748739047a3bec0fa8eb503ee381c0558047034a009c8c091ab2377045c02d51b98ece21843c651ab8dde04f28ccc77b0eb722043ad4739a3723c6c1808efb2332285439c86df034e3ad40e68ed123560a9417951b9a3321b7c17791ab942a1ce4123823d1da23bec0e681a71d69466637186e10d1a1a0c0af815b1ea246648d551b7912621a28dac3011e3546ce37081ad80e606b28d8c0bd1e9546be1ff83daa21701d488551ad8e6e1e3a8d5cf432353447c26051a7807a016a8d2c89510ab221c42a51a38f1e026c39b8754835b090c0f641a7834e00740d6425b84b6468604d87ad233f21fc3a651958dc61b8405f825b0f5a1cac3a6809b0822104c8ca519d8ac6466e2b2816ca33339cc371850915fd465e37186e1083e106c8cacf3b223e3d0a8c9c1170279464636f918f813e0284179518d82f207128c5c2471e9f05e40e347398be21ce47a786ef0dda1b7c030805f023a027c05080c7230f0c3c1774f4f8d1619ec02080430b893cc6021805e9bcf1aa48b186fe8e73379c37085ef0e722dba5b5c02b03491ce66f385f11e9e1b7c5948b730bca2dac3578597230e225c39c884b0b9a0e241c38f4b1e62462602190f0a30f1b7c5b986d7059e1bfa8c2c0c100bd460e448873f1107220c37551818dc645f603881309bcf0b3c6f386e10dbe1b5c3468683218e2dc48be8b2b0bd22db42cb86ab0d9621c439f88470b9a45fe1b584bca2fb1b7c7a784d70996263c8a78b48a18f1aa4863517b8d1a1a0c8bcc381086612ea8bbc68d0d0612f2176c4e50b110bae17680ab05d545d637086df0496192405682eea2e71c5c31e870ca2e31b1415a827f05591f1e352834d09491cf639e87c6a2df1a9426f86d4830b060c0c28696a2670b2c899516d89362054366873b8e7621ea8b1c8910e7e458a8b5c085081945a6354914ca2cf21cc3dac8870f69459643a87390fa60be28b1c8710d91458612782f8a2bf10ec32f515d84fe00b28adc6b90d421c8415b86d48fab20dc39d87d505f545660bf802ca2af1ac4380515582ca0bea8a9c7cf0f7f224c3df51518aee203c4438832a29f1a9423a84e101f2129a8a6c6d90e011ede3db82fb22971ce43e951499122224c3d9514785124436375910d0f6d451613a81b50531450e22e865e902321dc40851418dbe1ad4386513f81ba1a5a3b7c73b0edd44f6406881d9126207289dc7390f860a6a89cc8770f6d44de1378267016144d60c4824503d544ce042813ea2631a2c33e90dea25f090c0f4512d879a1012895c577106b21d443b8834a2531ac41688298a24f006c01483609f733ee40fd908ca24b05ec10781e8a247031c02d5121876e018287ac32521e9447e03a842d064a0f7a88ec25d0f0e21fc3d6511b8dbe1c6c88cc2c90ded445e3f3911590c21d9a2eec3810baa177434b5113815200b2888c69b0b76443e375883f221b21dc444417f82fa05fc34b44b98d8212e42168380a21710bc1ef510987660172883c4370161441634286910975440e2088446904f21fc4135101876a017a87fc6a10d6a1b5287ec6df0dc2335287dc0c700bd43e61d7805ea1ef21fc3ff50f580ea10b41eb50f38d0612ea25fc4bf0d0e12e22c1c5830ded43a603a831f21d10e4e2138393063a0e02878c0c921df0ea402f50ed884e0e741c050eb81920ea402e50e987fa10941eb50e78dd60be444288870fa14396346867f21c70b3437b50e18d1a19fc86fc2cb0ded437629686dd0776186428686eb103a436e4498882a1b309140f650d7830207a286ac6990d9616d4869c873107b221c41e50d18dba14b431090cf84021bac3d4886711154336294850ea197113c23080b0a1931a6435486d90bc6188c863c6cb0dfe431643890c391262242860c69909a21b3a85fc6990d5a1b3223dc47908f600b2364c6990d91) (q (ReplayFast.packedGroup 6 0x46464168734a31b08ec0e2516d8d9643f63758873110e2212879c1691ca3470c3be4e458f721e5e43387969c1700f40a148918d061a3425d481f8dde1bb408b83088d9b027c8f7425f8d9a38c436686e30dc232d487e825f248a492416786ef0dda207c06b91810616057472986fb0a72395465f86550b15207e366867b0d1a207c25384df229e0b0c720481f8d9a382c370825f248a49243768ca91c822e5c07389c70576334c40f84c3098e132c24a8cbf191639141d4858c903f047472846cd8dc2301c87e86b10dc632d412f924524920b3c36b868d112245b415d8b9719a61a7c8a78ca908d614ac87986cd10e6221c40f92630a1d45b637786ed061143ce26186e10dda131c2658cbf24a2322a877c69908d6133c295916c8e771cec40a4e6f84764632448c6e1180e271c12f8293248a492416788911cc60b0c37786ed1cae0c2c0878e6f09d23876063806291231bbc376868d1122035c8c0809f02ba0c2487982c31c2f13a4031489191221b844e386ef0dda385c70e82c30616384411d810f038a38ac00e84e921f522463708b97138e1bbc33d86ed0d1a038c0738ca9094e137c161830884bf1b8412f8e431cca3bfc8c88e1f1122495c4e348918dc61b844948eff2322387c8de813100361bbc33d86ed0d1a224479384a71952125478e91e5197e050c2c680c121dd479634186e10d1a131464583970979224677f91911c3e13b444882bea37b1b8c3708cb521fa1a340ae8f291d0614e408590f3197e139c4e351918dc61b8465a90fd0d1a035c8c0815d1e5214e48798cbf0236139416148919dfe1b845cb869f1d06042c44889c684bf46f436f86e1172e0bac929892904be46ac34f925911231b8c3708cb521fa1a3415d889119a5097e37792231cc6499472f91911cb2064c0e6825f1cb6086412391e4a323464402591baa4cb1b7c18082ea912349844388893112245a4931c5350a7243cc2738cbea4c31aa436551bda37a056c731525f8b1a158a92ec89524b7221c40f5259a37e464400d805aa4af042c74152558a6a12ea43ac87710e91d563aa809aa4a71b84536525188be1632927d23d0285493634c86a90d9a11ac29588730936203e443880ea4971a7c0858288a48b1b8492290fca4931b8463c524585a2301a921c4590cbd4906790841d1e55489603886e1244948fe0ad82f2a44b07bc0f6802701564602457c893112245a2398ce5d0bfa39aa12fc24f04be1cc412588af244a46ac71bc03f1c6d48961278731049646fc00d8e36a447035c8df48af849e097c398824b0dde22ba8fdc5db0c913b5e0bc81a484bf1bbc12f824b1dae22be08b88af23cf056c09e48af8dbe22ba8e0c2b905d53b5e12f824b1dae38de36f86e100b6018405185ed0c9122be17982b505dd18a636f86e10c92103c39b425f849e097c4578145230200a403886e31c6e1ce48d986ed0dc218a42fe8e9b07be109432f4e9b9d1205247244e378dc22c1a457d2231c62051c71946299cf6052471d425f8c520734457825f049e48fc92181090e72089c02991b3022e470474d8e371c2601ac0bb80cf23f6479a8e0c24f247e045c37791c0a3cf014c3a9878d013618ac0e051c1a382050a457c0b3017e02ec74692051ced18a69218739044e06bc02986e30d161a0c37091e7144e22c42f18629223e468491280bb2481097e9218739044e06bc371868b0d061b7c370828f05d60bd412f91e7144e22c445785e3244a02ec88f92418bfa3a2212fc6df051e0bac17a9191044e014c8d981cd0362491412f8e9b238248146fa92411dc1491e04d8f1b0f39097e035822700a61cdc12f86290f5a07743cdc87f0f35491605b80bb1be2470473b52438dbe2c2a920c067240148fe376923b0cbd48f6060805aa2430104890523b81920ed403152298842107420b840f2452484c6ff8f3d073a461601e9184a473057c05852378dc61b8476f911f1db948d6437878aa46703543d8518783f607dc74d4ed78dde006c01e91bf027d1cc676b9187245a38e439881491cf1461e370806500d201ac72d8eb702b6461a916c0bb1cf11cc676b8e3900a21ce4762822b01361d4439887651cf248b4084810b021e385c766803f224148b6916923180a2040a762c6e30dc210742108ec7223e3b123d8c0510f6148b606680d5245948be05f809aa45b46fc72d522b815a0bca914c6e30dc201d488f83db1bfa0ffc79a52278d3e0a1c8b386caa44b46cc05d8e7aa44705240a78e56a4433b1c2e58f328e8722043a151a1a342097286dc6770dd6436c4344701a3061c0290fc699230645a239fc73f112245328dbc677236e20ea90ec8810f39486e0a3809b00f648663a6887f0e81485e3779215807a00fc0a051af884a46ba909c41d08423cca908c7510135483e43787e4a41b158c25b520b8f1e20b43f4520980a6015476252078b9647a28d7c06f0dc61b848d751e986320dda8c3d1810486009c0f84eed8dc61b8420e84211de6447c7784ed7a30e476c8d991e91dda3b5a8f8c76502013bb639c918723d2091c37786ed0dbe01ac776830f05d60bbc147809f028a057c0ad8e411d0247c4084810b00b600fc70e520580824402900c0bf082e1cda457c6e10dbe289c51588af0c52096a776d18723d23bb28f7c03f00b547ae03a8425016147a612386ef0dbe0a948da82f2a30f) (ReplayFast.packedGroup 6 0x1a0c3468e3b018e3bfc90b805b023a12f271dc6830c9e1a2c2f1868f056638ec7638e491e86488491bc293180938ee627864f0e621a3c34182b3045a47b495e9237085238ea91bc0c70dc61a0c36f868d0ac612f427384e300c5333637082931c8e39549888ccc9c771b8c3708e3b196a2ffc2fe92371da138ee90992091c7648dc76892779d9249dc73c5237a41205dc1498e471c66393472a93110b9602f49564e3b81461b8460383bb17f61024202803d21f1313e32787310d1e1a0c159822d1db23b7c75b8e3b1dd2031c149841d25b20dac62792bb246e0e7473d80b51bea00f402f52378dc61b7c21984af0ac61bb42c64c4f8dc61b7c77392370df6313a96cc68b0d063b742f1930f180936c67948e830dc61bb4370858b1e4615bc6d852af9ea21bb42c592fd1e951cc63988e0c887310e41b58427255e3c8496c8f40a55f1bb42c5840f045a4abc7948ecf1ea23a4c7a4805324ef02f493b8f2aa55f1b8c3708509255e4bf474187390ade17f46d852fd8dc64bfc97e531f9e7a02f474452d39e4602f4741422da5a608bc1168ec2a5a74b4c76c531d8a124c6e2b7853e8ebf21843af5319886e47ea98bc40f08320a5478f531585ee05a2988d3111ca94c4e7798ed30bfa3bea95ac293020d4a7e94f92b51da510e632d8438a62317f471d530f9dd2172c75b52d384663ada953c09b25a61d32948d291254d4b7617b92a69ddb3bb477d4f33881e4b3496e8f32a5d307b476c52afa5d24c3c988931325fe4aba989cf23084e3c7a97fc6e30dbe4bfa988d30f1e96109c79d530f885610d479a530d8dc61b7c65c89150df602c40658f4aa55f1b8c3708f391dce3d4488f92af1e814c2e29a9306a61305440a78e4282a705440a98f28a60f10ec376856f0b161b8c65753058fc61fd644087f4a60701cc11c80b087b701d41ed530184da02c297fc6fb197137ce75b927b1be54bf674a92fb8ade32ba97ccdfb24f63b6297bc0b100de04fa97acf230b023c9a3f0c24908261b7c37086490b8e1f82979c6e30dc20f7e03a83de8fc30dd43f092f190fe1ffc22452ef80ee0f9c20486df0dc2326c64f8c998c4a3262976ce331d2a0a4c975c5fd180d4ba621484331e694b9e11d80b09c0f3ba493d8e069e571dc43ce8f2a852b092414a51fb8dbe1b848fd52bb82a201a495d51038aca440a795c22f02a201a479552e5885210dc7a552e38dc61b7c37684330ac602c425780cb0b1947ee12491fa9e674b8c79984110c9a3cd2971c4190826193479e52e1845208cc75c52df886e054403492dd1d6e4aec71d52dd8dbe1b8412285d90c914aee06a82930f6133362e58ccca4f708e493d4f2b8bfa4aea39cc7391e554b6e376865ea5b33d0c37d92d79e7a1b7c376858b1d1215bc66152d581060882969c87f0ffe111295bcdff043a4ada968c45d01614b3e0628220a59b01cc370824503e200ac371843107bd1d5e3ab809aa5474a8c965ce530a123922964ce55083a3922963c86f0e5d4b0e94c92c2a58b1b8c3708f1f1e52447c2848f20a46f48dc2848ee6a5873b641188f2aa583072c138828f05ea0b5a398c7311ce54a661179298a57f0dac95ec6830d1a130294dc6ef027d49ce37186e11006202443787cd0fca1d5c1b9809b06220c6411783df1dbd0efe2b79272852b1b7c370929a802b08bc0098015024e0efc0f04291852a0a4486d52bb83c2004409151f181aa21bc8f85213a4263cec20c8f42a56f07dc95b52b98e9a026a95bc2f715ed4ad694f82291db14ace3278e5ea5634ac411a82371d854ac676882331e554abe2fe8cb4a347468c0de52ad9caa1b8c34586830dc20784666879d0bc6220488f874f1c92107404d52ab83760b44538528f8dc61b8420e8421251d21ae443886b0ced4aa63c7882d0ed2041a948c6e30dbe4a441688cb8a54f1b8c6384e519ca205aa952cee924de3ad2951c0d502454a863b2886f0ee6048a8d4c6e30d061b84346806b00da46a476f529f845e0894777529d815a02ac36f86e10832107479c8f51253717843245299846e3ba294bc2f704c14a562b78448a527023410f51978846465a948c6e317fd4a3e744911f1d0d467e04d919f02dd4a360f98270a517387c0678102a513106c04d52879dde0a4c71e528581aa053c0358293024649ac941d2030ee54a069228c789e37005c04d8f1b0e591e8641687a0a3a701cc8e9526f82f649ba3edc86f0fb549fe0d381a924fb05ec10e47eb8f9a1faa93dc06f0dc208340f65219a432026a93cc17b034949de44092758e9e026a87bc09b21ee110a939c09b089243de87b874ca35701cc8d55271818609c2937c6e100e608240f7526d84d6087276bc04b1dad49ae06a8100a4d3056c11e82eea4cf01ac0ed52618d324982932c6ef047609c404f80c324c7460406b8142a4bf094c17e51e58096011c0a1514ba2961e528dec6ef0dc2088410f823903e146ae37091bc9cc7480c3be4e378bca06a2706ce6323ca46ac70686ed007e016c05080c91c6e197a731d1ab1c1a045c73151e5a356383412f86e30d1e1a0c36f86ed0d1a00fc063805f00b6045c08c82ad23ca0b7492c8e71097a0de41ce925ea4b31a0c3469254a4af1b4c163525390121f343a551e58d061b7c346823d05de057c25d47498f4220b43a451c390ea1f4a8d5c0e3235546f60c0824103e1))) (q (ReplayFast.packedGroup 6 0x3b9602980bb05ee054403486e30dbe3b942b1919b0efa21bc3b28e5501aa4ad2772c05300e61b8405792e503da07cc1089195039a3ad2767c6ed0dde10e4185812525363bb477292211d9d3bb637686ef06161a3c34192371d253b96060803d0dda1bbc1858ee502a201a405d805325c2107404d875110de1f9437686ef06164884776927725b53bb620e8053240e3ce2772cf510a124b726fbc6ed0dde0c2c970815100d21b8c36f8eb91cfa3bb477d92211df237dc01e80c11dca158c8f4858d24ee45da772c053085210cc77a8ef11ce20c642e5875110de1f9402f838306e537de6fb80b51dc9475603986ef0dc247540f652218d1e1a0c91b52098dda10e4092824d0f164a6c03780c11e6702c4703c4290cbd1e2e21c9220824b049412286e100e607c40bd81ed03e610e4970815100d21e2c7638ef31d4e3a2402981cd05ee02ec799825a8f1710e4370812500e609140f886df0f16027c0568649003a47d23c5c6ef0dc201cc12281ed03e205ec11081710f1610dc06080b08f171bb4377830b0dc64a1406080b1085610d42c592090f163b2473c8e071d9d1e2e034815125c23a643a8886f0f161bb4377830b0d1e1a0c15992910a124a8475881cd03754a1637186ed1cfa3be40608509016210ac2c592fb1de9049637086df024a02b40558649013e47dc94d5277873a017a937c29317ed48869378ecf0a1249da092c439024a3bcc37786e30dbe1bb41858e8905ee2414060803d1da610dc2b191e90b1a117c02f4ed38dc631c436f8c7d0dda3d0429c8c7323d21622482cedf1de61bbc95b4125824a10ac21c92e102a201a437786e30dbe1bb4370830b1da63ae473c82f70176241463c8c71077a142404d8ecf0e9a158c43f85650ef205b2769c6ed0dde10e4185812508564b8403486e30dbe014c9378563253603147698177250a00f491092af25464acc952825704b2076c3cf886f0f164aaa959d2bb1c654abe37082f718f20eec636845500bd4a1621c812500a649bc97086ed0dde0c2c21586e30dbe158c94d8ed31cfa48849518ee5254a058c9428e3ca55b086404752a58dc231e41dd845918d94a8e34786830dc20ef463c82b324893b9695d8e3c9da71b8c21586df0ac6160437686ef06164b843708ed31cf63b9417b80bb244231e41dd83bd18da4b7c20184551dba3b6c1c38c6aa5131d4c04d526f80a61bb4377843906164b840a880690dc249bc93b85091d260bdc05d8c79077a026c3a988610f924a8416b52778dda1bbc18592218d1e1a0c910526f8d1e1a0c77c92378a1248861599290824b049421c8eb90dde1b8c36f86ed06164a6c73c80c1007a0bdc638850924423b3a917c411245d049621c92e10dc61b7c376929b018200f40929221886e158c2c691e989ce138c02e412580a605440348e990e9e22043b892a302493a667388ef51d1a3d2405d92889ce3104404d80bf017a39f2736c399096d399e376858b0dc63b4c73d8ee71dc2381e17b85090ade33f2627c0d1024510e63708439014a02ac0a28c4f1cca39ac72d806d00a608cc70387311ce649bc93d81ed03e2107472c8def03e600740198e6711fa02d472b4e6787d60f9c73390f11cd9381e12792b2989f10e47038c4e9c6317f49404e07813e4a6c01e8dec9be7142497f92ae999b1b8c3708c0717fe0eec5fd4c4f8872313c3778eff027a045c3664c4f8cb61a0c327868b0bc61a3c6278ec71e86488415992371c91313e21c864f25621a0c34585e32426482403481450d1e0acc94d807724f6313c7038ccd24ee37ca703c6e125d64b62627d21300d23b4472a8f4b1d2a0a4c06a872d817a1ec221cc6e1087201cc11c81f11bfa10e403982390e5a031c058864f1ce6396c7358e6524f61a3c34586830dbe178c73485cb056638c41498e0718ca102437d84291ce11cb621c86e100e608e40f88dfd0872075c62792f924de3a940198ec300a6193c92087391e4201a43708073047207c40b88f1f0632172c72180d5002e1cb444087e323d137f6063801d1bdb0e8c02f4c4f887201cc370823903e2313c00e80c701620de61bc805e989f193c958843900e608e493d868f0d06484c15992bd2552313c7638e491e7a37fc05c92ba989f49ec204807324de08e437081ed03e607c403486830d16178c909920902e2075c6278dfd1bda37cc7648e9907ce02e4019921b1cf137b61498e4d25de37b26fed27b03ae1b7c3708e071bfa37cc9528ec89c0f1b8c3708e07189537f636f86e10b963cd46fe92a587ce30cc3128c369c0f318c1dd8c30989f01a472a8f4b1c0e4a9479d80d5189d4aa60658e3b885202c2627c31900660f9c05c807d002e4b1c3a248fda43201f221cc4390c9e4c243984439a3da1b8c36f86ed0c9e1cc46278e3b11fa3c8439c80c70bfa10e46d88563095e4aa42c64db186d64b146d892a9873a3b3690b805e91fb1a3c34182b3045a1b7c37088fd1d8e39247a1805302ee03541498c0b180e189495481c091fb1a3c34182b3045a1b8c37088fd08723b3465a93110bfa0a4c7684ecd91fa1b8c36f92a10ac612bc9568ed11c723b34795805101aa22043b18103021e39e2956c0c70dda014c1498e5525923cac440874f01361634719839d016a017c01e8dec887310cc21c52a18a124b2c1498ece91fb1b8447e8c072622035495081069c77) (q (ReplayFast.packedGroup 6 0x4b6c0408295002a076e90b80c90d061a343c5401581020a5412481530dda1bbc185815123564a7c8f691fb0152028c21b929b1cce142c01e8e990e9e1d44440886f0ee21e743f2801503b6017c0e383af02f2101495641db852a142c2e381db0706017a0edc29106e63ce479a8e870a124c2a0a9c65b02a63c8404091ab1db2193c39c85fd018e3a0c37686e11e464a6c01e805f076e0ebc793858d080a3c742ba83e31ae1054e32d815305ae031c040864f1e8646ac76f8151258608ec8f68f3d263e105c04d81df03b50b5e0288e4883b7031c11d874f0ea62204430879d0f92076c16b928c83bf46ac76f817102ea071c753804123e9054e32781530102077c283865b0126031c8d592c304761a0c34689170bfa3cac440885d0c5e171c0e3801d00be0edc6fe84bc922f46c474a4507818e08ec8d586830d1a39ec05e80b51dc237d4283803d0f171e2c02f41df8cb6077a283c429018e0e7402f8019007a010c971840b0a9e119a0efc081235647b40a9864f018e0544961850703be245c2198ded0746177c492c01f0701245e37092130136015449285fd1e75077e063823b0e9e1d4c44088610f3a1f2416b827103e6077c0ed817102ea071c8fa80410bfa3ad216bc0c702a208ec17a826b05ae4b0414791f50f5b00748c6473786f612f2283d1ab258608ec7748ee1083a141c76e8dfd0bbe071a283c0c700aa0c6404d875110de1f941b891ab07060e1402f80431db510e621c8e8d017237c221cc0bd016a380a148c41908223cd20a9c0812356054c7908ed91e52031c28482910e7217f46d892bf1e3d0a467948e830caa4c1c79141e181361d4c430882b0a7d054e04081531e8207847a186fb0cb64b5a0f0c6830d1a0a54260415382a6020411d91ab23da193c94c80c7087209c40f981e10e6e141c04887ad1ea23a4c77385fd0522077c755828f0f3e058c8f88e528f5b10ec11d86830d1a14240b0930d084e130239bc41b083a3d42283d1ab2532054c8f686e10a0e3d4477385fd124a491c0ef4507a3564a640a991ed0a124a4414792ff246639520f0d1ab03c201040bc91f5038d10e60a991ab23da1bbc37683090872078409f80c7007a44020f0c5071be63a4c05e841103c1141e6f98f4883c31bb42c592990dc2141c6f98f511dce17f40ba8925248e0782285c6ed0b16015479c8f351d0e15bc48b4295886a0a52283c6e31d6239dc28492fa8873010489182b51cdd02060408e5b00a639ac03684391cca4b8472f86ef0dda0c2c72b814b0176142c739841d01361d3443f87ad0a0e4b6a285ce651cb6383428583bd25b9142e03680bb0296014c04d875310c21f243a6887f0f5a0bdc37092970e6e07cc2858e5d0f0f01cc86c450b83ee0b5c6f781b5018247dc63b4507a52e03240e692051cb1049602190ea8103049421c8f2100d23a0c0a3808124823bfc7778e8301763b0c029822701361d3c440879d0e724b6c06483b50a16017c76c80190a0d142e11386ef02ee17f40ee81f503ee3a946fd8041232648f2283c0c90dde1b841da920500be007401e822103dd020677f8eef1d0602ec761822700a61b7c3708507086e020421d80c91bc6142c2fd8ea502e6379405280ab0c92171c0de878710fe1eb412e81f303ea4ba26fbc2450c91379605d81470dc61b7c2b1856525ea390c06a810f1ca1378e341868d073a1e2e1d984bc8bf7010402f450b839a017c0208ea4810310dc7778e830176051c37686ef06163b0c113805300d21b7c3708f231ce21d3443f87410a1602ac04f864923ee47d46fd802f00820f9c04091d5230d142e371868f0d061b7c37685630b1a139c27282b30589141e3268e83028e01a477780bb00a6089c794841b01361d4c430882b0a124c6c79142918dc238c2092c4390dde1a3c34186ed061604947638ef31d120bdc159926f1c9104966fb80ab014a1bb437784390616049434786830dc21e2c29a82b31d8a07b48ea8211052239e473e8e331cee0a4c0e68a46852307cc347868305664a44283850b25c2054403486d71bca0bdc05d9249077a3b3c2fd85f91dca378c71c829117ed3b9602987369d9f3b4475a8053039a096a6f2c68f0d060acc948850b1d7237949438bf7248a43740468bfa9d8b1a3c34182b30dda1bbc18592e10dc23b147678e7925da39ea767d29102a201a417b80bb24920ef4988805101361d4c43087c91d9e17f495d8eb69d9f0544768829305ad3b16370931325013aae37186e118e231e428485fd1ea137de21c812525c2054403486e30dbe37dc7638ef31e863a2402982f701763b147678f41253601dc755856323361dfc43087532452026a755c40f1d553b3e744815100d21bbc8cb809b0e9a21fc3bc9217027e05b40b480c10ade15b40848f3d22123cfa762cef31d120bdc37686ef06160934482806f007a03047998ed29bef1bb421c812525c2054403486e30dbe48246fb8ecf25363b1473c8e95007a0304772856323d2163493b80c1007a47a48bb4ee580a64a3c03986e1015e10a40f68e8d03e6084405f8e77039a4682762d2e102a201a437186df05ee02ec7728ed11d8a3bb42b1919b0efe21843a9809b00a238e2776c6ed1c0d3b9605d82f702a201a437186df00a63b9420e809b0e9a21fc3bc919d1d57014c03986e1015e10a40f681f30422480412d81cd1d55) (ReplayFast.packedGroup 6 0x129e35284a68a431b8c29046158dc21852291c6e30a45149637185248a3f1b8c28f45c58d461712255c6a50955129635284a489531a9425446138dc2184a307c6e10c1d1b5635086d48a4f1b8c293472d808243ea395c0c9240919ee38c86f68c5301a4627450b8b4e00b2283c8670f510c361648218860b192c37b429581764c520a8c15100a60a4c935425f8ffe111a0efc56308fa14920edc6370e2e1c420b7c82d0f95040e18686f30609026e3e687f6802b0104891400381363c2404d8eff002a000c04d81030e9e1a3c34182ad0dde01c428391ab02de4604055809f02ba071402d81790432023c0a18119112105be3a7802701ae0714314811f014204c61db805e820700543a7809b0262027c02f805b02de04cc081811e82df1024878840a826300543a7809b00e21bbc371813101ae050c314811f0182017c081c3b3075a1012066c01723221e3a04dc003002a05bc8d5929f019a390c7908e831dde01440a4850b00da02ec70f8629019e042c08e8f270136057408191c4813700547218e831c3e042c0018eef01763c84036874f029201448d5929f00e21bbc0a183bd01823c8c02f90f1073a0e0c0ef8f1d1e3e026c18a91ce819b000c00a80cd1de63a2428580bb05ee392471180cf0c5204240288e891d3643ca066c16f002a142c314811d019a0574448410388364a72066c01500061bbc8d5929f0c5204240ed815500a21d3c03886e30262050c06680c100be0e0c0ef825f02061d9c43087530fce1d94878839d1d0a3a1c18a837083bf103c058824903be0e74909425f800646ac94f86290212076c0aa805100da1ce400a874f0dde050c060805f0dc601c409880cd004e0144036800323564a7c09086830d1a386414a931304be0a3c16b8767097a21841ce87530ec90a5612480b1038a10ac147872d1de9076e036800323564a7c37686ef061638cc71e82f703b61dc420c92c9052a391a0edd1ab0dc2015449b8e47052a4c420b7c003002a05bc7218f211dde1d3c2858629023a1a347938e831c3e042c76182270292076c37786830286030402f83bd0e623c8a1dec0bb00da48bc2ba872b0e9905be00a81db0d1e1a0c15986ed0dde000c185867b0d1a0ef47638ef31d363a24724874f0a160a4c05d82f70c52388c16b8109023a1d842538f3f10fe303c3bc849502de3cb42ba90f11e790ef600a868f0d060acc37686ef00060c2c94892e10242097c0ed806d077a142c31481090ee205543a8809f01661e2c04d4751802a000c347868305661bb4377830b2522048412f83bd0a1618a4084811d0e9e0eec02f8383076a076c970806d0ee205543b2874d10fe1ffc3c5815d0ea2033c70c8e271c5638b42b58443017638423c5c1db00e21b8c09880cd0ea11d960368e7101363bd405d8e8c8ea305543a6875110fe21bc3bc876502020a4c75c8e79245a4c523b8ce331c7a052c39cc0bb05ee472a314c74f0dde493a285c0d7022e1b348c042d7819e042c08040038006005416b8f211dfe1d3c063805b04760474285822d24b23ca2285c1211c861d3c063805b022e387c067811d1e4e017c1c18e83029201448d58ed91e464b4c20885750a16097c8c685fd004e1ce48c08295015a1f8478f450b82120144147810125e21d8216bc003047646ac00a86ef0d1e1a0c37682d706120ab49328e6f231a072c10f801d004e171c09980c3247a017c8c0811f070602b40a2815d07660e84784812104be4a44038806d077a142c0288e811e1a3c1478b80bd24e64a52285c0711c9a38cc7298e47017a4a5402a9272845b01c40ae92a8800700540018f210e9e031c377805b045a49ec0a181171dfd08b63a780c700b601b474181211c8605240ed868f0d060acc12f822d1db217f439c86551e464b4c208809b0ea221bc3b28eff0212052408b928a80070054347868305661d3c32792b1018e048412f86ef00be016c1c181090c52489493d81f30286207c08b800308ae142a001c0031e1118a600a868f0d060acc32782d70c521a2c347818b018e1d3c02d805f00e21a2c3468ded076e0ebc08f832f01ae00b2314c0c70e9e017c090825f0ee2115c314474f807e1d3a3b8c0c70242097c02090f9080a18a63148f088e9f1bbc7054731873a12f2314d3110c52333216bc2d7023a045c06386830d1a1cc401e8ded09791cc637781428c530a4c75b85fd1da1142e78485079c82141c666400380da000a283c2931d8110e60cb90d485af031c377805b234e020601f8142800710e494881db077a0eec7208155013602043a6800310fe23f43ff84451c05076e02880531c71020604d874d0ea221fc43787ff0eca111408082931d91005604091ab002a39ac39882951cd2106418c81db235647b47328e5702960a5473480551cba08bc72f80bb01361d4443787e505ee092416b817923ae071a16bce5f052a39a402a8249235639748f68e5903ea176c31441db802a02048d5864f0e61054e2ed81c6802b005406483b51d99005600a8f21010246ac8f6815325b6193498b8e83028e3bbc05d91ab253e0a5478f805501361d4c430882b1e4647ec21b931d1e51005637686ef02a60c2c04091ab0dbe1b8400a8ef31d12241417b803d018231f463c8ed326323d0c31291f518ed005600a80c9242e49dc0ed8014852305e40d441df882210747a5401582a6)))) (q (q (ReplayFast.packedGroup 6 0x1d328d3c6a1234d470e1928380a37720b442b51b1811a08828d4c28b06d319cc2dc435f86be007c1b451a78e3a1bda8d1c0c5011d46760248401063e0d828cdc2750f7a0a1a8cbc4590b19465640a87a8a32714e42948578a32311dc253518d90e63d2a77ac6171de9461e407883d0b6619c424c43f98a660cf41fc517788ea136c253517388ee12a28b7c6e121f5455e36284c0a26b0d4c255512f8e464942892c5350df9448e13a82d1053544263c7881f0c05441e23a84a6a2030d5c2e250ff879a3ada87dc7230ded43e641090f390ea1b2a878c6c5055943ae2cd860ea1b30f3428f50d7906615da866c6c509c212ea288c5390a21431e40a887b0d913d4623588211022126a7a5c6a90d913d2612182ee9e8721cc3644f418e4a1bda79fc1650afd3cf619885b29e7703f42544f398b3e16740164f35887615da799c4c70936038c0a14f2d88ee147a795c47d0a413ca613293009e4f11642c54eed8a563bb2791c6410c7e02c4232858a9e4319040584f1fa3860bea78ec4db0b113c5e07c84a69e1b1af43874f09823604f2782c6eb0cc61b2277dc5570e1d3be631b870c83d705ec0f54ef580da01ac7774ef3a1fa1b22778c42908ca02c2777c5930c053bb623585129dd3090c91f4ee580da10743f94ee18036069276ed13305964bda76dc3db07be0c7c2064ed9809606a2769c03100a202d403c82d71da347e43a04ecf8d4606a2766c5a10c1d15562aa8ec988fa147a763c6bd0e193b1627d858686070c0c37b4e4380f2390c0b54ec3818e3ae602190f88203055414981009d6f11f42a1851e9d6b0ecc031450b8b52142a758c76702753aae38f86f69d4f15342c24ea586520c9c34b4e9b86420d8274cc47509493a5631f870a9d2711ac2864e8d87420172744c39707013a1e20a87f29d0b1af438c854d0e1d3a0e32986f69d0319143854e7d818e39e273dc6370c2539e601f91ba9cef14a43c54e71882e4a9a737c0af08cd399e38d870c9ccb057c174465d8cba1bda731c23d02be4aa272fc15f1c7939662d086149caf137423a87c69cab15d42214e5386260dc2728c63901613936166821e9c93171c1c04e4782d601ec721c7430ef5390619083649c7b092c8834e398b361852719c75d0e891d2605d80310e91048e06a81229c630fc403d4e2d875a0182715c0c922011d260fb87489c4f47e44474e23805606a270fc2870f6a1f4417c4e198aea05aa708d2311c1b44543994e03884e119a6fec5ef034d37ee18e83609be700ac1b14005800a0dc26f8ce63246137be01e80c12201379605e8de49bcf12540764de58aea378e3f991cc9b6348c49418126999b1f2431848fd91fa0ba2627c75f0e6524de32b86f6922f1be417549058082016a47ec24b0e15224e189837291231af4385488f829e0354918488d806201e2445d1152461222688785b8903b20742864887818a100c047474980f21d240ee4885a40648c2191c6eb0fae0bea190c32306421a5a440c71521fd21fe38c86bd0a9a1c2a43bc7bf0f6521be3d4882b0aed21b63fe87a890d311ac19a849890cf1e3488a810685631b1415942a985521a241584865a4160dca431c06711f9218602991a28e031b64380485d816a486a25cc4b90975216620a929490a714d48d4484d84524a5a425c6d9243d211e36c90c685af052416b48418096069241fc6d91bcd20e636c91568c0b1b6c30246038db6180a300c6db0c0117fe36d85fe8a2b1b7428a45118dba1442286c6dd0a1916de34d85b68b731a6c2dc412380d2048a0ddc053037501f6033807c83bb01ac0ee412780d2049a1b9c05506e501e60338078878701b41e1437180aa0dc21bbc05506ed0dd602a83748383014c0e041bd80a606f20dfc053037d041e0288106820b0144082410180a204021e0c06d078101ee033807a80ff019c03f428b8d3e0a2a144c69f05110a3634f828c893b1a7424e44a18d3a128224fc69d093d126e34e849a850f1a7c14346cb8d321b2a37ec6d90df9144e36e85128a1f1b7428748378dba4332367c6990d9d126634e84988dff1b6437f45bb8d3616ea2d9c69b0b6516d634d85b483b71b7c0ed482f90ee212a3f6c8770fd91f0e43b87c28f2b21dc3ca482d90ee20fa3cec8870f391fe644387f88f4b221c3d2472f90de1cba40dc86f10351e1643787848ebb21bc3ae47f390fe4ae2394c87f0e511f6643f87f28faf1f643eb47bd8fb21ef23d5c7d90f551e663ec8798905720e441b48259072209240ac83910291ff641c87fc8fe320e43f8481f90ce2162405c86710991fee43387fa8fdf219c3f7480990ce210239ac8930e691fde44988528fcb224c42347cd8f9a21923f0c7cd105d1f7e3e688088f971f343ef47c9905a218a239c86108e51dfe430877e8dd7223c37547a9911a1baa3cec8850dd51e3e44586ea8f172224375467790da19da39ac8690ced11ce4058472802f1cd400b47338e66005a397c72f002d1ca639480168ee3035402891de8c53051c31447678182469a3b2c6b722dd1d8636f91728ea701cc89a475180e644ba3a6c07322490f5e03a83d6811f01bc04743d980ea0f621eec07507b91846370861083e301cc0f841e980e607a20f5c07303d507b603981ec8e7301cc86b41ef80e607ba389c6df0e251c4636f87108e1b1b7c386470b8dbe1c2a387c6df0e1d) (q (ReplayFast.packedGroup 6 0x5016217851b0ac5500e2d383cb0c1d500616690faa7ff007c18f936ca7fb0b2c38d8308a7f7010c1d7805ca7f3031c9bb53f78c3a16ca9fac6ab0b224d0c36550db84ea436a9f9c61d21a94dbe2e5936ea7e314ac2358498a7c314ac23593e0a2c7458c37e53ef829237c29bac17326e94fb60719176a7d746b40de53e98cfe19e426053df82924f7a9f3c1a50b894f9638b870a9be305ac0a480cf1be14f8e88b83769f37019c0368f9aa7c3203c24c53df817647129eec7170ded4f6e1f08360a7b305249ebc0cf24614f560ab9230a7a70ff4874919106c14f46233917706c14f3e0fd8078910b033c44253cd806202d403d4e33806202d471953cb8d2212a29e4c4ff278f11d4254407d83f601f29e2c8790d9d4f0e166939ca7831d5c3ef84468e771cec36753bf8f7a0a329dec4e701fd459e36591670511218632d858c82ef05dc43053bb8c3e066c14693b9a5ca16ea9dbc8af24c14ed60fd91a0a6eb07349ba53b3a50e4b8a9d8c52b25954ebe3348288a75b21cc3da92e2a7571b2439a8870a7531f9c90791152422002c91853a78b26185c2da53a58d221a1425e485d80d221729d1c5910b654e863da828ca73f05247a9539d8d461bda9cdc6a90df94e661e6860ea72f0a4c11991fea72b023420643c186320f028e3c14f238d4e4e159869509814e46292813708114e3e439938d8f6a0a1a9c5c19b0c3e16ea9c4c72521bd38ce03d8e3301d94c3e30f930ea70f039c25053858a5e126270fc2751c3d4e0e9728286a70311d425e51f18e424a5a433c867038120c68f88830a6ff0b4441c937d85f24dee3eb889ca4030b3490053798f6a0a229bbc3b700c54dd6113886081b3037406c813ca6e70c4c1c38370a6e305cc9b7c23503794db625280fea6d700f4060805c9c5b010c7165369886a0e0274ac7171d294d9e05180a10e1219229b2c40126c70c7c1eb53618142155c179535f8d7e1c3228cc51922f94d7602881570ea94d6e23f832d0d2d4d6628d90f4a6af0f142aa535582ca3c7c367535389c6432c2c25351859a4d3e09f934d82864d2e06b917ca69310c4303832d07b14d1e38c84db25494d163c7881f0bfd4d0e439883d0b654d0631e933f8d761c2a99ec62107e54cee23a93398d8a1a5a996c61d265944663939118a35300fc03048178672205c24e86710cea16e49728288902f204c40b88090f7a46a299bc67305154cd619c93338b2616ca998c6c525f64cba962c6670cd24b1295dc6bf05be4aea997c47d0a3e470c260532d866e16ca995c6690d95472e2cd8e392396183a994c3cd08154c9e2c8861d0b660fcc3fec7fd10854c9629485390a194c8e166808d04394c8630f819504a6081a98fc2d105f54c7627991909cb301d40398e58a637416c83485fd20e14c663c59317a2720a1a499c6d90db624cc9578928a62b1acc2cb90daa6270b3c3b0c6bb0ec14c460fd8f9ea61f06542dd530d8e421d92985c07500e2148a984c3191e354c1e2729296a60319dc97fc815093100860378021003201c407f8140a5f30b2c97c494d8c42253297ec6230dfd4bee27584baa5f31a947a048db80ea01cc46d52f785124bd63de887d0d91236e30e861911b638e446e52f18c461c32977c06f003201cc01181a9043d4bb6037807304394bae27784a4a5d316d4972c8090f7125461648950a5c709d414452e18d5a1b2a45ec6c10e6d22d645a8193033622f245ac8b5032a23ca96fc07500de116420452dd8b2616d296dc07500e2151c29152d989b616324a6c07500e6186c30f894ca5af0b2c94d52d389924b2e235849aa57f01d403892bea59314c43c552c781c604ea962c49b25870a24960c7bd102d4afe23b8524a57b01bc039821ea5771c6c38745d38ba61a5a95cc4ed256f1c7494b52b58f1e20242d952b3843e4aa600c8023035149b695486ca92a301bc039926c929b254471c894ca56301d4038847d0aae149a47ac8c70c3623d2957c07500e639ea955c6ad255544ee89d8896a55b4aa414d52878f7a4a1a955c29b0d924aa639e887ca54b15342c452a38a72143a950c07500e24a7e23e8524a53b0b2c184529b80de01c409f529980de01c409d52978d6e1b5294ac2c904d60c3a8cad19509314a4631b865ea51f1a643648873251b20f43ce866b0b694a2e35b84ed0e421b52943c87d0d954a161208181038d4a0e11d8f4ea50301240474a85953e2a3419b8a84a4f7061c0c48696a4ef0b348d1472980a605cc3944e89863a3a22939c41d0632172c1bb526f9e560f7a935c3e307e23eda932c0c3041a023a92cc6af0dfd494611c8209249f05ec0f4524980820172457c8af10e1491e86986caa48b11fc25a83290d2d49062c985b8a47f0f9c1f18f64a1730cdc1dd90b8a47b1a6487e90bea46f0af436a429f886a1c2a14bc2970cd20a7a919c04b01fd48be2fe83c28247053c0914de78072379a318c5fd0c6148b60398243016148a63ae80eca443033c06a8f54a43f08f4174521b81ba45f28e2c0512389485e027802ca42708940ba81f503b9482e05780a3038e007402f51c3885a470a8ffc14923fe0412904c15b240f090c1745205a2721f4a900c08d028547ee11e82f2a3db47b418751f1a1861bf28f6ce630b1947a62c885b4a3bf20ac44d51d789fa16228eac7210ded473e23b87c6a39b11dc25251cb848a) (ReplayFast.packedGroup 6 0x185c9239332a34b53ec8d29546aacb187c3ce556386724a9497fd2ff108555860cd8197142d557e22e916aaabb14ac2998d64a21f443c999555b8a5614cc5df55598336444224dc0e70935555e07394ceaaab0ee487c553f8f7a54faaa9c4c506721262aa8c52b0a6635b2aa7c82d0fa555362c981970b69552e0278364a1e743cca7d55498d565382aa3c6250d5e1bf2aa2c46b23294eae13a93aaaa870cf48c35541832a4352a9fc669050d54f60c690d4aa77115c9ca55398a5614bc5eb4d638a5614cc2978d62aa6f14ac2978db4aa6b039c9625533811a3ccaa98c4c718a154be0cd94d8aa5b186c58b552ba70647a298cc69f263154a60c98a9ea5874b0c2505527832e28aaa92c5910d564352a91c2750d661cd2a90c6170c362b5a5c0c6ab1701547e2638be2a2c30b3c8b0551da5ca0a32a8dc6d90d525382a8cc7d724bd465634e9194aa2f164c36d869d04ea1ac4a7f87b90f66202439a848b1cd554560cd938fa71e42faa89c6c5097554460c9828c8b0b11642c2550f97d218945f1550d8d6a1c2aa84d3e72a11542e35586caaa1353d41ec55078876188c32f516d8d3245b2a82c0c704e1540e26394e0aa03066ca7fc275050d4efe9df86eaa9fb066c14654f98c2e53e29f3c02b003e4f9aa7ac0af014653d2a7dc5970c4a17fa8cdc61b0c322b3a6bcc78b105a4fda065c0cb04e12d8e8cd86ea966f2d8c30f861d166d2d8e5b186211af153e630d8619166553de3438520a9eb09c4a7553e7865a0c7c9f354f38b8a17c41b054f1887e4272a77c4c72589512630c861719d14b169629448a9db186430b8d6ea31b461c8c654eb884a10c432f54e9832e47a2a73c43f25a5539621283d8a9c718749fa5447a88e127aa70c69f1de5537e192842d07b1290651f8a451482189492c54dd8c2e1e72a6dcc3905a2364aa4ac46b2929536636d85930c2e535e88785b4a71f09d49c753458db6164c30b93448b331664a6ac6c10d2d534e1fe8425094a11e423b83dea98f1b7ca63549d8142028ca4e54d1851209d460154cfa9121b22a66d4cb1a7e135c4fe54cb89a213544ee54c987be113420654c78d7a1a5aa62c02907bd3cee1ac8f3aa9870b248ea54c18d321a6c5f64f0d8e2e3c32a5fc715289552f61689462a977009c01481f1015e0f7aa5cc0ab015a5272a5bc243296b056c17754a98052007c07f54518d46023416694a90dee1964a2854b3804e45f2a58c0e3051152be13a828a869f0d3c9ca54ad81ce0a22755c6a11d5543be07390ee9ddf185c7774f33898e3ccc36754ab8d620b4437f54a98d460234166947a9e6721cc4078f32a94f1c6c38554a58d8212daa51c6c10bc5525636d85970d5621aca4a54a1899634f2a4fc6bb0bc552760f8802b07bd5186a308896a937131c2658d40a8931b2443987b5101e5122a4cc3310b89525e9c786cea8af1b64a2b549590e61b2a879c6a921e6215aa49c8730d9d4ebe3ce878b10e644e49d786caa92310c4a47d35b07bd3d462628f51290d523689c828ca9171ecc1435489a74221caa43c46b264943e623593250d5243e2a42c4810d2d44f62358eed227a1262a41c48122ad52068c38872a8ff14e49db547d809e06a2a3dc937081951e600f81a8a8ef1c8c2c554758cf21bdaa39c37b283551c626384a0a8df09a411051d58d42475241ac8350d9d22be45786c8a8db165c302c6250c0951ae8638498a8d3013c206546786a21032a32c7bd05114eb69d690bea8c73c7c85f546190ea4982a2fd1390511517634c869d17a5516e135940aa8b30d6c20654578f3a21cc93051ff80a247faa2ac4c5098e3522a29c6b70d2d51462e18220a89f1284960828ca2131a6c884544d830209040f8544b8d6a1c3aa02ccbd0c4a330a748d4050ad615d474851098db6185c88454498936511e33a8288a213164c88454458db2510e3548ef2a1fb43f4367543d8d521ab45c254059d1e15bc7a653cf857e3c3a9aac4c5098e2ee25f9c6d90db62fca99dc6c124f54cd626a93549c8702d4721533181764f3a993c47d26614b4e19b932684c302fc1304749844a1d2271ec06f1c7901f6019807ca59b14ac96952a58c2e4cd294ac6a5267538c605c8e30a4831c6495245118a52144242cc22f24cd213605e8858908f02ec42642a38d32211a0c1c183054547de0ae94049ce71c9494a4e6b8c2e4902734c2d11071397606091f685af014416b4ded818e37b272dc0690dc21b8c0368e6b223e39a40358e5d2356396c9668e730d161a0ca1e542f8b9624829a0c71b285d037e0ae80dea60f1c7c98348db8c42236a945c71726811d4e15d928a8c1318243a951418e2a450239cc2410e71510626e8e98a87f10dc12280b0a87b172c2f18920a8771b643c7543983360812a1bc0e3051950d62778584a86713bc8e65431832a22caa17c2df26bd50b627584bea857065430f91e8a85308ec0e55427832a187c0e891e9284b20f43c95423804e006c0d44e678d7a399a151c2a3039150860bc81c8a83f1a54157541d886e057c3848562a8371af423e8557096d50662ab8f2aa82f1c643874a838d8a0aba28cc33d06722a0a06fc0df0a3138f60608e3ca82b46e408241bb82e608cc0dd541388ee1482a08c0b9082e218aa07c697064250362d2802ca2c71aa48b1540b8e4a197aa04c5d926d1501e06f851d22f9))) (q (ReplayFast.packedGroup 6 0x415a197d245065d5946b288206ad2b5a54295852d1abd5a566c885331ad55a4e29a9476ad230ce4987568f866e4c3ab46c5510e213c8e38c8f230e155a2e0b28578ad1314e42bc56878e4a0c2ab42c07702855a0e04d83c2ad031c9489b830eab6f56dc2da540d8d821a5c2d1c5a3281959e630f9678acff1f7c3c0566d8d3659b2aa0c5930c2e5502b3ec0bd254d22be35488aea78b4f142da567b8a5e2a6aaddc6a90c3e066cadd56798d36066c3c585b9905a44e4146828701c619cc2dc84a8accb185cb3256778986441ab3ac4dd220d545ea8b8b62ace71e943e84b6f8c3e185c5b7525d8a5e14e4951925d107159c69298442acdf02fc222566d83365732b35c7170e194f1640493c4acd31c5c9af52dda5ba1b3ab33c0bf045646829d5c6ad27552d1630f86171689599636492dda1a64b7240ec81d1075598e071965caa6f54dc6cd4a91952214b455356618116050aa56c2752959549e0cd9526ab2b065caca565f8a5e14a46c9563bac764c3ab2ec4df220d549ea938adea1a3064c12990d0acb756a4198938aab0f137cad49587220d4efe29780e7277d16e619885b8906320c42bc56598a5e55cab2bce6922934524a7f565581f213dc25346018b2618028a3c69f0e0219a48a347a783361e9c102565385721b52887c6db221d59463d58844a62f19d498b564f8a5e14a45e5496d832a25b2b26c19b27074e0c96e564b8a525462b24d155240a0a22b23c1b50b9d59161a684f4ac87588cafe5641a5d20a1ab1fc3312b5158f619c8bacac77210c3f88390966f53e459b54d98d365362b1cc4bb097a10cc2b1563789a634cab1ac0ad08cd58ce31185352a1958c60b28984ac5f11fca63562d8d325112a8cc1652a321baab15c42f07b558a623f8696ab935724879562787720cc42025625866a10fc2629151a2a24fc2b11c82110224fc2b10c19304a64112b0fc0490281587619893f096d7013c5b58360ac37095c1289288ac33094c9bf56178a6214bc5de56158f3a225437e56138db21b6c6f05611885e0f62b07c6db0f3958362989456ac1710ec29a8576ac13048409e52cd81ce4b323cfc1750e5e1e7c9335607965e5112a9ac4cf2a69581629a870eac0709d414d5601abf2515a6b1c16505f935566b18d548ff711ac1dd84c5066a10fc24c83f30ff6204a863c6ad218d57feaff86210c322bc2affcc330c362b92863d0c727e1577e19a93f0a25744ac364519ba336188430c8b44a337357430d8b2c95b7466caef8adaabfb11ac41b4d89803a00ac1b04d559b1214c42948d549b13355c2968d88a7c34f8459755fb8cce4652ae1c6db2b85573678287bd050e19bc3348ef2965f573430c861b165d4a8e23592a2abf357e430c861b166157e66b8862116b557de29c8b12abeb19bc143532ba6560a1aaf8d5f113c151ae33a866928d557ce35686ab187d51660459458abe313242668d42abdf315c2628c24aa1f09d435682989b6714bc2958db2a6ab543c6794bf18d562fc25f3c25305f12f4e9aa8bb917ce13145e95355abde4d542688baeabdf2ecc2658bccaa1f134466c4cfd9876132c60f49f98a5633f24f0ca0313c213144fc4be597ca2fa45f3950f22c557b630d94e0a8e314bca38513d8a5644f2af5c6a90d5a1aac63255e989a22652af3c4d7176557961ed95e3885e10c4a8655e18dba1b6c5ee55df8c422f1aaeec5310a522efaaedc07100de05028a3c69f228d370636e86db1b813c1643e8f04a993532420555d981da46640b555d78d464f72aeac357267b0c7c1ec486d90da4cf25b8cb710c32186c59d4b7196e218846c255d3887e4cf2ae8c4d509a2453c4f155cf89aa13448a789de9b07360c30c861b1671360e5b786211b0513d607c84f5095557365a886211ad152c623486752961572e0c98286ab5311d4ad455c9a4c2515c43890c32b8f140caa3537da9560b449be54b1a96212a2ae2c17f0349523609085128f4f52343d355c38db21b746e155c1832653faadfc6ad29c1551636e954496d34fd45b4540f8d76503aadec31f07b9543638a950ca8bf517c331866f25ed56ee93095b9a1aa21cc339938cab6f19a49c155b58db21aa430e916cab67522436755b1898656be0719106ab5b4b948f44d658a6214a46b255ab8336065c51055a989be1292ad3d5a70a5a14a46b955a79b6614c46b555a5989a340c1688dc48b4b1b0c2d28696ab47066c0cb8a2897af2f042968bd6ab43022c1ac840cab3f1a6487e559b8e4a162aa2fc69928bd35b6acd85290a6235b2624cc510a523122acec1971449566e6ba852d1b69566621f8576ab2f565c673852d19f9565e294853119c936b66b7852d1b5956560cd8a1eab271a647795591a1a61b22ac7c195146956360268362ab172d7c0c98ab8a8bf53843c5866928bd562635486ab1b01561e19880e31cd554760c98ab09cd75474735552d8c2e54b2ac2c4f5094d15c605d93748acf0b44ac285710ace0bec9bd8838ab0b0b4485f94bd10e215a48618838ab0737342988d7cab0311dc027804b095155fe16893b696c71a7c5b1557d85a2439aabdc25321cd55e66c6852d1ab555de6c9852d1ac155d630c86171ab155ce59e8529167d553630b954caa5f1a7ca9755718d3e1e728b2d1650d95469630d91a4aadf188c127865eaadb44ac7a5556b85a2387aab4c3312acf) (q (ReplayFast.packedGroup 6 0x570ca50879d10e61b2c33395890d5643746ef5747ae8e220aa2ec69f28b95df6b7c9194aef711648d15779950643c4bbbc247038d5dd6125864894834984ad9887110fa430c3eb8be714815dce8ab824caec310cc1c0571dae3a0a8a681cc7d1a052786b8189e0a2471ac48915537adea54daafbd761032657dc58a55fd82be158c05782eea18b0ac48625537aa6e570c5b8959f19ad4976930887d0fae21cc92d90c52bfa2f9c5238a6714ca4974531577196022bfc87c8afcabfb0b4437d8bff17fa57f460055ff8b3643ac30a817b2e814696b7785350a3e0ee4b8e926110e6215457b8c7718f217fe2cb861b0bfd43ce1e484049a370b44aff8c0721e6301268cc3d521d5340e58e8d031a36469468c50c58d52498486296faa41b02ac057838124195dbe242812d2eda5844292576d8a3e14841ec812d2225508621784be90ef53fc43b9122849b0baca10824d2ed702c4bb4c5592ecf04ac2905765a9d60f6abb1cc6f18d631cc6388c790ff631b2612cc1b183e131c61252ad8d524ab47a5576194f614e453c4ef38d865ccc34b4de197764e3c6134dc5a18221cc3da96db173536ae15882be9a8b34d46a88d4f1a8a2eec29786db0c3655246a94661adea54dc6f086610cce3bcc6d5846b1b893bceae186cf1de621cc30d880f1b524fc46e1572fae5e291abaed75d2ebf5bac63d575dae065bbc29a86fb1d925b82b77d71b2e3d5b86b7096eeaeb707bcba090eaa1a3361c68e8bf5158a371434f90d0aeb3064c0e75757ae065c16655970519815c0eb818ca309a23202baad1952ea7186c66953858a724e14b2fcd8f0c4a363241bc6fb280a20dcb2f574b8d9e21cc40791632e965d4665193f1195d5d2e29c965fa70a32826f0d5c32a6e597c6f0974b1b55597e34c86cf2ea221caa9bd65f2a6d5d4640784990f3a186c6d4574f82be12faba6c0a1013e0bbaba5c61b23295d26845905103ea420aba3d0c32e2a5c9aba2cb99032629ba5f9c1f316e21a64367887310f620ac5f2958b03265c4c2bb843f15312f965f98be52e261e72ba1c4ad096205faa42c6c52909525634c9494ae83185431d81e8ae7f2c942638b20ae7b5ce48b1573384fe5cca8bac64b22ea1bda8aed48322ba4a52443c049110d5cee5948b5d098a2d1ab9ccb050c4a2c1ab9bd157057d5cd605080a30c915b5eb6b8610ae670a0401657318852119ab97c2d114b95cb612481c6a2eb45d4001572b885212fab94c43703be02ac32457278dfa1abc66756d1ada22fa2b91c66709315c86364949710f62eec4159598ab9f1aa4364887110f6430c4158e69134a2fec6008bf902ca14c4b904cdfae465c9463d94612b9e13443128cdeae4b5c6cb755723a12a15d48145721887e15fab1bc1df097d57c636284bc93c357c44f096371b315c5e09685249a1334243128d06a30749848b1887b10563264a0285312e2e15da685c6d92e3e346c5d58d0b1a3233b434f95470a6218648c1571fa2c65c7663c862518ed5c6e93093b710e20b448618c072a8e3012a02d405197d5c66297853119215c5e36c86a92b26326421f86191915326664c8c9aae2b334c3128ccea15342a437d9094ae2714bc2988d60ae231b3c43d882b193e14c42bb970f887e323a3fdc6190ff55c3621f8390ae17453c8ce5709825604f2240c6c509020a0434b56fbadf61bf2b83c47b005a03d42535705898a3232b81c4cb098e3212b69cd552da6342ab80c2cd0d461b8418256ff8a6a5182b61d6c319855bf6a8984bf08fe0e02b7dd4ab180214e45ff56f99956327419a8c8cadef2e345c58335171157be6558cc1196e14e4b2153559aa60cd46d54cf9811a1022621d5ef188533869aa8ce119f213146855355a6aa132c2638cdaadeb5bd46a98dab098a374ab7accad0996131c6a256e1adc23d2ab79c80f2de332e49f88cacada7340cb6956ef98de3d2c439880f27e231c2817d09721160bdc81756ed809a03fab75c2d118115ba66558cb7193a3304b128c8c9a07340c29c8d0aadcf31c42968c6cadcb313461a8c43184a589462b56e38f86225ab70d6bd10e6203c5fe93f117fd5b7e8be813aadbb09d460056c3991e327cb618cacadb753fc6055149a29252aab6cc1b522515b5e16685f10c9e5b568c2821cada733b46818cf92c4a3382b68d4971ba55b0e21f96c29b9f2adc0da8dcead9f1b2c43987b529fe30045ff8c0b21f22ff263ecc7318e231bc87c8c7cad9b020c09f56cb8162020c9a856c9890a1482b63c6cb24c22fc2b62ce45050d5b0e19a84c521755186a30939aa94352846c956c18f361de2b5fc08304395af6168883ea2331b8488c5577859a020c134821caaa35544abb56bb8d521a6cab3849128ad5ae64cc84d7175d5adeb5b84cb099e25fab5bcb2109ae260a4efd6b70996133c4ef56b79a62135c4fb56a78672443a8e7c285093d1f1e8e787c6abc32e745eec59326592f1eaf08bdd2d4e2f1a3e3c34d08aa1f1c23c84052216161ab5acbc90a5a2f7ab59c1d70772180ab58c2c705515abe16382aead5b164c2ff4c2b8a5614cc61556ab8a5614cc6b456a98bda2f12b53c52d1de55a9611e82f0ad4735742968d8ead430b4417c569f86624fd2b4ec4fb225d5a160719684ad371534945569989ce4902176c71f0a9a0bb2b4bc4e3225d3a9e38c8ea6a48b494c2234fb99f72) (ReplayFast.packedGroup 6 0x40fa8e5c6cf10e61ed4848818d08fa455cbe150918b8a1a149974d03810220dc1e285e523864f9c1dc96c926161b8c5f2884118fa2fcc8c286a306b60ff42de85c3005a340cbdc85ff8d9e21cc42a82eb2dde0afc62682d10df6301c2ff8c049a07340c379865f0c4637dc324883f04923eb4b99818a9a071b8c1f08cfd2f725cf436788730f6a0bac15f97c32152340c7d6c2d115c1340eb9e86cf10fa1f5c17d883f05f23eb4848814d045600cc02a9410906f2f9404088410bca31f48c28d03081610241988393089a497441b812123961b3c43e87d710e2430c41f916917ce501429c8a64a4bb1b3c439880f2e7a2bfc9f88539167d20de6a2883708d2455c92e48378d9e21f43eb8871218621cc92d880f2e9620dc8b48be7270a299a8e5c2cf2eba5bf436284ff22ae1a54156811b02753516b908b009a0731f45f9918527ce0f7c05694eb0de64d3a5f2c0811082179463e918517ca340c76485352e3d340e4208c7d0bca5c7c29a85e5238646144208c7d01022f9423e91572f922bdc52e8193170d2f963678873101e1ed42f28d030772102c204833108762f946a2971f2e3a0a1c37d86752e953516367887b105657dc8b1973d1a12064c2bb852f14ed2f965d093f1174502062f28c7d165e02048e58b7116163514bde86cf10e61a645f2558b94c214cc53151cb810231f459785e52f7d02064208c7d165e17945f9918527ce5ed4a7586f301022dc45cd814301c656cca2f97132b15020609f96112f66472cb6494df07721474040818d0286038c88991571a35444e41f8a412e7102062e2859f0102444a8e5d7bb06c131f68c291cb18fa520e875864d081131f68e586cf10e6203c2cd8bf3230a0f3463e94832ee25bc4198840d0b8a1934b79861096ab2d249f88b54aee30f34407874d0c9a1034b68c3312de1520e63e86f30bca470c8e583cd10822fcc8c296d12ee2188c3269163081a14d4a4157718b36197c30883fd0b8a5bce93c804b02755b86297857eada331f42f291c323960f345f98841230a47dc3a686230c9a1034a41c3312dc25d2c23491568e9b1bcc1e6859b0cbe18441fe85c51dc21d34055917c98fb17948e583cd0796210436788730b361b848c286a319fa24dc308840d28b20cc4b7983cd250a470c1e5813f00ea0ee409091f718fa5dc492e973329065e7415851cba39600ac00f93e7034a5e428e5c5e510821a8cb6890eb19fa472cbc856d18d9e21cc3da85e50b361b84351979f2f0e5f04be3818d193e5b6cbe597cd2da22fc429a8f2aaf9b09cc99c57cba3ee01049938060af835e7cbc385e51082166c5f997c10de65f1ca9b862322c614d40c6804100c24c9c3678871218621e43cb97c92956291cbd68ae0af932e1c9c78bf6aa6f54dc0bd8610af8f166c2e2804329e55f062f288410b3646143518cfd0c225f0493c97c58096050abe1cac929fe2b82be0d1850b8a53ccbddc04d02855e7e05786390b36184492794f3003a07a2138c09d014e09c2b6dcb9b161629c40c996da97e75eec420979f2f365ed42f28699165e1b3c43997bf16162dc46a28ec90a6a2f965f28bf3193e57342998cacaf7f460cbdec5351d915eee8c2865b1d861032bdcd73326715b2609696c8af6f08e40f6533988fa4ce2931c6f724c604fa0efc1df0a455ed69f383d8af3702bcbcd57b3af6611f428f94df22ad5ece23e91a4965f355459757b1a4f21842bcfd635230a21042cd979304e21174206833108120f34bcf97af8d9e5bcc439579fac6a4614420859b2f2609c422e8409081a0cc41e683b923923d2c43987b5101e193c30881e92ee2009c8be813b01c654449f89471195d5446531951117195e4e11c823f0c2158d62cd979f2f224f9c32794f30c220074b03c23903d1580634c96f52f265802597c5e5165d36f6bd28dbcaa6f197c3088467014207a2842c09f2c692cbea9b945d2c0e41cc8c186fb165d41ce6c18cab2df2551465b4dbdaf465e1cbc84d919f6a07ec8454c4da10a3eb40fd9048955b34ec6de8aad1b2235ac6268335036a41cabd6c25303a9472605591c8af5749e4bc457a98b36171432790eb0c220c7c11c83d72f37028c13851dba7ce0f7a718c0351c61210639282cb230a1a8cbcd86f7108209ac8ed830aaf4f05ec0f74841859604fc0a195c310812cbe5979600af4b57fcbc397a38c7253ac87557a188ce197abcfd2510b36193c308579d82b645f2770c0271dc15e6e39282cb230a1a8c37b868b0b8a5e6609f814300e2570c06b9223009a000cbcbc31f00595e5618f94eb07ad5086a1083d6965f458c29c8b2f28ad5ba665a862519655b9618f85c4ac0f5174b74945d2c0e5b92bc8d79121d55e4e263919b28ad581e9db85392c0d5e462cd97412f1f007401594f2add35ba466056e5adca32dabc6c0af03d15e2e918800b0fe55e262cd86110c2a18e4bc3d3e707ad5e161358220af072704bc0c4c713794d569aa8d869a8736646b983351a855dfe326858cae87090c0f85721ae722bfc29c9460add357e4a2256e58a725ba2b69c5fd03b921a64078cad1972323c4348c9eab8700ac01386e322fa46fc05695a5a5e6000aac4c32b07ad2fc6298949717e25c828bad7430a4133f6325864f22ea1bdca7592f2984b33f42688c24a9435b4c6aa95a505a2315c29c96e48f6f1edc14350ddaaa2))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc79d805e849b1a8c016859f0b8a2f9432d864d2f4e09323a6ccfd0db20204420874d10da2c246c18c7b19822cbc23b84a918fb03e45378b99193a272434f85312a312cbead388838db2334c5cc8c9d196e1a7c1dd888294834f9c1ee486d8e9a33f40408c7d257e11dc25480e301ea03f44368b2f14823cb429a91630d321b646a24a418d460ee49f3802d0b3e17145f2818d1a362902597c74d0102210467e8c7d08ee12a407e80f5257e1b8c59793e729be584401691a50b3e4572597cf2d0a6a342a436c74d0102210467e8c7d08ee12a407e80f501c64afc351973d0a6a3cb49f3802d0b3e17145f2818d234a3eb4889474d99fa1b640408331165e2c246c18fa5191a33045cc8c9d087e21b434f853107721e743a68f2c9f4b1b646698cc1193a32dc1dd886c965f020467e8b2f18fa3cb429a91829a8b3264a0286210a62510a63ecc7d1a893b5e34c8a6d14d6299430d95c898fb460c34c8c7d2bf232fc65795c9197931f67da853919252d56310861b19d52cbe4208cfd1e9602041ae834b066246141dc80752baa0f74b0880af2f361b8c23b976d03da53ac2cf85c30de62cbc63e8b550946050a63ecc7d2e7220fa597c8790fde21cc76b8b2e99fb02048c2859b207a166c0408fa519fa210463d907921d657fc327864d19823eac584507986620ee45848cc10db221b66468b99193a10fc34f86210a6221b27d5cc8d14de2e6464e843f2c41357e1ae8d5f0de63eaa67ec59b0102461467e903d86ae44047e1c40d0c9a184493c84751e7533f62cd808119fa3e962e28d9108ee12a425280f922413646aff97892f0e05ecbc64d738b8a1b8404086a31ae533f6040859b1f4a33f471c90eb2eb64a14311818722c620fc29a82cf1e5a431267ec841230a020467e8fa506ba36443798fab06ba0d2c2cd85f71082461435185c3207a1844311864f22c62d5429a84a32d9241e4330817100c204746d98f8f1f8641043a49018a07b01d4305903d20f340fc7da8b9120a7064c533503f9716064c5304fb58d323ed281ed14f17ca0b1c17595cf20a61bec8244fb58c4258327d5d7ab17e536464209185010233f435186e10dee170c32c8fab0286128c07c82c71b213eae0a184a301f20b1c8284d5f9abe5e227d2c331230a21040408cfd1e9621cc43a86990db23b5c1dc90eb0c46458c29a8f2d2b2e1e2c7a8c62118d93b5e3fc8c6d18e631ac29895d29abf5e1c05780ad03d2009c8be813e99fb166c37086a31abe1714aff93e719fa1bcc6cd84772b0212a425281a5026a45d26cdd78924a25e9267eccfd0c2249e46ccc0fd028535ce37b864b0c2249e407e93c69abf3d2c43c87ef06622cbc1ae834b1abe166c3708e3921d601cc3118c7d107d357e7a588790fde0cc4597835d0696166c370807518fa357c5804c7d9f5a5ccc63e4d5fa66a453c4be4c7da52a3eb25f9d7a92f292cbe5878b0d2e1a2c523a6c53521ad02060408cd7165e02043a69613230a17945f9840b07722c24a2e8cab198214bc441ccd30c36220c3fb94fb199d2fce040874d2c260cc4584974528ba32ac660852f2eaa19d45f9828717312fce3de97530dd52cbe0408cd701021d342f28bf3165e31f46c1945d2c263b2429a974698fb31f46cc85311abd31f629785331ae52fce3a68081108246149f397b529be0f74b0880af015a10c4212979b05de197c379813f0a3a2fcc5b596f92e6e340a5f9c74d27ce0f74b0885e521221d348c288412f6a10c4212979b0cbe1bcc2de8bf302851d36040874d19ad2d4e09092c68e9b166c37091850d4631f4a418b530b86103432d864d126e18443a696f296a731f42cd85c506b602048c283b9079a0ff46cd86f31dae3b0c32f860b0276038c5a98b55023213fa6d9d079262240f25a9cb4716ba2d4c5948db31ea13b5e1e6859b0b8a0cc409095ee84730f342cd86110e9a08e48e48daba96607a26cdc3cd027e050c06b917d013e017a63ec5e50b36020442091852c6a31f40718dab031a012c76b97ab24f21844311863b1b363cac29a9727112a1ed41468b989b57166c5f9979098fb58d42f2859b010221048c28c7d2bfe050c37997a32a6e18ec3058f4f0276366e5b58041296a01840d2817d1b362c246d59083211607dc7da4d9b823a2c24b7c907f1f5e07dc8434d03a11e428437d90a298fb166cbc885c50bff010c2ff4bf38b8a01342ff4837ae26366c2998d748cc301d4bcb45ffadca53ca040cc7d230a1a8c36788730f6a203c04085ff0cc220dc205834906b616f49508be52db520de63e86cf10e61ed440780810bfe198443d882b230a2c2c41b96db17e6330a5f2c6e32f7120de63e86cf10e61ed42ff85e5101e020433091c3106d2d567d2907d1f5607e4823483788fa455cb6d4661a30a20dc20583310cc22d5241bd18527ce5b44a6445ff81021b3c43d882b10e61ed463e85e5230a2f942ff853522c65cf4b8d9405106e2fcc204843b0aee14bc653862519512fce29a807527ce47dc5f9843b0aee14bc09d80e32a212fce37186a3081a51642de97b8906f458c34c8837288a15dc30d843b195232d4aaa8408906f14a4297965e8bff20dc764883717ca02044208c7d0bca2fcc8c283b923860f14681840d0c9a11748e585ff2f4e4c2c23e97728bff17142ff869122ad3e9681f81f503f63e9281fcf9503ee) (q (ReplayFast.packedGroup 6 0x2f1c6848d5f8a6a1622684c6991a16515c68496ab2d45342634c945728c2189464c8533194d337e2a18f2a97cb0fd4391808109862f9263ed55b179614b45de4be5a3121632597c52b0a5a338a520d6351b790fd61fa80810986461452083570816103425584a500ea534c07e869108f644040bd864d0c2129061fa80812e0a130cb8185ff86ae3a621fac08107ea5bd466b95d119850fd604084c307ea17fc8e697568bff0fd436c88410102130c2ff8a411b0631ec5848cc12e0a31f48c84a418bfe0fd4420808109865c0c95f847723220d2c1ae8a411e5a149429a8be5026a2cba5f2c4c30b3e5c1a597c4c3232203e416386a3257e1b8c49b9461276e2f941678cdf2e4a3422520c34b08ee584452085208bff0fd404084c30bfe46441ae8fa4948347dc25c43f58102130c1fa86491d322cba324c59b1b2217121fac84101020fd46b68a41165e1bbc37980811abe16f423a835d0696210404084c30b8635cc1c08e1f1dae197c6fb8649014e483412497070d12062a76bd0852c6d387e8e496369ae75e6c6b9865f28125ca425f4d7387265caa6b6c6f309863644bd48dbd06ba3e948834d5f898604d488343f5908202048c283f5165e04fc1ae834b00e2130cb83802722fa02b40ae8e89097d2cbe6aa9601165e2c221fac6a30dc2166cbc48d910dee192c8758d5f2f0e5e3cbc6417d8d4651ea040c5e501021c8c420918502fa0fd422c840929ea3b6c2a1947687eb02040be83f51b362dc439188412a12335c75b86991ada5ad487e4d6d993e334465c852d2a9134764418b0896d711dc292813509510fd642080810e4605f4a8483f516123adc441ccb7193a14b444143f590820204391817d2a120fd468e8eb71ada3d2c43c87970d323b5c6858253288a2dac5c5852d171d35b634c8b552dce511268ed73d0a6a3cb45e3c699160e2bfc57d8b050c3257221fac17d01021c8c42083f52a123ada1fac3f5108205f45e3945d207a347435486c910f21e5cb7b8bf31dad34765aa8fb528890fd60be83f5178f5a5483943f582fa020442087232a123adc354869907ea2b6ca228bc72ab655e4ae48bca87eb1aa436488790f2e1a641fa8d6d1f86562c5f9c25316d7064c0ea43f58d521b24439880f15fa4fc457f417d810246140be839102fa2104040874d04720fd41ae806087eb08e423b859b0b8a4484252423981f24c720bec17d0102461411c8459081a102419883cd2f5e335a11cc17d01022104b1a83f504724d521facbf316d608e468e8b73158a094c84383f521192fce11c8d1d16e62b145fa82530326410482383f589ce0b1a11ccb0b28ba327c5cd8cad14e218842998d7282fb02048c2823902fa0e4622c8357081905f611c80810b3621043a6847702fa0cc47d585c482fb08e442080810e9a0e445f98b092b0206940be95ff27ce2e64ac092bf0b361b843518c7b14de0fd499c96ea97e7166c35185c506960d745848b990dc231ec95f8a6f07ea5ee4b7543f58326094c70f97b918110e4611c884101021d342cd83910b8a3d44ac097b0872308e41ae834b1082020435186e10e9a4afc2cd839117e63d4487583f50d521b2443e87d7145e094cb5097b916e93d46326907887eb1b8435486c910fa1f5c5f9887310e2430c3fc92bf07723d440c9903f07ea0b44bdc8a4687eb18848b482f90a6a07eca3b843b07e93d4635494cf01c64c740304bf38dc22e1c35486c910e61ed452e8193050e5f34be443918dc22bdc95f872315f20e44bdc8fac87231aa4364887d0fae21e43f7883f05f2188c127865f08760e423a6c59b0e4636442e28bf321d6193496c42398b3602048c282390b8a1d345a9c45908191d36040818d28ba21046c8874d2df240f47a8926110f21e5c5a994450c425eb45304f519f6a3d44a22503d95fa2bec19a8af88e9b5174391874d28ba40f283ec6210a6655ea3a6c74d1ada3f0c5a9d26110f21e5cbd6958a847302044209185066217fc22c835b08120ee41e6823916122e646558cb714de14ac89e819316a6513a11cc4590e4641e411c865ea0f3188cb4991628473116420486a30dc243ec2cd87232f26193c30882390b1a07a409d8027277917fe2cd8b6b0bfe5e4281ecb0917321b646558c9d14de188429981930f164c5cbbe4fc3a88a18845c586211e9621cc3da8c91207e51ac1434d6d9ada3ed6637853318d935b67a588730f6a51143108ce3173e29d4a3595ca8e9b3d2c439880f15fa2bec29984a11592039c4be84e7049b150c2c440818bca21043a68081230a35b47e18fb50816103403a93e7084a1174a64847709523cec07a824c9f6b3ed466b4fc38e9a35b40408cd706ae3ed65b88d9b0d32327c87e85311985366e36d8cd49ae7064cae64d6d810246142cd8d6d0b8a3f0c040859b1ada17146b986f31b3611dc7d5d58109523e9607c80609ae7166c6b98d6d8e9a020419883571ada335c7d28c9f19863eac1dc8f2d0a6a5c427d5c6cf10e61fe431085312e1e0fca7d2cb7316762d7c59586cf087e21e43f783909adb2104040874d06ae5e246b681d71a8a3e948688b729f4b1a64367887516161e2c3108c9e9a8b1b7465c4d1b869611e4254474d8bca1d3267eccfd195e14b464a4d0b8c42186c64d4cfd8a5214c4649486d8c6a18423a6c081230a33f43a68357081610349f3845d2992) (ReplayFast.packedGroup 6 0xa740aa9230a69f1af4385855716bb10bc1eb4983a69e261c2638982931b2d1c5ae84c913194d3e26a84cf167d4cce37091d4a66311ec2524639a9d618e4307523988ba48e298ec80b11314c5e1ea851e8c03164c404881f0c0216d298ac2c904d65a1a988c04f0cc14b1e2ab8ec890ef1ac443b513b8d6244ec41c528d830a072293cc15727ad49ae20f9372a4c7104c9b94e3b8192057c71d525d80e60904058525188320c641b8520d81a2051c093418983da07a40c4860e820f055c08351fd86260e1c24a8340a3af0ecc06485812e61472e2cd8610a37b458432f51b58c6e18428d2c2df0585466e1679604a30714c430e9592a2f314bca7751758a621e722bec87d0fae21ec41581670afa45a605f82fca2c710840b98864a2bb0ee4307513d8c160f62889c0f92b0943f623e855709814376a5596e32251436e30b883d10aa47a4300c601031a075c10c50d78c6e43aa868d3cb0b89194e3798653044117862f0972c819b05cc06681baa18b00c4998426184560982854c10b27b1428e046840aa143185cb5646018c2e180284cc6df2bad424630b93329c7b057c71e407d816e01f2843c71f23ad223605a888c9e3f1c5478f50838db235126cdc6d91b3541fe34f94c09bc31ae438f82b91bc141e619593fea0e71a7c86d503f8db64c5281ec053272d3f0e02891fc9f6b01449d448658b9621949b74fab80d2471a7d2c69b2ac93d4634d928c9e9309a413180b09db73b6c38c854d0b153c86296878a9e3f1ad4385824b28953b6e326887e9daf00fc02e4e1f8caa1c426f0c4fd0da9374e2a9858a9b8b3c7c3654dbd8c7e3c826c8c3c50a3d35ce2a88e949adb0b8c17080b09aa7526c69884d11b2d350e29c88389a3b020ca374d1980860182685c049009a04ea684c6110e72178a681c06f00ea102a672c07100ea149264cd1790979310eb999484984b1a548784bf1810a10225ebc0c1011d2f1eaee8bd6965f2cbc672853319e12dc6295853312912ab6295954495070b2c0a1486990e64f848cd484182be0bba3a6c51f0a4a15540ae80b08c97309462140d9a36a3d22040c081230a0b343258b710342036494d81a308f612a437dc0f9235105f6761822081b3179404082cd230a03640be8605844209b403145bf828604fc06b923282fb068c03040d9a30a020406c860502fa068416686a30b7e08740f880ab178e192e04091850b8618122dfd18501021cb4302417d859a1b842e1817c81b3461404082cd0df6088410e817b01b207c405085fa865f0a048be40d98d46461404082cd0df608840d1821d02f601cc37086f7065e192c06c432f8d46020416686e10dee461437d821d03c616fc110817b250a0cbc420874d2e02470c68e86570b862a0c55688691b0e374c6a9935529e12ab68ab86952ef121a61758868950747dc09f4869857e52846818aad213214e46a146fb8e5a1bec04082cd230a2dc237dc5c301020b348c28d088c0b0b34351822116e21964bcc86f6865f0cbc04082cd230a1a8c30281a10df621a410e81f101562a0c5e3c40d0cae498a541c32f0b861812434c32f0e5a181237dc0810342068c16691850dc2166cb6b817d00e60d2401680f12401181604082cd230a08845b8826d06b6017a2dfc72321f6050c09f92630dc21b8c078979d015a0f6c001432f810246141668d0b0342068c0c688410d4616fc2e1872d043a2a0c0f880ab065e1c8c931432f859a08740f88245048602bc05580a1250a01cc0eb8bc708ce1bb45f882a90df611f4302929f0a3e04b4141832f0059181623e970307b200a414186970c0a14d42588d188c0b5c0c7958605198637146f0460587721b3c43988551ada525c13a8673180e181460246fbabd65c0c3678871218621cc1ed8d550ac621a4681976323065bec85486fb24d632625f8d703057e04fc1588273050245f499385352306327c5f88cc29a33460cb614a838102461416688411a161cb410e928500e6170c0d081a3031a1a8c37081e321f61bdc32590eb01b25c0c54140d99a3211f4016812d01e203640704a83a38634746b98a830d8a0aa434a95fd098135ce36788731aaa21a435483b905d65b3c09f8d6da3ee5bdc6814d1d857e04fc36294b523ee4e4a685cb711a13087c03982210d4616f432c978f237a1bda5f2c59f2f1d2f1e10e81f1014202bc12297a096e3087c11085c504ca167c2cd81f094831b14b144883843e088413281f08e9b5c0487543f581f213cc2c4813b01be129a1c8d623290d02062f28080847313546ab4081a30a0fd452083910d464614420808109860fd45208be504721c8c3a6950919ae2c245b8888294830fd439180810986465c11c8cd707ea1c8c04084c3049a08e41fa87231482347211cc3f50e460204261919704712dc623b9191026a149211cc0810472130c1fa87230b1a462474c474d8e46166c3a692bf2322473402681350696504c2c685491a1108e6420823907ea1c8c0408bc72a123adc5b884c31abe1a6486e4bc78e46130c1268a4084730fd439180810986465c11c46498c765e4c32f423987ea02042618649178e464411c91a89a135c1c77881e70c7618425e3c8410102130c1fa86490e461d345e386990b1214d4a308c991a16515c29696e897cb43ecbcc868d094919261fa87230102130c1268be507ea1c8c04086490986))) (q (ReplayFast.packedGroup 6 0x3754700420d8de2163410a87710cf21a04136826504d6047c01f829116e20b5c1068631055a4f3c7858575180118c608f8133007e017c084867f1cba072ca8983a310b2057c31848599c7e3c2c7818ed51cc23c5478c80bd083e01ac11891c685af1bd413691f52505085632d8e7d04d61a8410a8e09029238a416381091c4a580408242159cfa1a841358771057e0a940f995d71c9e392c79282d7041a08543b18ee31d5a48740ba885885231a8c148477184d61dc47698ecb1d7a39f470a4ed3ae223af2700c6a1058e5c3caeb8f0e8ee35c34352826b03e61dc470094112e2238fc76995d92e3b04646ea57118d42047416355d9ae1e047470d5411ae2204746fc4e019c025772717c4130aea0e242244e0184d61a843b895d9058e39f408e865b03e6392c7008e2f2bae3822717c05303e60524aeb8de90c9e3b0c6f68e2f1c4200bc11a83f12821544e72f95129c9738147278ed31c5138067008e251da6392aaecd70d0cf21a04352826d03e60abc6fc8e3f1da6386c01f8dd50232017c787969d073a0e64785840d1e0215d41f88c2ca3c3033c7e14771841a19e433f803d230a57648f046319c7e398476a86790d020ba4177828f055e1be43b892e70ed236f42078e950f923c6421786311e0d5c6e0a48104ae231a841638df8888b5c44222571387c64e5c2fe971190021fd41e1539787c64e5a959c6a30dea09b4794930300de4aca9e7c6a1279d5c3e35082c71c355c3600d826d00be37b41db95dc9c2b575c70a5253a4a61112941d2852506087a878c2c721e15c1618f83648c6308c43185701a38a3ed40098370adf750a4120886cadf32df4575819b18a15bde1688c00ade7158c05280b0ade3047475a56ef81923b5ab75c2d117f15ba6518956114f95b9e3108204adcb1b6464756db818e5b5e08e8062adab00740158364a9ab11d4a6a48ef8032008c0d48b7091db1b6c49448eb91da23ac29492df11dd5b46277912ea26b0d5c681495d89de44d24a5c6dd122925264ae894b0a5225224aec52d0a622572475c8ed0a5a23aa5b8c06f00e639324aac4ef094d250e5b889550a5a250a9bdd37b1cd1077e1a99440814b1b8c05480a500ea01c40ef4fc183f207dc7e053458d364d12984c41926115b3e9079250814f029c05292d705d15b0e03a80730c295ad62518364ad5b483c1b95489832e522493056ab805600a414156a3859642629e5c35727964402a32d0912ace21143349464ab23564484856958dd2555233dc6df0cf55a4e1e285450a3d5a1e3718cb4acbf01cc03a8e38ac8f167c0d09100ac6f155c44856358de2139c2c65629867a4242b11c4e31d4d58861e3860eac2720f49c6d38d0ce616dab08c61d27553a76754865b1d394a1e356928729fd581651d8be1032a2b52711c04f1c460d92ad5c5d12c0a0a5aa8ed5ab2a3a2d5a3fec61d07f61ff42dd560d8ce60a1ab02c73d10a15806901877d1c3157f61d184bcabaf130c33c867f097a0e8caeb55f78d4601040d4817b034e1bd48c2872d043957be8e88818abbb19e433f84bcabb31bd41d18ded2da9575e07186f5230a050a8c3c61f230d57561b584b6a36f46dc2d955d3844e06f27a3c74327993a2e2618e911d1615b42ba8f46aba3164495a510f8c2e443aae7c6f102be1622ae4c6ad1b8951562af8e949b433684a2a8dcaab6f132cadb55b99a7e515469655b789a23652ad2c15d29094d4e2a59352ab17038c37a95daa3fb00e48fe55858d860acaac0c6b32c8d39167229758aacb16843218610aab71a9487154a1832a4e9a195c32b0a2e0f7a8c3c19b275537ce8c38f42854f1a5c2f18185054d280e00e8df2854f091c15381c492eb528488348a98bca27f44ba85eb140622a44ce9555832e4eaa454c5e513fa22a430f861d0c2e261c4f38a010b42190ca4391b50e2e4a2c3b083c702be48b479491429887310c01655458c865432a9bc6bd0ac21c3a8c6c3350a6618748c65511886e10bc766550988fa56220b6c56f02d953d623a95f0a9e71a94a78c6e30ded4e6e29c939aa9df033c0a495d897af00f45eb54eb9606534e564819714295306ad2831f0005433623a90cca18f131c863481d8a5611ac2c9833d27ee0eec40e54b5a54a132cac854b3a2ee136ca50c04d094921b62d0886ca23b07ec05b911c84bb1ebc12e404587fe01148d140db81ae036c290549b88b21012a43c6351d99521637a813c837f08cc0df5483829602f43ab547b848a07c2a37c71b1ada1c3a9bdd37b263d28a655f8a43033628a2a35c193032a2fb2563cac716fe064c5764ac7832e06545635459808257124b2c96511be066c47b544b859604faa22d27b03d10606217936282a706040a95443a4f61d42a1ac3b90a3d4b6639392d8a827006ca0951478db2451a0d5c04f005a0d2c0d54f7d80d601a47be541380520d8aa02c10b1ec1096e035822503ea096a3e5c7cb0e953ad60648eb4a7ff0b348d353e18e3e163270cc0bd1c3109060c082410389375601f80fe9b8f371c6ce84c71ba939561c48e54a6ab108c20b8576853b0144029829c9c1b0a749aa80511c194f661e68524a77b09240e553aba7561994adb53abab721b2a9d4c69f27554e5e20884448357013c0d5539388be1c8ca1a528f8d364a3c332866329ad4e1635586250df90cb634885210a4a0cb4b0853558532) (q (ReplayFast.packedGroup 6 0xb5c1138f5f1ec25b6c7b68f3107163d9216bcf5500163dac20a85091f5504060058f6b064e10547b781bb1ece1e2402d8f5b00163dac19384151ede057c7b18f531eae057491081bb1ece10447b485090aea043c080876b0fbe112c1f082d6864f002c7b58509028a0c9c7ab91b91ec6056c0af8f5324423dbc8f992310ed61f7c42651f38a4e002c7b5850903763d9c02d8f5b028a027c084810f280a3db41d092492db63d649ba8f5ea373002c7b58509064e3d4c876c05b1eb6002c7b585091c9708cc0aa452780163dac284805b1eb601a404a8f5502b63d4c0aa8f628a1302f47ab43278b8e06ec7b383a31eae06ec7b3800b1ed6016c7ad80ad013e0e048e1801f063a0c9c7b4840700ba01b491f81091ea640f47b1815b02be3d542938f6f0a1234820ddc1bb1ea5219e1c28e52837706ec7b6809f076e5b5c7b041bb9eae002c7b580bd10ce043c02d8f5b2e36392c876400b9eae016c7ad865b1ebe089c05d83b5013e002c0a8c10900c5002e1da805b1eb605447b791f327a201a40058f5502b63d4c7b19373052606ea0a8cf5302ba3d540af8f6300b63d6c1498151037746e40dd51f3883e47cc7b341bb9ec6016c7ad872b1eb24d640dd53d180b63d6c0298145251244547a98f5700b63d6c9b9922102b640f47b15373828a48c2939cf612de23db28f9c42308363dc47b48325281144fe93d81f0a1db0a4c7b14e7d81763d5a725c14502b63d4c9109230820f057409d405b80b63d4a082cf6d27f23d7a02dc05b013e02ac0e2801d23e602ac0e585df0156072c2ed8f670156071400e809f00be09047ae806b028a3dc42108231070639f47ab405b80b6171c7ab809f0bb6177c7b88f67020a04240878063076e3db2082c421013e3ae47b2828f1eae041c7b583b5020a3d8c72580bb2565041e2108313017a0e1472583731ec61f9c0ad815f222a48840838f6e80b7027c05581c703960074015828f00b6017c0848f57076e3ae490b83b51eda3d947b38f6b2e36445c9314e7dae0202f41da8f6a9c97051411b842111173ed48ff806b001e3d741bb85c72509219e71787df0ed52196208831507851ec62098803241e4dca25ac01d038d041612380c91eae05248c4805f1eca007418981c70b8e4f8c08241c18496502421a8025016105560aa80510526003490887b1246a00440e0400d8016003443343bf882a0efa213c15f086648b421380c71ebd109e06f843302be48b46f58de9084e3da428d949d096a45f4306913e884f109c3c4c4af1ed9109e028810f077906f611a80c910ca06f47b384270f12222c2e3878d9cfa43b23c4c7890f1a487488a810524620a4c9108f6300e217ec0ad922d1eb202c47ae823d1c963d7a445d3710bf63d620dec865019208d42e58421037a49cc73083771ed23d94188842507fa010c9e841bd8fce1fa488a91ad246200440de486587060e741d48f671eca0c4c2108e6110ca1f9c008888aa8230ed49cbc0c90bf63d649acc1cd2567196c7af50f780823d640e68f5f1ec2031c7ab96db00a6010c7b2801f28123dc411a90f70cb63daa87bcf530292018c0848f6d017a43dc1c58575082e3da421691c30d823eac7aa928308860f849ac950909754a0e40187ff24065e2a87bc41100da02f41d18eb90bf6017c7b2923f1eb2007ca048f71242e3d6c0298235039a3d847af96db1eda3d4c2ba838b029243da90bc3a30bbe482c1c05205803201d404e8f6900be0ed47b583a306323d9a8e3c0c701613f960a582290fe51fd6035822f2421189e190921686333f9405e8055082201b418c8f5f02a65b3c9cf921086334e7c7618f65017a0c64208862706e6483c40193968c4f3b0c91f86271eda0edcb6d8f608c4f02f418c8055082201b472a88010ffe1fd43f983c30c4e193c7b84fef9e0e44820a9c223044a089c1158f5d1eb6054c7b84fe5870a3d9402183891eda0e0c78380609f5b02fc2244f77848a10c430583d9005607c21bac42106e91eb63d6805e9ee710bc195417780d605da769c1cd1eb2175c3958f6a8baf172c21080bf1ec2175c7b68f571c5e0e2476988029e333db4783c11d1ec13b8e31783e10bee0f6276ac7c9100d3b4e90783749cfb007c7154e618b960c4c21083769c9705d40fa92668baf047489045d38bae174a71fc3972811389616680830285386e5f392052b95381e38b80b11b7a381c74a440f8db6103a70ac45f0b0d383e30f861d1675382e26784d51b29382663a82d11805380663b82d1180937e657b8fad16152dcebaf8cd6963b42fc630498d8b2217424c1cb7316be131c5a4485990b207e40fa8f7690b33dcc0fb8fee8ee32c4458a84c716391cc64c1898c8c631c5ca9b440f8dba32d2132d23f1fc108361068fe507d63daa106c3f107c63da2098c20d026209ac13297111c1e575c7474265826239fa106c13104da39e473f4131ae1a1a84352826d04d6083414782bf026200fc6ea805f0212046471f8383279e05241328f0b017a15d470c87810fbe2134717844908963c54781840f08220f849598f0705af156487a42658cf219fc398413184d61a84106828f057e386c0f981311bf238fc44682158e8a480c854413184d61a84106828f057e386c136803d2bae04c49e7420d841a5c34352971d041a1bd41368e0b02610836b86826b042a196c10642158d4a) (ReplayFast.packedGroup 6 0x12a426183312b210ca62709106864f4434ae0431981764682152c0d51b6109861688be684b70cc4a9d41c5894e0e9425441c1879a18520dec08b06b2102a0ddc9a513960b444db418585960c2a0c1c03f1d1905de1ff91a3003e53920aac0bd1d0d054e18a922e82a30124330410581420712080c56f0a81016e0c281c6801b017c90589248017016c7b58f53001a3dc40058f6707461764a0491c30056007c0dd8f690bc201847b78f5b03823c62005c00d1ee2002c7af815300b63dac2848f571ea60524028841302023db41db8105021234648908f651eb20e140a89211241e0dcc1528f5b039a05da0a8c06b11763d740e684b4820b3d5c7a9805b1ed614240058f5f02a604047b683b7082605240a881052e0105460058f5f02a63d4c02d8f6b08263d5c0a4850902023db41db800f05ae04161c28f651e0e3462080c4130292043c1c48101001e5c02006c00b1ebe054c02d8f6b0a123d5c7a9814900a2105c0068f67020a3db408792831c5d04167b3805b1ed609847ad8ed304b5040608783890bad003602d8f6b082e188c0058f5f02a614247ab8f5302920e8c7b081011eb60414035806d00d23d747b48f552386171c00681551ec6109c1478790820b0e8c7a981051ede17543c4410580b63dac28484171ea601440058f5f02a63d5c0a487570fc23d840808f5b074615bc9e083e1020a0c9c7b4410580163d7c02d8f6b1ea63d5c91f832b1a3204747b641019bd637a42ef921703060de41948a410391002e7ab920500163dc40808f608017016c7b58f5700160ef43d78f6706323da2080cec31eca031c7ab920500b63dac0de805f02a25b6c00f8f6d0aea0e2c0828f670202485c2c387e8820b016c7b58f6d0716105c2848f571ea605241b5831906260b5c08284be837b3b0c7b2805b1ed63d5c1d18f6708960c647b784351ed104167b4842f0209016e95981bd0c9a3dc41da80c902a2017c00f921700b506f60a98e7d0c9a3dc41da8f531eae03240a881bd1ede108c0a48f671c5600740218fb51eca39841898f5b06ee171c2ac888a8fd32a1c87b8f5a8f5f10c411f91c68baf052416b42619e0e0982152c413070a224a130c3b71eae0c647b4841327f2018c716806106e63d7c05080a31eca007400f87e9241e08ac1c281c70f92200cb3785c71dc5096e7b383b7054a3d6c2eb85cb1eb24dc412d92350f5e098417a92571ec10a961db82a50f5e483c78383738826018c716806101423d9400e83850626071c2e38372854b3d5c130884705ea3d8c7b082a50da60474162405b80b63d6a49cc59b0b891fd618e8e3e8f234824774871b267d1756080810f1ead156614781c88a4f14040934379805600741bc83a307010de60518378877f05341df44b59eb6176c942444b9ece0e0c1db8f6d0f62213221acf651ece0c4c209805500ea0e0c284800b085e193c7b88f57018e471c9739303047a3d6c7ae8f630b96052cb5687f4864f0c9c87a43bd886a002c11f91c7003237b20e0c06d082a14247ab800b021e40f47b1832b1ebe031c0e0432b821e014c0a6822707790c9e280853e82ef14240298f57076e38b47b28177070a3dbc45d83be84b73d6c0b98f6726de1e4491a91ad0fd6108411a85cb0212014c7ab8e6106ee3d94007804304b63dbc0de8f6b0a124e7c3aa425b9eae053490880b300bd06fe11896d282ef3d5c18c8f69085e01d400581771ebe031c973864f1eb6172c7b841778b8e05dc7f78f59039a3d847ad811d00c6018405084b482ef3d5c9cf817702a6171c7ab83191ed2104c28480551bd637a412d81bf1eba0c9c7b885cb250a3d6a193c0a1085e182cb9a832b0e0a44fa12dc42f00ea104c2848055001602c41938f5b0b963dc472f82451ec63d7417b825a864f002c92e82491eba3dc403581f52ccd06f60de9272837f01ac0fa91a0837b032421481011ece3d5c005872b1eb206f47af8ec3240a3d9405892e706260e1c11f8f5b1ee24e5c8b141bda3121cac064842902023d9c0058f6506260e1c0df8f6900ea02c40a98f570176093c7ac8f5302920b5c2108f71049209147ad8f5d043607340de42d79f6a0dc20dfc1011ece3d941c381531eae02ec03684191ea60524b8041bd83ea2862080c101003e38ac0ddc01f1bda3d7c0a98f5701760c947b4806d063a3d947b58407041a10442578f6d0aea0e2c22189390ffe4e7c3f941779fde3d62080d7610202177c7ad41058016088c11581ba820310cc7a984b32ec2171c7ab800b1bd637a40828f6b020214242ea85d90bba3dc411a8fab02aa05dc7aa8f6321ee01c406e805f1de64d848be41bba38e3d7a0bbd7610b8e3d4c0a481bb1ec614240bb8fab1eba109c7aa4101820a3dac20b810083770a4ca0a81be820b016c080d4091ee1016e7ab8f53029250440de400b828a016c7ad800b1ed606ec7b3850902020e0c0828f6f02be05747a98f631eaa4884119829300d20b5c7e1841708223dc47b48325238618d42ac910a85af04147b78f531eae06ec7b3810f0f110416080838300163dac28481bb1ece016c7ad8145015a027c20a82d70212492402e8f59003e010c1c08f650b8e0e2c293937502090b5e7a9800b1ed610547ab8101070614240dd8f6700b63d6c16b815b1ec608cc14990ed0b8e470c7b4806d23fd0b5e080838300163dac02d8f5b013e)))) (q (q (ReplayFast.packedGroup 6 0x2dbc5b2861b1bb13b361e68ecca6e714e49b956a78d5e14e48a64f6b9ed60bea960d2c127615a1e36e8b8eacdf18dca86566b8d36443ab33c3b9290d59662698114aca7038c194564d88ea1384b2656518d7a0c7407d8380ac9b1294a1c964d21994ebe34c93aeac9b0c74bb0562588ea0ca4270943901e60c7425253798cd24de2b04d6eb191d5806b99802d0b524a52af7c699221d1ea630e87a8a933163ca4c519b90661f440b2919b22a91cee39d94b2a337466c2bc55df859e2f7aaecc2bf023d5736379858cab3310c41eb556d80de086aaa9c1e30c25550e30b9554aa2f5d849d25503aa061df2a89d0f52b1212f2a81d203111d53d626d824ca9cf0b445ba54d5a186496202dc69300b54e0e0cb9382a98732442638c948473133c11c432d8b8a24e419654198aae506435e870f02b623f2117c233045e416a704ce09199544fe31b9636853f1a24340868f0d2a44fa07dc55f053d03ce07980fb00594d660a39358a37318748dc47378d821cda717c0bd1c5d52ce2979552a93b1a94a6a5481882e59ba9e8c02727a134761658d1c8f8f13bc3e343c188320f02432c3e310c951ce393858898971c9462554578dc2530a433c41310cd0e962b283a49df31c5c77c47ad818e1eb20c1c1190305515637093fe861b09ac186543989c253d2a0fc10d24f11fa61d987e8a82b1b84b4354118d7a51527bec0671ef9503e23a94b2a813185cb5d54058db2545a980c69d26011d3623e874ca707185c9c152378e3a48da9f1c69f2b993c1634c8f04a7a3006cbb753bf8dde5e629dac6f304994e7e30d964ca72f187ca1c47a78c3e1e9a9b9c52f2c494ce63719338a6e30b24bc2536f8aca59623fdc52b0ff54a8e29592a28b4b09fc2d253618a62539a8acc04b22b14d6605a816aa6875c2c9b5533f822e5bba99bc049063e10041b1532d816e4ed2181c2ff06054c26343941e8b0b1c8c2c25303848e072a6f9c531067a131c6f943e98d32131c1f447a98d321e2cac9882d0cca4cb21f4c46b0f522ab441283e90a194bf62bb850d08760ee420252e7a9021b3a965c55728364acea6f8f2ca53b1adc941c557265d49ce3e1829889ef13dcb29525d89d651ca92bc63d268149261679314a47f5a8c040523582f651ea74ac55b1d2948be135927f2f09488eac986c90cd64d0a910c2cb0e4a53ca905c477222520661658818a40b50acaa7925ea3630b348d851ed8e4e0b2c8f68372a3e713cc78b51cf88d64b2c28780e32c1146e62999542a35b1a64a2b51998996577a8c6c5912b01458e3918588a2a71644996511d8d4a43ea793c7231e4d4436265918ca1ef0d7c1b28049081143b60e6911ca0c31b0425e503d8c2e187c58d4fff8e9a0f4cbb54fef8d361a746964fed8d421adca8486969f6b17c40404deb809a5ad242ccdeb10b23dd2752d6ab1d493eae35c82b909da1c7436a42ad8d720adc9a082df0bd60ab4154827f2e59016e15682af048e016a7b8c4df22b53dbe2c884b49edb11d488384a5009a0d8c18e84bc9ed7454c14c4f698d5a45b27b3c79303a13d960cb8f569ec7155c7b0c47d21b13d7e830838720bd3d76407869f239e21aa7adc69f0db21e74425951b0fa215b417d47cb806a0d043e5807a9eaf1a7c3c786eb10121ef47ab4f598c3e066c41e87b51eaf58342da4f558b1e199497e86109ea7070434893d8822701440894f418d3e4efa78cc52f2a053c1e15c8ee389da4a5a769d55514bd3a3689b872503093a1e285861490830eb41af42ef886e092c384815f05de210416581431d0e01c4b4086a501ae0bcc15a8dd49c07380c2064e878496057c38482ef10820b2c0a192231e813a1629895989083092c38488409cfb05240b542efa8960bba730c1111c3139460888de68a77185cb53443d89a210f429d956c9c7f35b43188dbc9037176c9de4153883a054a28cc51910362a4a701c04d29520d926f5c07710b23fb40fd8ffe9bd301dc0fb8db295132eb4542c33d175d206e5428519066a2a2228cc5191509206615a830889b318dc9a0409389b2206440d91d10efa0dc404c809302d5107e20f856d06e257bc26c48fd91fa1c3a6e1cc8502ca31aa6dfc42507ad36e61cd8e0287d30f8c1f4886e9b6b044470c91991bcd36c603693089b5f1e2c33585b28ecb1c743b24d3d8c3a18646ed4c4b859253ca39bc4eb0e6d2f7e31b8a878d7a59aa418c5391061087e30a821f08624d924f7c5492ecd279e01581e903de0914a01495f832e109c14648bb8d761ad42fa4893879a39ea445c4c72b25211e2d481c08fd30464b7747af808201823c8d6510b691e260af87608baf20f43da93370b69175630e86171ad115665ec8a3915a650ac5ed45418dc21bda284c63b1ca112d619e93f6889719ac86a43df8dbe11d488394f5094a03ec079837d2e66503a1d2c3df074a21fa21ac2cd02790f7e35586a90cd219946da8dbf086a36e45ef8aaf032e0a1c3dc88090b6e0f7c2f68d3c884f4b942db43df8672109c1ef44358d521aac2f28dbe884f11d46c943a5874a1aa43558dbf0c6a370c2f286a917be36e43548aaf0c2e19a40cb938287bf0cc419c8d9309b612921d2c63d07490ef62068409063e0f7a1d2c6ab1b5e1aac3568c4b0a9a3a14173895f0d4e3c8a1bcc15d22f90dde4f289e7098e27ba1b9c72725390cae23b86a92322) (q (ReplayFast.packedGroup 6 0x52c49d4566f8f3a466ab36c19b1431594e5fc8af92a2a2e2296ed2dd172d58be8a782a6a5270b34949547d82fe51f293bd347054d47cea928bb687eb0fd48f980f909e612ac2c685890092100c06f9276aa231c6c2a995110615577eb4a8f64aa2309bc38d9510aa6709bc71fd4111c7d544689b8dbd2d19527e1678a86a91b1b5c7b4548b8b4e58ba4ebc33d13ad348629585331a414cbe35a932e912718dc1e6889327320624342948584863be2153c2a70d7a4cbe2ab928b265d011616587170c6e4abc2a086790cfa3a5477c94a70c1e35b428d826f290a5b34a2580450cbd076e31b871703b61c2c34386850d7e148490491b49a4f187430b8d26a82f1afca0b82e71e4551ee96d854708fa1af44f78f22a8af46543339592a7ef322431e9636a6a33e9457c52ff8a660cf46f986650cce4bfc9fb4f43a3723d0a9a2c4cf2cdd4cce16591a6a5a306349b84fef832e164413a952329150a9e64082a70d421c5c7f786df21c61b5c6438c8315f217ac295861f19121e2c416942b14bd3b4e27e93e09a9b5c0c6464d33990e323457c861f1da62e22696d2d122350a9e6a68d2d1a660a9c5909187175d4bb62d89496854f48e415352d1a55e18dc38b86790cfa04c477c870b236a18e432f815f04864b4291cc7170dbe438c33c813123624c8c0bd9239259f07c4a3d82430e1948e616687170dbe438c09892ed264619f433c86371df218e40f1865f24721c2a8dec2cd011a428c0a083b929193a9ea4385f4964f187c30b8b269a1316846844e818c6e21fa6a6c2a7190e320c646852b1a9a2be430f8e812e063a9a740cc87054e353457c861f190614ac22c8e811d4f59b45c44d4d990614ac2358d4d190a0b34a994d4d8e2e11646a64e8189863a9a6a6c08d0b16154c9a8481d85964cca153cc7f19020a9c40e8d4d259e321a6a6c6b50d421c5c31b8ef92a1a39eca2b8d38903b207463f4d3984861b7c0c48e812885207664082a71fde321c8de881d221e34e240ec33d0c3a14cc40e95df0bd63532967cc83103a322a8dec33d0c3a14cc35a863705223be4a86815f1cf6090c1748c83191211ac9d18843102a4fc424f84c311020ae45c480e7137139ee73d91bd23690a9e9a28c7e85234a2c3b0815f0c7a1aec38b86df0b42521c436951121ea3a041eb922d293e3424153801f04da0a4437a92cf0cbd58ce8e9821cac0b0eecb025345990e32346418c81067a14cc30e963319160eec55696e5268958ce6418c810c6e594c556481d867a0eec40e96332c095d16263959ea21f0cf4299910eadcb188cb29566fa372524ab29c87f2e053a0634395890a2e3a02aefc6d72ba15516164830ea1ef43dc896513f8e2e44fa98bd70b262e00b2a2fc50b0d2d506e19e8cd8a7fb577c17c51bd8b4e2d7278bc557297d1b5eb7286d718d61c6c36d8c8b0dba44fc6414f058872297a373c2df27f91b5e5c48f05191a19bc37387b5050e1b5c0c98a5e8daf5b9438a86a10dae1f5437b46e79e2e3214b728f05191a1c5436d8c8b0dce1f44419941b0986517c29a8577087618dc8de9140a8bf5b947828c8d0db659bc645541b90923c1464696e50e2a1b6c64586dd1906198c335941b0aae58dc1b595450c4617346444f2d8aae12ea78bcf052e8a3232782c6dd19065b94373866f0cc61b94a2f8c811e2e11dc4dc9747190a135478292f70d921f5c071887309521fe419885571e59517e36d8c8b0dba320c373866d0cc61b94243945f2e064f8c364818d10e6203c24c83311272321c19e966d18fe2be40469328a8bf1b9ca9a89b92d325b9278bc6dd19061b9c3728c8108ee594ca2f84c31e2d594eb298c809e5b1b7464184770db6322cb7286e70dca3cb486c83b918fe0fcc21d87170c6e46f40ed5747ae8a323436e8c832dca1c6437389b92a6a53d4640574585da5b923eac2cd15f115fe3ea857eae7b0d1c252573984ea5cde0719166ae5b1874790572b8e4e5ca6165830eae4f1c94aad57258a6a51ca41ac8350af1473e2978539239d5c862a1932ea4ef04f493b813aae3f18648b64f218dba3c826f9c61d1be535e630e85911af15c7627595f0a7671ab49d9571b8e46117c32f5711a7321a4486c561f809a587a3fec3370ff95c3e3078615048a511214fc243053d411e82086d3208d513e374944e89ef1ae427b570d85ce18c271fce3f1ada2a1ab80c4c715a15816848951da3764282a84d51d2c0942f621695089f1f1bd40a1441d882e108c20e90bc9f0707d47c74e37859a088216bc2e9294e0bca0bcc0412e1a017c0508f4f02f238da007d701001e0b5a76ac06700da3e0a28bc517085e5622319d6ef1daa105c1158632988711ec2544a419482310ab86c04102f217c40d4570b890a120c01656ef882e1122b75c04103511fbe3f7838c808f011c0d456d788ca197ab69c6d919ad50fe2d481e50c2144f6218913ca42f1214070400d8746485c2ef802b001a02840e34d5b80e650fa692cd251ab60ce46bb56cf8b22065c2db560bac164362a8bc6a50ded4416a8b9104ad77132c2638b24820b041402f56b5a8d629baa93d5272d5b2914982c195032e2b7a979c47d09753f067e0800aa1e70d0c8794a5994a229642638a4c9bb30f0498292508f23187c12981950f2135ee0ae842f230200a49794b39967235ec3108b649673187c30e8b3896df) (ReplayFast.packedGroup 6 0x30dc2998c44af575eac616853318755eae298852f18515ea623f84bcaf4b31642638c44aa5b028404f80a305e63a32319c0bf0c652bc6a968aed0c2e2bc2a96c61b0c3e317281ed03d2a5a3442bd1c04b00595e86263962caf3f4d1c04057999ada5dd284cd09901015e5e68b861b16315e5623a85b8af274fb49d657918a6256fa78ec54f1e395e3eb92978d8d8e0b0c26d9142af1732ec2988c96a8af1264a2b57898f661efc8944c39987214b461444998cda1262a06c47d28190c6685f887d0fae5af421194bd2d42053418c52f78d5a09d407384cf25ed5e1e9719123021652f2610cc21099630f2bc2c4d7099627d2bbec7b52b815de608d8308aae71b6c583432f865e0aca9b7d36f2ae614ac5a55773810e1022172c2e50c8259a290bc0f1242d437e39390deaee353eca1ac5352869533e07384cf299d5dbe0af8562aedb18645cb576b8d8a3262bb4d73325295d8e27085feaebf1b1c040575d88ba113405845538d7e0b9c2a9870eae4b1c8c1fa4d7f8c3a185c6bf569393fa131c4fa5685868a5c1a8c1c6a90db2460ab3cc61d22e9588e22f9622acdf4a147a78218aca711d4260564b8a66365290ac2cb02564854047944aac5f11f4bb441898312184ab04c2cb2d01580608f80f700bd57362958533151d55beaca8a38a45f0b2491755218d4a1b8c23b869692eb25d4016551b88a2118c0584e4d80b202c26a3cd3d1af9349e17280b0868f1d9c72640f39a4e129c252834701e5349e23c847b01e60d642554d239a46349c6a340478432011c10e54ef8a5614bc65754e582624722a65d521172d348e69386191a4551ce26784cb132944ae35485290a7244aa9fbc5332a694d46a0784db06c63a62865d0cb0b194bce95d843726811b9e15a86e68a8b1b84b0044fb856a13ec8a143cf8a8a147cb49959b079e0f4ca725217825a485a93bc52f2a69468e298852f1ab13c4678894e0a32f1b6436d8ddaa28f1b6c66350a585ba02c26e1c37b28713536a55956f2d4134fe5d7852b1761348608594ee991f1164ae64c1d849a323260cc4db212d2dde1988ae389b63a62545c54325e51cfe39191968c030b2cb9583731ce647ec0af815b2b363c9ca2592152345093639f824d0596323c39286a50a82321c64585930c2e1aa469f424d849a5c0c39f824d17f218047a5887121860a9c6438c81190a2a2c16788af1a8614d46418f2b02563ba48fd92ff18fe4c8cb294a8ba62a594a300c2a71a965bd45dd938f032e2a2a1fdc6170c01093639f82cb0e4a0fec35283f522de09346478ae31a42130c161914295c71ab41679315190e5824645424d8e7e0b2c1fd86a522de1c941538c271842308c354861715c60b3c69084c32cee51cc2c68b7701c6093429a8459228e30742968c1895c74c54571954114913486457853509b651ca1fdc73f191e0a9c64383fb059e4c5457c95bb17110fee64090a505963d2c45788730a6a1fe4407959b1e4e10ec63f861d067a14cc1fd96850941212e1ea860e8e7f0a9c5dc8bf91096323c635873f190a453c4dc8dc309aa518a39fc6ad0e46348426191771712038c2c48275051214d439f87b29a431c8c45785351e39212e15382eb17722fe46478c871902212c6a68c85217e14bc4398d211712546c8bc861d01c649da690c6d726a1212e3918b8910961ba430e86170c3e54d463f8c8b15f21f544dc8459011a45bc9fb814290971c8ca6584c30b12163429a854308b23484425560995f2550452f54cb8d5a1b5c45795930a6a14cc7938c7e991f0a9c647548d859a023409f53f78b1a046c77e532f990a14c463f5277a40231fa91ec727030947b6393830e9837306c26789a6a2874b5c8f69472a14b130cb818c8f21375c949db4bb9ac1231aa153cbb9054d2c3693d81ee92ff1a6c95a42a792fe4cbc4bf82a70e2e426c27b9277190e2c3435a86a50eca137c23a914318d62c9c34d90a4a287504436f8ef90542531ca4585dd2749429636b8c8514be2be4641964b1371426e153897f0eca11d4b2a82bc9a731c5c31b8d391df13c161218e7a9df709bc8a14d498e2e337269fcf051711337635290de92ff25fc5dcc717054e1a9436f90de92ff25fc6464b9d8dbe1c5caad497fac5e25fa586c717054e1b7caad497f961a1c5c15386df173a556c4bf4b9d932a461c4ee4b29859e1af477d4b0da4ee2c341538c87191a1c5c36f955b15f21ba438b8b89190a066c294952527ee320a586d2770e2e0a9c36f955b161a321c30f8af8961b2c3436f82a70e2e556c0848b29213611d4a468cdc96531b7c15387172ab641fc36b8b9d0dd61e743de8873217e2ca4a808bb8973b1b5c91e8d48961b1b7c15387172ab62e7438b8c870c3e2c9c5868ae316522c9431b935f059e4cd25cec6df054e1c5caad8109173a426c23a8cdd09aa321266ec6d7165259e45dc4b9d854e41fc66e86df0e2e556c36b86bd08ea2e7469f96792b3e2ee25cec6d7161a59e45ce4d3f8dae59bc5924cdd8e2e1b5c66e8c211a7e1afcb374d399a7239ea84dcd49299634fa389c6bb0c861c4a7d9c55f01613ec67d98faf9f620f9c1f18fae9f63426c1f88fb09f673ecc85283eb21395d6e112905aaeaf0b7c0538d6cacdb59b45195755830a46941875753af3a54dc8be574baf3a0612ba3c33109555b9697196cd81c64802b46c3312963))) (q (ReplayFast.packedGroup 6 0x543a828d5c114ed40be439883d1a9b2ddc8484247a6d646a40a141638d8e058c1238ba58be23b6c04049718be25e7a123c1631a9a25c484581630d8e0b142f291a30be2020427f905124ee2e9483694290396091c81752778d8e0b1427f81630bca1ab4364887d0fae21c443987b50db629ac51785972a464b8c68c84690dbe1a8c2e2909f0d0a123c5438b0d2e922872933c0fd01ea3ce28d1c1630be211d48d48d1909512a1e127864f293e0be24b8c6ad0d9221cc3da8971031a53fc5c349718d5a1b2443987b502c61b1c16285e5234617c404084ff20a225c45d2906d03964ef41238a8692e329dc4b894ad1461468e84581630d8e17c404091a32796440407e80f5226a3ce28d1c6db2fd6567cbf09596a117058c789c6c713f935362f887ae974b073470e908a94e719648d849fd859a1e862f890988b5f44749758e2d1e250df61be85f48a0b4e543308cf882c714145c981630a0a1e8435686c910fa1f5c43890c310e61ed436394ff0b5e27f43918a7308b235345d295ed1b452e96b4d96230be929ce35686db29f25ef4a7049fdaa12270c93b8ca48b5f1b6cb7297bd2b7e1864aba94ad13d111ce8d18d9482c714145c984870a0a1e8435686c910fa1f5c43887bf10e61ed436d94ff25c6038c01b917708e62e74b7281632b7e1864a7689e91afa0b448aa4163ab06448c2b394bd1a42058c4fe45058d5a1b24439883d274e185c3d0887d0fae21c486186db0b5e00ec539959f0a0a4a947a1852f049a2e2ca84968d08b21c8c5178d4d260929ce2d7803b0d5a1b2443988552b222e347a18b8a8b5f1ab43648873107a424419887a110aa1ed436d847515c616bca2084a908e6038cac88b9d14e62e944cb8bdd13292e9643d876f02ca5964a5e8bba94e72ecc5ee8bc080771ab43648873107a4e9c84888550c2e21c43df87b50db65384a80926700751e8636382c514e61e8467a95e119d218645d255e188ea395c79d8060974b1b1c1628a730d5a1b24439883d0f6a5fc416697ef1a0a2e9c36d979094e71ab43648873107a1ed4bf888550c2e164c9d39091031a0cc4b598ba5279e138c53953cfa79e3c4ca004ba5a1220cc42c986170d5a29cca2095e108722e945cf8df31741578653b8f4314e929ce2c9861714e610e4af08b9e94e729d45ee8a72afe35fc453e8b172b822e9abf8d3a72ac35584b74819515954bae88e868d09524bac8d444b99d6e150c25c56f98a5e5be2bf7d11d09b63c4abf6ccc71e86326abf5c61b161f186458757e18d7a4b1c2ab97e093f3564c44589f8ad1b1ab493386db1116588c5c855ed97de52b45054b15974a540458a52678c2e42fc43886db0d5a09d439a94e08f431ab436488730f6a274ca568ba68a0b1b6c7b486ad0d9221c43df887310aa1ed441e9091274e2e34a80803a88e71ab4364887d0fae21cc3da850517261b6c35692e301c645dc4e184732bda2c0a239ccbb2fa245542398e088a0b1ab43648873107a1b6c30b90912d1a3da41988ae3172214a42b38b9b171e11ce38b9418807700ec77a85930db61ab413a92e303224ea414e831701a6005c39987a108e614148508eef0462499a7d9c5611f65564630b9590afd31884299833528ad5f9e5bd8c3d230e2b9abf2c2a71a695646b3285932b225cfe0c6973b86625acab89c5311ed152c605e8d208b5f4e3c19885af29614bfe26392feadaf1c8cb6b56ef817e5bba225c6630895040620a81009cab02f472a416d817a05b2b5dc7270b1903ee35e80faa7a300a49e84d4b854e352a2a9c7190aa53b560348ed4a5fb14a497e4f338a5e3cca876c22721d90fa629483e887bf1a941ef421f843e18426d7c69b1b5d510e2089712819b014c06654058c2e501283cc02920f136c602a8db0906314a4418488b8a5e222a7ffc47d1ffd112e372844a9bd3093c6f44fe581763f920aac14d02a904060a68100a36746cca2155238d3e548a72ac4131ca905b60a6816c967f2cfcb9d424d8d8e0932b59d2932d66428ab46c6cf10e61ed441e86db0b265a348484b3fae7e5aec2688b3eaac752d43339562afc75f8c26784cb13995f8e4e784d719b1357619b8d5cafc3537cb294dad9aca36b2befc40f1aaa567abeec339066e2792bedc9492b3d5f66704861f1bf127ee26584d713f55f5e19c8c28a81b0ce419b8c90a65b019c99647358d32164cab3848b0e694a8637192a128195f566d1852f1b995f4e61e852f18a15ea61be97a8afa332ec2948cb09153134426b88a8af9f53bc650852919455f36733855f1ad95f2e16184e3228546f619891bc886b03e421a52a3a762464c31492a2a42b027c90a57c997c614bc5e857c7978a14cc5e857c38de6086266fc12d19bd5f063de95c0af7f28ec2638a36987730ec26384d513552df65be84c716f5387e70f830a85af10a421582d682c3282c4d882d113a504a6094816081c31a4434980e09123158444856818d5a1aac62d4e01a9fe300a668ce0119a1557616594111c7e027cb40439589760e542604d8baaba35642968d8aaf7b32942998c96af7734142978cf4af73155c47e4b818d5a2e02a88c7092a2130ee4d784cf1875592e8d1964b1add5ece6d384c71ba1547ea8f8bd0ad27314c2638c3e9c17382cb4957b1967614c45af437b8d820dec26e9380a7131a8c9c45617ac2e2f342998bc0af5f) (q (ReplayFast.packedGroup 6 0x453c3cf86c708e625ec4c897df132b58bc2f8909901021bcc35e97b89323186c57d497b8db6186425c8f690a62328a239cb3712f611ca3cfcf130f3d263e36387a08f3f04448a784730f3e25ee25c86db0d5a3da44459617007635ba25cc6db097111ce36d95751ed2585c01d847292e314c48b6494996e23ca496a80b08f8f453c08844558db6185c22a95668f3f185c2c3c619192d08c677a90a11dde08c43cf4503a57e252225cc6190a663da2248cad10a5e2b5222ac49122d90d3e5c6852f17210b0636d8593236d06ee36d869929b9058e166808d1e6504460b18111037626cc26b84cf09aa308c6208c551cae2b8c1bd8c3303be0cc463194e318b906ee088816309861ab416089d50d9621c486181bb13ee277c2638a01069e283c73485351c290d3e2a68e148583058c26a84cf09ae044426181bb1a6244bc6cb41bb82c6044435684c308ea129cb9c8b968223058c08881bb058212e44d889ab0996269c61d84c32c4626d422a91ad1356132c4d38c3b0d8e186c30c897b069e26a222ac52b0a6626b44d4854308aa161a25cc1bb0222058c16089ab0996269c61d9623281226d2160c11103761b6c0b184c3058217fc4d48619098617fc4d48475220e077c252899101c6269c1a593af09a214b44d784b913590b0608881bb02c6130c4d88475220e12943e389908377058c26a84cf09ae044436381bb058230ec60d89710a06186c30c8ae718520d3e22f834e8a07588c62291ad0a0617a461f4503a4c221c4861887310aa1894a7d954705460ee42818eb729b525c608881631876588c6228c3d0c2e46b461e8b7b2d2a2932160c1630222135c16081df17f10b060b184c30222135c26a82c1220e038c5718331268e300c4aed56728ca1aa45c247c781c60cc4a3242c198a2307c30b837b28825a7c62941bb981a303c609962306f65104af5833106a6559c60a411192ba1f1c08886ad02c625c4365887110fa430c3eb9783058226f4265898f1372588c0dd8be712dd263eb5b9623131e52ac31285e913150b060b181110f8e2574bc186ad0d9621cc41e86db0582265430d8f69092242444e14995ad6e2624b119409131d0b060b187c712ba27d4160899892e326dc4aec7c712ba058c26784d519461ab436588710f7e21cc3da84cf139d25760b184cf0f8e04443568b110d9621cc3da905117411f1e4d0897102221ab40b184c30d8e1a644ca86cb10e621d43da979f12ba0d4c3e380e3239a4b8c4cd8adb1e42265a4d0c97102c61ab436588730f6a130c88380e313424b8c4cf49a18582264a4b8c1630d8e135c26a89a112e2077c64249a18d5a26843658871218621cc3da883d02c6135c4e68ae3268e45dc19880e321224b8c5da8bef06f652ac3128bea939b27340b149a182c6135408886ad0d9621cc4d086ad0d9621cc3da883d15c645dc19880e321224b8c5d349a18f6a2c546824493867a5812160c6ad0d9621cc3da92e3250e21c43df8275053a2fca088c6ad02c6130c16086cb10e2430c08889d113e6124c4cc924128e6268ca5586250bda2682249c163022227444f986ad0d9621c43df88730f6a0b3413a94ff25c65b9414e8bf317ee1a8c33d89bd1376272c249861923592fde36d89f513d2124c30c8f6897e700dc365887310aa1b6c34c85931dea559c0c8886b01a60c5c6278de693e727cc5d9c999098e26724f9c6ad0d9621cc3da86db0d8e4b8cb7283770c323da4249853113e5274635686cb10e61ed426186c7132a27442d789fd133d274635292e301c6129c3469400932b1ab43658873107a130c4e8899d09a211d44ca84a506a60cc4848899e93a31ab436588730f6a130c4e841118d5a0b0436588710f7e21cc3da8163099e04444e78bb2977355447b44bb389aa133c65149cf971a133c26192e3021a448c9208cac8223058c26b86ad05821b2c43987b5059a1a944e78bb30cf6077c5dc95c902224b8c5c44bb389aa135c26181df17662746ad792e2939f058c26b86c7139a336c60e49cd89aa1ab436588730f6a20f42618475220e1294071833125c642445f042c18d8e0b040b18bf3139a273cbf184c713a2588c17581bb1dfa3bfca0049cd8d8e0b0435689cd0d4a2e74a0082eb03763bfa4e6c9d109a227340ef94412ad2274a5f9c163099e31bc0b184d509ae1b1c5fb8bf3059a336c84c4bf782c6135c3638c1d19b62fda688c275170d336e3e386a5173a50049c982eb0dc658ac0014bf782c613546394bf383be336a2d7cb772acd058e0b18c0702c616bc4e34abd88d6431ca4c93a88b5f16bc35686c910e61ed40b18b9714a329b4ae08b068b5f058c5cb86c713fa1ab436488730f6a2944a5681630d8e0b142d78d9f14922a8a2d7c6ad0d9221cc3da96e5059a21c43df8b9d0b5e2af48458a4905a2376a55ecac3156a2af48c18a9494a31ab436488730f6a058c5408a51163657045cb4a5182c61b1c52889fd1a2129460b18a810d5a1b2443987b5172e29260cb94fe82c729240b18a5095c3186c5704b7590f21e5c5f94a5197ee291c5ba86cf10f21e5c5f98ae0869f0b341a7909894931b1c4fe86c7058a058c5248b752346300a524c6cf10e6215441e86db0d32294c30b8593278a42440c683310f3a5acc5258bdd0a6246e45248a51149a13bc9e751a38b26185c0cb93c4a1171ab4a7f9165039a) (ReplayFast.packedGroup 6 0x30e63319222985b2fec1688c6c98575c5466b49a79ed2269a5c2c5a713cf279c5c24bb98b4e2ee2611c6b10dfe49cc44b4c21ab7256dc6d04c1f8db2585260dc6d90dba364a5fecbfd0c3a187c5964c13866e30f25fecb410c4235624a6ccad18de0b445fe48db929a236c4684c0dad862fde28489f897e71a6ca6b4beb87024da48e180af03112ee6ba0860e976b1b746584b85879618521e9c3d30aa90e7e25d839f09812df6af586ca965f365419a8d6e962b0cdc19c8b2c96230cdc19c8d5693ab1b8c3708003298227522d1c6c10b46178a575c4af2565152e05e8e4a84cb153c2a59136841b08341328fde95c31b842d0949c95b7047c9b54abd8c6a3422545c59f0b8929666b68e1e9037090440d91ca94a324e43308e38941f21b48e585f494035f5c61749f98c22184c03a850a93ef01341b249f3816a467a4efc2e11c0d275620683da93a354749d349cf8192018a4e6c0af245514ee34d853a936b5ddc15749b38f2607524d7c69d0f1e202419c85b30ce246524d6c6c509ce2a2a4d5c54d282d26a6371939c93433ce4bb4497b86ba03f48b9495d95fe14ac57e464b907a215484896272141150e37494fb286a551a279c2a717750446673833d19e500ee01d8111180d11ce2a18eb708fa25ea088c64b022211cc25ac6c709ce5a5c920808088e700ec60181110c9612e4088803b0c9611cc25a84e709e630ac61c44f38a86458a25ad34722ee2b8c071833112b911ce088803b0c9613cc25c84730db61a644d091ad22da1e3c33288092c46311461b84b518c1268623986db0d3246b48b6959f0f1e19942618c211012490462284b5186d13ce01d864b13420444279873e934311cc36d86992c1e21cc93089a127da4eba4d0d3471709192e4d4864b134200ec4d58bfd0a5e30024d5c03b02220d5c07c917317fe14a460049a98c961ba401d8111135226ac8a797d316fa5f9cb7c93aa935726a432586e9007604448a797d32fce164cb7c93c49353192c37489a10076044436389a9229e5f4c5be955514b126a68a786cf10e6215441e86e92fa6164c9e287c7ae7e4242325c9a90f8e00ec36d86c713563c4c575861b2b3e45b432586ab0bd25a4a4d5c7c7135200ec36d86c7135626b4acf916d0c96131c2f495f2935b00ec57049ab859a263c4d4c7c700761b6c36389a9134e2df430b8f6514b126a63e389a100761b6c34c86cf10e61e7430b8af116fe30f4b6692c4934300ec08889ab13421b6c01d87c7135a26a430c803b22da1aac2f29692935b00ec36d959f0c322fea4d0c03b022226844d5d14f2f5526a661484c71859269ea988c3c934300ec23986db0d8e1a643e3878b10ea1b2cacf86ab0c9617b4b4944738c2e1864617403b807611cc5cb86ad0d9621cc3da8a5093371b2c4398875107a36ba4cac11b08fa1af4796467b907a203c2d9849f8ce2127a239c03b0d5a1b2c43987b508e65b945cb44738076326c239803b059a1b1c33d899b135119ee088847300760b344ca86a30cf6453c65485331b363da24cac473022200ec8a796990d5a1b2c439883d195214cc7b4866b096a465a239c03b193600ec65f89ab0dca269c088803b0d8e2e5c943818d134211cc4ca8cb4935700ec088914f135a365c29989a7135617c46a949ad8222453c01d85311952131c4d5c6ad0d9621cc407803b02221b1c5cb95bf28ae0cd436b84eb057e3c424d3c03b193604448a7803b0d5a1b2c439883d10ea269c6e48d970c3a0cf42998dae934f00ec4d389a98c3a331a4d3c111229e00ec4d384c71951269e298811100761ab44d08df3228e53845cb49a1a29e32a24ccd3cb06ae591c0d18c428f43132c7a14473898e2af222ad3b127e2038c8de403b88aa0444239803b0d5a1b6c36384b90f4217c44cc86f3010250642f289a129de45b430d8b0093431ab436d888b0c362b2413a8b05292a2bfa4ccc455022211cc01d976309721ab465186db0d8e1e842f886f3010250644cc916d0c362bf24ccc52919411156789803b933200ec30b825b8c362c0a01dc11108e612e48a786ad0db63da412d888b19761ab422a803b069d096e08884730972453c12d8ca30ace14a46568717283232824ccc4730d5a1b2c43987b52dca2e4c30b86cb10e6215441e89918b26559cb9f93a684b7044423989912ec6096c36385f109721e840408ce10de61794a0c8d110db61ab44cc89f90c365e5ca4a8b1293331b6c5888cf319e2186c2948f689323096c81e84730db61ab4088914f09721b2c688916d10e25eec39a8c6e84b71b1c4fe847302221ab48a784b913221b2c439825b1a0a33fc67a846b02c5096e42a883d0d8e5644848825b19c1264616692ef0d5a58bc9ab8f29236206343658873107a1ed49d394ff174d12e6273873e88e711cc39184b90222139c36d86ad0d8e453cb4b96990b12020429a8543166e26443658871218639a45dc4991a29e26424cbc5970c4a560225cc999132e11cc08887c70e461ab43658871218621cc41e887509ce5a5c92085890a6a150c73489a1097235f49528d2893431a646c995751e4235824cdc6a30cf65a5c0404997932e266616686c721325a5c239499788e61f1c088944913231b6c27387230b12150c5978f6892f7537ca52479f866e506a239c4730222453c3cf8ca30972530a3cfd4c30db61864b8944738222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c7508cdc9a975c941814af59b260cb41b9cbef18c23c4c5b34303865a364c3638d4b260a2bd416183732e563a7c750830295eb364c1968d4b15ea526498794db067a461c5e44af595ea2cec5a486ad1e86132cb4e8b2a9a972fbc6308b671b464bd426184cb2d76117c6a554dba30e2f52a4cc80910f21b2c8c3943ca90b0cf419b97e4950b20f47ac8a850b75364ebc78d92a7870b2c8af4d93865a4984439883d2786364cadd930f150a1b1cb4e97ca950b2a14b1e8bbc950b5a3c5424d93a4c221cc3da91270c4246b489385331b2657045e753c3a4c221cc3da93c3161e4f3aa0bc33d0b754f4619e910d0b76065c56653cfaaaa46b45688533159d4f0e5a08b330a664f2c8d652f98dc24be29e0d5bb22eb45d451d535b94562b048c38a4495632ac454992eb8a624f1296dd15d172d457e59b915d8e4a1502893cbc32b8230ba868c4d11d093ce658791ac9e4708ac9e04be59e4654245f284c72f7e4bacadd8a1c9e4716ec8f4951f2f66498443995bb0bae12545a14be5aa1206540cb9700967f1b1c5e995bb167d2f8e5158ac12a022912597d67f10992c6eb2596952c2d2c3e30f93dd0c3a2c3a588c7250d8e0614167883f0bea188c1da940a961f29245674a2396222cba4bdd3cf144521a6b55935a8c8f117c27144b5859653c224cc2cd13510d7629984cb066a1262196c5e50be22f8cbaf832d0dbe1c5caad8be5059a4614441432d97c6191cbaf86bf096a21a4196840f06ba1714868926701c6140c46d8b1b12f50d76323886906ba130ca52435d86ba0d2cbaf8be3096a191c4bd97330dbe505a4bdc8db29310cb69e892bf12f63ce4196952106965cca434cbe517c612d4a42975f0c8e0b943518f2310d217140e3859d0d261a4436f94110562177488291570e12130c29a8d550e2e1b3cbef887b10fa57e4587882b0fae15dc543915e90d33c8c5f184b52ebe191c38b86a30662594443491270e2e1afc36f84c32be25d4c34a8d0b1d3521a636788692fbd3c8ebaf8be30c8e1afc74a97b5258d2f8e323975f0b361afc36f86a30e2e0b948e586370c1e1c2c28b93c3288912d625a962328bd12d6323945f096a26ac00c809d00b9151e96d85471e452d56311915c96374ebc8b686ab17c52c3e5aa8b0f1635126634c849910e61b2433195fa8933203c24c54d78aae4c9aa60c5170c1d432e16582b5061d13be39392d709de432a933c69124ce12a202dc6910d16016aa42c5f1290928162688a04a94b11d41a5976a940b135c50249a186ba0d2c4d054858c8e5d7ca42864f2681527e6c48a8aa9334afc47697daa92b162c256858ca90b191c363872501020b7c0c251ed856a47b28bad175146951968a795e91339263e9d795b12b3d191e36389fd0c8e00ec165898e94a31b8c9c44647a8be191c5288938a8bf1b1c7da54578c4246b2a24cca101ce26faa1ac5c524ce4342a0dd62f1a3a0b341e98fff1e92078c10c5409898e4bd26d0cb970db63682323c6c70dc21c9466e82cb12721a8c3928fb50be253c431b940928b6191a52cc45314b14ea60638220a5eb1ab497a95c0a39718dc8e550eb978213445d64be3976e13445f14f1383264a1a430c72310c1294631b87172c6e43aa24cc4990f39191e49c859b1b12449c9d486471e2607a452844e389c65aea4fdc72329e1278e4fd8d35099e278a875d0eb2812197cbcd9362a82f16f494a54098c9a43a48754ccd89964fc23b4cccd0ed14f7630e861f15c94f3e30e861f14354f2e64b862116054f1635486d924c245b44398a231f4a187450d4a239446188454952eb9b4e368c9758aa4a753472c87581e9015e4d8a9c9d0f5290d4da6370945ea5d750ac5a4421f83ca087a96aca210a5e28725adcb5b0c2e2d5a959c2cf2cd149de64e83bb196d008e01180250b5549ce3b38015043948ae27084aa885710ac2148710a4471b7c9ee51cd8c6e1c5c32f951b0be946de31b884aa3470804b398be6a33f59cc0ff4713aaca46cc3894f058c8e19140584a9189aa5e02547ca8f152129ee31b87170d7a3c145ef4a7794fa29d453d92ff14ed460e5318a671be629826d0cda12b3d3c1677f8f050e15458e32f90c788ae17d2845c19529b136866d0916c98bb133c4e04c55832a2fca620cc5d1882315497f8c32a0a35fb4654426384c6432a6bcc33d1af13f7e17082e32a36516a547c5290a622a3a7dfc6dd15fd3cf638b81ad290a3bfa444c69b11110cb619685c500e23ce277fc7170c6e3bfc77c4f2d8d22169c1b184a8835b1e1c0d6870c9e27007c00e86470c8a07a41eb86149e23184430985a707ad15762ae976687a30f44322860e9dff39943854eb79f823efa382c70516ba183a2c7c58f1e79392e2a68e4a940f1aac5034e4b89ce5bf266dc5090c2127e67078cda93cf142c4f3802c909727e4039850b109600b271cc24b0486184270fd5790a5614cc6b34dc98cca2fca6d7c5910b9d368635586ad2d2534e638b86370d7a44fc69c4d958e2e18dc69ccd390e15364e61e8533185d35662978cba9aaf31cc2978c6e9aa714cc6514d118c3a1baa67accc32dee31ca679c61d0c3e2cc22bfc1650afd2fc61e68bf11ffd33c6aa3862521b6225266dcd7d0c422d9a629c69b2ba10d3622b834d0819313e4f780b09887470c5f58c3b80562ee24ecd7050811275e4ec89d713b9) (q (ReplayFast.packedGroup 6 0x4abc0228bdf05c60b841489533239911960e2887f25ae0b2ca8892d705961c6cacd846514b10eee4e88b8b07762e3a22fd13f05210fd656a8acf25fe2b421e7c275148d0c0e89b940a84c7190c43f41c584c60cb40e283cf06060fd422f868b1532550c6c2468b9a7a366caaa8ab9158614c49d7959f2cd6038c2d7c4c32e8d117e6be91972b0634f44c743f5860607141318453038a0c0c41b83cf065a35f48cb8dcd1b4634f4ba2430386064dc422f9184879f0714131830305920f3c1fa84530d4a4572229cc9f08a62a9497f8ab889f7187464f44538c3a55521fac3030d8e446433e8727059209ac186931509f618e40f182dd12910f3e0e2832d19950e9e96b83cf189d071618182c9065a1b1c392826b061a4dc42298d1d01120fd4352955b1896457434686830d1646acbb28003059e5d0c15180270c46197c6dc90c90bea444c0e283b1074e4db21fac5af0606098c229926110e620f43548a2b12e20fd48c14971a4c221cc4d186a90db218744b849a3907a1b644d18c9506e714cc1b94a2b8606114c2d7826b0e4a498443890c3148a28ac6aa95b51922131c33d8c92948b0c0c22985af148a3554ada8c94948b0c0c515c9512835268e6cb954d153916be18193710ece0c0c186845304d61c9419690cb262a0b3c774824305e60a8c21a86231976329432f84c7210a17b458844ef8c2e187454a8a4918650fd60cb93a719350dce30e957084c70dcc181832d17de2f241318be925fe2f548a7876726e1098e1b9832d17de2f2447d83030e4e29145cb83f5134628ac9a28bd50b5e1a9c26d8f1d1eda098c27782db247928aea1e8a2b2ace0cf45ea43f58e4e2fbc30e83f517aa0cf429992e72ace130ca1e82b5228529163938373065a2fbc5e4861d06061b1c3708cdd17aa0cf4299826b148a268c26792e6948b0b248f684fa945750f42d74a19956a2a5497f8aa28baf35345cb44fba2320b24b95923d04320b0c1218ee905e63c24ae7437386060dcc9308873107a21e435482c904d6114c27d8b972122175c1fd8625156217b450c8bbd296a2eb250ccbdd2c522eba33dd39b2a0e44aa27dc3030e4a0c340f1826b08a64dc468e82c909f6432c3b344fb8e4a1b1c0c282cf139a0bcc151815f0c460c3c32f82c31b7250b42334453861a09ac16484fb247a0b3c12182dd276e252429a84532b35175e930887310aa20f443c82c90e4a09ac1868c4b07f6075c31186251dde197c21d85d717822efc5e2912b0bda43aa2ebcbdd07762ec42f68bda88bf4b5c22f931528ee347472f945a89f70b24363830d262a39cc1678ee905863c2484d4373865a2e4a181c32d06e613ec18189f9230e55545154303865a0dcc27d89f9148a2f24982830317d214c42258dc922d90c0e27d830317922b7c52283730bae5c944d1867b2da22eea33dc33709ae58ec21d92d88baf175c8c38b0a8baf29145ea8adf17920cf497f930f17d2210c40a85d70986133c8a182b51345175e299833d2e463d0a27dc37309f619ecadd8afb065a2864add85d725d628822ebc32d0d4a0b2c8af926110e620f40cb85d70b76038c519c331278d2866add86a50596457c57d82cb2b761a949308873107a28ccb688a1917ba45bc5134a33a4c221cc0cb93ed0bad19ee27d837315ea19ec30f926110e61b6434c917505961a949308873107a528496d467b86e613ec57a86a524c221cc41e82cb146619ec51a4a3385961a949308873107a2c3cb688a8514652c3e1658af50d4a4984439883d0cf7528433d4af5a4c221d436c8699159e187457a92c915a92bd656786a524c221cc41e82cb2da22b34542cbdd0cf745bc5cb44fb8606498443986d906e60cb427d95bb0cf625ec6a5467bab764f3c30e8afa89f713ec33d926110e6585c36c8fa48cf713ec542867a95632f1419e8bd0950b4984439883d0c3e0654542942b0db23e942f697c689f74984439883d0d522b3c5688a110c3a3d0c9e88be3099e13ec4bc4373865a332c19686d90d522c0c9e58b9322da5e2c196837324c221cc3da88750e4e0cb434c8ab115263c84a7a8aa89563064c52dd3ed05190dce9e597bd23590c0e52d8303065a1a641b98ab112f64d6c36c926110e64f0436c8a2114365c4c5094ab1865a0c0c52d8373156227e49828af5230e2e6a57ac44b2f623d5c56f4ab1865a0c0c52d83730d4a1aa455895bb2a822e5c165915c95630cb41818a5b06e6498443987b5161e1b6455895df159d2ac6196830314b60dcc93088730f6a2c3c35486d912e254249d58ad486e70dcc558935a86e70dcc93088730f6a2bd48938b3295eb498443987b50d521b6457a862112e254245f094ff18a12bd65ab85310d4a4f0c8d64a5b86060cb452d897b26b61b649308af510e6352c7ac8a3514764bfc51b4a5b86060cb452d83731636536c5a48d75186e50245e44b49867a4bfc9878be918b25f044224b1b96be2cec97f8b4894b70cb41818b1b24c221cc3da8f3914b52f8e6f9833d2a1216ea52dd26110e61ed458d8b0328ae449a181c303065a296cbc6972514b719ec5528a2b15822a6452d8a45067a2f8c6c9d2e5271519ee4bd87270db24984439883d05962bd46a595bb146e28d48dc8533067a58a433d8b972bae15026a5ca1b14222874299957095eb2a4c54f853327890c0e1818d930e4e1b1c57a93051a96) (ReplayFast.packedGroup 6 0x62e16583a725ae54b42a8818b1cf25c22366c5ad08a6187c5ad84c71689154639289cd06025dd48b1418b834e1c9496b81851d1a5edca14818a8a4b57ac3648873107a1b342a885248317062c2fa46cda74e2e5c8c38b068aa316b4a8481971872593c6d04525a4b6203c6cd85ad26b62994531852b239e3e94510418b889a1c9487083c50a4a12d4879812d0d02062c01644ef8e4a0c2616582c306120c3c8fd86cd23cd114e2d695eb248e2f921d3c0f72cc106c63638731230e05165d984cf09aa2f32094c0450e4a44c409483a72d8654b4165830909de057473c813c8253011439291310b5a0c0c0d382cb22ba114c094830f1e2a39fc74f85512a1215bc785412982521c9489896c32a5a2a14179815b0596457433c90e10d8e0b0c78484ba82530114392913108a61b1c18181850aa25bec127808b00ee5b0ca9685ad034e0b2c8ae868121c20c24161810909de051409489e70316075c38c81b11d160e0ca848eaf1cea3aa45978e188e33436438c86cf10e6203c92d8f5915fe2c0458591cf15f91c6636386cf10e60b0c86c867925f6203c3d285ad049a2f8430f82028aa319541ff860e89df1c9489896c30a12588474644538e4a44c4b61952d08a62a14179815b2895114e39290e10596457433c82cb0d8e050c18482c32ef212ea21acafd161e2bfa1d3c15f1c720bca181d2d7008a0b2c22c873f1e4e130c2298303086a1b3c439883d1eb20e9ca6993a7160d0c0e38c85512a220c0a229c08d262a0bbca2d4435808a1cfc2618adf0d9221cc41e8f2708b24b5c16586c7074e2e5c300864b21220b0c784862306620574a058b1b29350e9e39f872721c244c479384590d8e192496b82cb2a5a18041d382c31e1205746d58cda86ef050c10886150c2210c4ac44291805651e211cc6c704720dda0d9ca9118ba328a0a8ca03282605420d8c6c7167e5bd2022c6c70b5a1c940d881c5189e4aa4135818505c20b8c02281b30d761c1c7ef85f4836709ac3928e072aee05ec9674045808a0a448e641b18e4a1b1c2d681b1038a313ca11826b18960614bce8e73086a0b0a0d8c725195e09ac66681c5030a063416787fd08a616b4354926105464edc4398871084620f43da87bf274e28645cb8c4109de09d4a8794af2a4a43542dd829d053606cc0d88039019e1654317885f24061cbca0f89591e86253a3feccaf04d61c940c282cf038a063466685ad05964bbc8f2922f2d2e01dc0418d2f0876093462a8c6710e61ff2697d45b1cbe566a3fed2e1186e5ebc3fe4c67907a1ed49d38c6729fe2e5a62ad09b09863152666c5ad195e09ac39281c5030a0b3c6668d2f0c460a8c229c453145534be165943f03520224be24ccda8461b8416592ef04d61c94a0091e50cfe19f4767922f0c7200aca1f81e5010618ec74383a707ad2c465888d80995f16b46274c59a30e2bf262ac6a90b5a4144a069566989f069c0e24c398c3e2b22619cc592f4a134472b8c2697c7187c62a4217866216da109d26110fa1f5c9db856f05f5021e1e680a508fa4d5c94f90d902ba084c20480872de61424aa942138ca2554cbae420b88b21c8c370863510da197c098820b21f504be96f84590e460f345ee912d0812012404382170426197c7a98e87025e14225f0cad1161e2b4a54ac61f230e2a525eec3cd29e219fc33e851f0a4a4e640ae863b0a125d74bb94bc58c6e22e471f4bc18d361e747a896871703066c7df4b55a7362d549924b5788ee2d269cc90d90c465bfa58dc42f226d2c466e892ff1b4d2c3e19c8ccc955f1b6436e8aae95eb47a4a6a883a95bf2e04b4d943c95ab1c5c9484ac38db2332a118c3b90461163e571858f25292ae62d08ef2956b187419e899a94f744fc53d499b8d32266c332866325692ac605d8d2095471a4429047a989a21ea254ad62d2d5a4a3a542c0ab0486336a52ccd6f0c422d5a523d76d17852916657917319451ea630e87a8947710ccbb747a98f520cdc61c4a2b97d22f5497f8bc8940f0cdc69749e9a8e65ae24eec9e913ea0cd44ee49d7afba275a4d3c61f0c3a2b3a4d1d3af0cc619bc8b349718b5a521238cc7191ba5231e36f8d4887a3169c1e848b98e4a3bea23cc4792e7922d6370970e90334894a2243df89c20f7a1dfc0bd077d1cee18a94428d1718fc74644658d7a4a0a207c69f1fdd0fd6985931687d3131c39d43cf8286035cbce43bb8d7a529a0e2c1c5079e0b7c98a832d038a0f3c979934109b2188c92b871b05be206423283e907ea0eecb868e8c87772cdc1dd955511710eee4638b97116a0eea1fac40f065a2cdc65d8d652b3e45b426a8a0687d30b2c90a8e8d257e00821e7c32d038a1c6c36383cf04d6254468e818505c60b846de8e071fbe1aec2fa43cf88ca0cb40e283e90d1618dc1fa840f0c7a4b5c59b86c72aba0b0c8a78d55079e2e048b6468b838a0fa431b832d08ca2cdc31e91472d02269c1fac6370c7a4b5c31f92151b7a3a349b38707258e11f4a6f84c087d3119419681c50d1625c44d192d70d8e1af4aae94a7058614d48a783e9079f0fd41e78a15273e28621facb372aa90fa62078b37172e0fd46aa908b147228ec51a83e9146d269e65d8d6522d9268e19686c7038a11943458971081e4b5c59b955d0586453c6aa898f934e567a4b8c1c50e3658da41bd4f7294d1a2e19681c50d8e))) (q (ReplayFast.packedGroup 6 0x5004346855b12aa01821e5c2410df60cacb3b852d06622e745e383cb0dc609045e3832b173a14b419886fb2cee0f2c69286c7058e0b3435285ad0dee11d488385a515d60c1432c80470aa2513434994a287971b3c439883d212221ec41583cb133618742ea8ceb1ae227b46c281652d1114b637d93c6865709042d68bc7166e1bec69e8d490b5a25ac36d85af0a6214b4a848a0508ee0cac4f785472a4d16be4cd85af2b3d35266a4958f159d35268c39555143525ae5cb955512d534f65e382410b5a2cdc37d85ed1a7a0cc42dd880910f235249d585e10d9d352637d91769a7b12ac2618d2fa7564b7237dc5ed0df53496022803a99b73cec22e805e978f11d479d8cda95bf2b7cb364a8f80de01d420443cb978e5a54547424184820f2c00f8cdb8bda453c03043cb87961b0c2d096c3290e1b8435286c708ea169434b85a3050203f42549311038a336c684c2cd0ab5336e36186a510da1ce48d9914f2d610f2e2d096c3290e0f2c23a86a51e76168a120c86d0dc21a9423a8cdb267603f407a863510da09042d096c3290e00b419294a299b717b42d680dd0d4a1b842d084750952504c50186c105061a5a666c1a70be205ec3a897a71bfa069c5ef80808bbb12cc2ee4a5999e629624a7c94f035132be32d840c98cf0bac0014c5d8142027c1744b5590e621c492d90c316a93156b978a709883094c8d14c33a4764f82612c69b0d3a2a7a302c7670c09307e03180c90b192fa60508e6e8a1b496c286459f8b3e06842e24be58d421b7c38a90e297c34d4c0584bdd8c4a186c60f466d88fa19b25e6d24f19b519b6351859b0cd92f0619892fc976716f49334b53974e05944cf435baeba10321a4c34906b65cca1d3c2cd2e4a023422c83a713b22d4a5adc69b2cf12d161989328967f4e5467c833107720e42597c19b1e812c6e36c8b0a95bf065c0ca8acc9573190c6844a9d952a2a742958aa6952b14a4b3d4a91832e5362542c535097d28868ca867112fd2866ace8ad892f32e5c0cb896a892316b4a84852f092206544bc4491a5aa065c2484a1588ea1694b124a05aade56540ca8ad292f3066c51b496b972e066c51341fb80163f040fd8fd290c321844b5819712f106c626e8a050361281e07e961f0951281607e835509510d461a8808b2651267636d89c6932b0ce45de4987899a4e1a4c1c69b0a6635e21acc4792e0e0d6407e84aa92db187c4b645b385960e9a043c2cd010e2f721bbc3770b6525b60cd8bf28b4f169c882466d879a22d21bbc66d06ee210a45dc5ad1a4a0cf45034861833625b22f0d46509aa579a154d34105be45c41548c250bc257c239bc6c717a61cdca8f43c7878e06223b8c61f2ab11c4e5f4852f17a9195e2d695608b63197420445a38dc22ae227ac1e507e911ee064840c86ef2054a59421f81f20b3427a920b22260d54348847b06ee087a2adc0891b311546ba1944d055513be347868121f5114e00c802506ca340a21ac7170c6e4a4477c870b02be5d72039c0732ad906c6b42933081bb0374022803b0b5a06c404682cd0dc2193432d8657287e46c4aad94230352050c07b87128363011401d86e101ba16b40d8808d059a46c4109c94f24fd06c6098865921c5037606e845d08ae018c8a780dd0c9a011401d85ad0d8e115c2fa85a1273206c431b88bb1e7a283a0d8d08301ba115c2d6824d08b213bc439880f0aa23e9421a40dd8d8e011401d80dd25be1c8c0d884530b4221b431a8649048207a432f858b003a009c43084af0b4506c6b4b80dd8d8e011410982c50076265427788730dc216b40d887710abe39642d0886d0ab61a94ad0847515c21b040c3944513ce192407a80dd0de604f22adc5ad049a261c02282eb0d8e13fc2ad97d9212d157e36384538b5a17d20d8c5ad034e1b1c0228213058a00ec4ca81b1133a114a0d8ce570361114e02282eb09de21cc2af9049212e395c1d5855b0b62423a109c5ad04260934022803b132a0bac36382bf034e1dc422984d12a1233d48244771879a3a9a229c045007626542d681a70d8e0afc109824d05d613bc439880f229e15442ad8a952fb22f8450a81972091084eb2280450076265417586c70b5a0afc0d385ed140a114c30f97d913061dc4824909504265422502c6c7008a0afc01d899505d626742af84eb212d26761d7912c932b1c5c94891c9243e2f7a4c3c4d709a228144ce95bb130d157e84180450b5a5f646fc959f230e157a4acc04306c9253e045946890bf022ca3347fd816a391a397c3cd21ed1c661e5802c8e270b3491981428d9b190c38984af1a11157e5c88529171d156e5e08551a6de461c292d5392c9e2f321fad6c907e904a62ad8d9081f753148be40a7aabe0172022c0fb014e011472b914f059604a496b952d00b904a607e966081f7231c053c1290e36011436f82cb0dee1b1c366830f0586154405382e305c21c6407d9757010a050c078852481f7157c07d47198e3644cc76e8fb301f703ec9f446cd8252154413794112ead1546094871b05960c2c0c5864f0e1914964ca917c89df498436786cb0d5a30ca184c29122b104a60228129011a512c13593151dd24c8a094c12906071c94898418b8d0651d2094c0450d8e1c94094830925ae54b416583a723e904a60228725060604a416586c70b5a13bc3668525096a062c78784eb0be9) (q (ReplayFast.packedGroup 6 0x494483441e1819241ac05980a10c16040403e903703d607cc03f410187c20fc489e831f20c9036e838902300aa0d3c064906b01b6213440187ff03c2209c316810083c30d3c907837481b7408c03380c920d60d3c1df40c38c4e41bc064906b082a030c3a587df0891030e83781e1018641a4192809d018e4174811822b044a41c482d913d0c160f8488f807d279a40dc7e580db02f65e8a061c0c920d6105406188010e860f04063905c87830324835822b20e203047cb8e310781030e1a780c920d602cc22183e71f2e030c7d6905c83c30784313c0c11f2d11261a780c920d602cc22441e1819241ac8378415069e02cc0338ff900a2055c0f043c18fea41920f0c7f303c21ffc280844307c20f9c1e045d380a23fe21a7c0c920d60d3c83680c720ba0e24833838b20ca1fd4838822b082e408c2ba80c11f2e019c0598ff900a2043c0a48de2878343d4834434f87820e0c064906b01460d3c3fa85d920ca12bc8e18ff920de031c06090691f5e3e6c028905d1f2e408c30987410fb2209c0aa8865020208942fb86f91bee416a1a7c38320e2174c837862720ca3fe40288157019241ac20b80b3018e030482e8f97204608ac0339219069d189e2e9906f019241ac20b80b3018e030482e8f9720460fc4309856f2489174e25783c18706032483580b320ce031c060805508260e1482e8f9720464194033834f0e860a7c838822b0e6d0a7e063905d00aa03248358413204603047cb8067069e1d047f290630e961f7c3ec879b0e86010c05986270ba641bc14f906907821404881941c853f031c82e902301823e5c0338fe520c602cc75e8ec1053e416c1128737892249d22e9c0c720ba03047cb8043019241ac811834f0e821e6c313874b0fbe104c059856f088d0a7e305829f1ee6174c9b34627819241ac05183e107ce41a418f913d07b20d8c82d85f70b86484c81b434f8086184c1f083e720d20c7c1a7836109463f2a309c07d279a40dc7e5811922410d3e1a790c50b8640da292c7f520cd12460a48ff8869f0d8c6f583e1279a3f2a181c7150d6a5434732870c828b0d3cbe783031f6a189c0a28613092214942978cac828b0c0c7da80a51aa605140f98b85079a04b4a4385f508ae0d442048e871b0a02140f3874c8a4b330c248c1451b221aa4aa08524860717ac2f784910c4e05141818d570e6e14946a6942a94a3553ca15434f94a20d3c2f78d90869f0d3c18181450dd2124429291e9108a355c6a58626869f0d3c2928737028a3d643e88303028a355c313931317cd2946313834f060605146ab819304a62dd436586692b961cc63dc87138f2e0752181c303153a5f3c37181452712592c8c3961686072a7436397cf059605140f983030e26294439294f1034e124474f85ed056a1cc427f8eac892305140f984912a1214bc2a347138e4a2a7402297cf0dc60b2c9ce85248607189c52897cf153a0b2c392818b21c233941818b451ab25f54b4a87129ab30b7c54a4b45953a011429243038e4a4384be7830314a22a745a4926110e621c442a90c3168a2e5c6aa97c8968b1ba4aaa852494a32944be74a9d85965f3c37191d51b212a5674a855d1d191cde653852f1979189e533852f14c5184e654852f197d0c1e8ec8306845b0234994812d079a1b8c9cc943f0c261a44349867d0d0a078c9ec822d0c4e0882292cd59194905166a98d711b22365c6b28d79011a27f416692ef028a14940c691b102622a543718736952b1ba454e45258dd24eac5a2964e828b1ba40a285252aaa2a520a2c2cd13fa4bbc04686e3028a06348d881310e6f16c41e2c3c52c5e3ca20a2c6e92756549439b8144968b1b3c8698b449b2f35c46cb8d90953b1494aaa8a9c9b2f35946bc86e9069e34beaaa8a66968b1ba42dd8b451a5d1cde23e87369af335e44fe8cba9af314bc6bc4d91995614bc6604d85ae165c5c0164d7d85ca02c2242c5e9010104b6096848527b135e64fe8ca49aa75c646a98c9489eb0b341108219011213d26bad1b1246a4c8a6b8c6a10e3a35c46ba93ff0dc65f3a6bad4f126dd35c61668d6595fa14bc5804d558dd25dc49c24d4d908a352e129879903a935261719536845b33e4116851e93fb17bc4fe4c69a972460224fc815093d2d96165937123ca48ba5aec6d92af925e64bc92a515bd22362a08b96902f039ca278816883717bc15343ef8d661abc63443ed8a362d720ecc03101a201a402a842104564a2493a87750e86049c03d850107c20f5a0c7c74707da0fbc20d806d016a22349448169031e0764b0d90ce83f707ec75b42ef9c7a0bba398c1451c16461c3984abf814622e41eb4a2994522afca3595a315b92afe55f946b16c9275636f918500be028c064918f13a9178636385e117a534f6375953f22d933ae35882992dc620e25e3c27505a2592257ac1b52b82094c7224aeb8a5e039c264919b09371ed4407849a93df189430b8af489370a2433a849a93db17bc7da496b95c6278a4aac6cb24c21aac6a749258e4a12d237dc17321da0734ae9468d828604fc06b8dd48caf54240b285af8cae5ba45d38193162d169649280608ab71c840c24551875e34622a3cb412a522f3a120c2411a4a1b0c8a7832a8a5b013c02488828797178c32c944d008d0cae5e385ad0a5a0cac0e2804f052217b41b1432b86561bec1e582cd0d4a) (ReplayFast.packedGroup 6 0xc401983a1095e41bc7fc814f019e1d8c3a1875b1c6201ec076906507c2121c0218dfa82ab0fc41c280b282a31d14901814f809a3f2c019807c8233053c0269107009a04640248401063e17c41b3414f800a100494082cd075646740a884df213104561d5831f009a3f2c0198115095e41bc7fc815727ae1d8c3a180431c5a408c27093db2799045608a906b07fa01da08ac11509c238b208cd107233904568ce8f97022a0c7c833841300860d841f0804d1f9600cc8118ff9279a05240aa8740822b0c7c833804d1f960e0c1c4906d00864d0c71684e106c23e5c81183e1279a08547fc41018706001479840eb9ff205240268fcb019e014405a803100da00cc0028ebb1d7e42a46f88763240644542b287430eb61df49e680ed01d60f841f5848720ca010c1d483612e620c44837818f0e65023e0808745240601347e590a91ff101de21280051d7a3b041d991d708ce41bc0478f97007a01da04cc09920d904060268fcb07c20ffc9e68f9681ff01347e587730c51036e019823f0496417414a906281870c7c02183a927a502660268fcb028e3984835804d0986047c7fc8fcb01a200cc09290651bce389c3ac408f8aca408c0268fcb0066053405a816b0efa480c9eb8ff880fb49e47fc404d809a3e5c08081391d7a3b0487d4077a802023a026d02301b641ac080809920ca030c002807d20da01dc2b280330b1a1bcc09f804d20ce0e242098ff901f3052473e81550ef10136026839901fe03e402e40db8202026483280c3000a01f42b28033075204947fc80f9204639f43be920301fe036a04cc099018702d4811409982021594002809920da1fa40c1811520d6419c1c18413018502667fc8101006a00cc08c87e70e8e026403d906707c20fac83490f50a0205b4806814f054905b6a6f81011d7a04d48b7411982021594019877f1cfa408a04cc313070e00d42b2803324c60dc4928906b013210848349071204639f4721877b0e86195403d905d07c207dc7bb905a820304641da8100824f1e543c54119824e419408c906d20d604041c1803320460e648338ff9082605240aa87ff1c5d05568e891f906e2004c9184127a0463fe40a4906b023241b40198e190ef61d0c7188f970266540c8064119820213ac00291ee82030014080811582323b5a081c2752f124b8a080c101256e41b44f080052c0103fe02680d72c0203fa080c033020241ac08a906d02aa040c09380f913b5049e080906b022a049c8364103800a0e2c081906482ab001423a911327f65102093c5752045045626e84e1000a3b5a081c04d00bd04063f48e99000a03e49fd40db911e4032019c033204503569548308816702e4929807a80ff1db408a4033821200147fc810b23de3f2a00ac3f10f950016313800520de408c0a680c920d615bc20a834f0166019c06a844310021ffc40287430efe05b40b5807b021200040198155206e005482e825100fd0356064906b07e2419406a80c920d6028c1f083e726c641a206ac501204603047cb80c920d600148378415069e02cc2b7814d1ff2030c832853f10521f849018781215205ac7e5810f00fa41b2061c3f12ce238c203ec3ad023246a2002c0c3000a4194064906b0166030406a8f972046419c257906d1ff215d403e87470efe39f2061d02301aa419c25780c320d90356002906501823e5c01a80c920d60fc443387e30e860402002c0c920d6001420b84130a4a41c2002c00520da12bc7fc80db20ce0d3c05980c7075a41748118149001e08ac14f9070800b035426180050d121a541a780c920d60274063804320ba408c2ba84bd063a0e64b999761231e171c37c87090c6641c206ad02320c60d3c059814b018e4174081822901aa41b425790671ff2003c06dc1091c590356063905d05ee08a40a580c11f2e0d3c064906b0aea030c03389f3126a0164453407d819238c4835400581823e5c064906b000a41941f8807d20da408c2ba834f016638c43a3874b0efe1f7c22180991c32030e0878ff8800b001483380c301463af4760831d07321772002c0c11f2e408c03e906d0186032483580db20ca00141f083e720d20c7c0c083ed0a0240340a381d9024e03547fc41d98eee1f7c7174005819241ac209902300fa41b41a78e55100620049078743000a04060608f97016601ea06dd02301823e5c064906b07e21ec472a407d8186036c83380c11f2e01f483280c920d60fc481180c720ba0d3c0809071290220043a1861282030154064906b08260fc40ec9063069e02cc080941d0aca07860f0844283b3408c063905d00ce0d3c064906b016608a40a592a68203032483583f1082601541a785010202403428d8dd920d1040601a80c920d60fc481180c720ba217411482ef20c501f681180c720ba03047cb8067019241ac06d90670826015406180b30146010c1d6807d07c20f9c834831f03020fb41b08501201a128c0a38fcb241a07643ba907125120404bad407d818e41740608f97019241ac06d906708260d3c05981eb206e494c03e41eb81860d3c75e8ec1075a010c25884ad06420abc34b85c11c8237acb2e8c1c83c3200c907886681b712bc061c0c3019241ac837856f2045030e83780c320ce03047cb902300ce0154064906b069e0efc06d80c920d610541a780c720ba089482d844910062004907874303c2)))) (q (q (ReplayFast.packedGroup 6 0x2e5a059c477025a2d5c79d850a8133116c8b5408f88b2192a03ec1b5000901ee09683cd081233e45f8808b0a16279c0f381c080ef11ac22a404d8f5e181201ec32d031a4a1a01cc2df262900ce34f8326806326244cf819312ed00a63379640802b1c6c870855d0252340c165818b226e2a54aaf89de80275f341dd40118d560fba002c0052045001e21b87092ee900160268fcb006600140a6800720d602f42b7816b0efa480c03e4007800e0ecc8c49065000a0054834804d1f9646147cb83eb02a24f32003d18920ca41b4008801520d246248328005009a3f2c24a831500660e0c1ce841f20cd0016014801520d2001420c9067082241ac026839d000e4194008c04d1f9641b424a801520d200cc7fc811f019e4dac03d8f96800f047c0924005805200140038013011e3e5a003c005002a41a401e8030800b001c838807720c600e42e980990452417432d804d1f9641bc0039071000a01dc83180390ba602641178d5b02ba40340688ff9029600a4836803320d6004c2ba8db51f2e03e4832801120cd00e605e80bb00710266003907100ee418c014906d02960054834806d0fe61de401982951c3200e682e865520d5001e003906500723e5c8c480128073001c832807720c608dc014906d20de01340028ebd1d8200448338055007241ac214888708060ea4166858308cd00e60a5801520d201b40198de480230e6456d4007805241b400a9069009a3f2c0198331092a0044003805520ce01ec7cb803d00720f8c83584ab073a24ea01cc01520d20c540268fcb007200cc1a087dd0ebe03b203dc3eb1c65004600a906900da01dc831814b046e01347e58011007a3e5c05a83eb1e8e49d201ec38323090046014906d00ee418c00880bd016a01ec8354011802a41a4036814b046e0c540268fcb092a00e4019921124ea3b943ae87db243a1de41a083e107d63e5c01e8bd703e60a546f3905d002249940df905a80ef01347e5802920da0264832849520de00548348033000a01dc8388e3d1cbe3e5c03883eb1c6603448064077809a0264837815f000a01dc214922d01664a6473140b3802a41a482d85fd20ca01347e580051d7a3b0482e83b50e5640dc0ba92130e921e8c7cb809b02a60f8405c84668133462403bc0131f2e00a4836906b0aea02f4837801520d201347e5808f0166419c03b906507c602640614077875e01da061c3e323f902ce002806f1cbe41c40af801520d210cc05980b1245a088c11e905b20ba5bbc403873b0f924194317831d07323922047c04d07062b6a014d06f0052023c03bc01300ed02ce00a80051c7a057c916931a811f41bc014801520d212bc833841900aa01b40268fcb000a10a42c0846707c2124432d864d20ba41c405d822b24ea1d0c9e68077a30a3e5a018c0eb1f2d00a62579067002a41a40268fcb0706494407f8ff8802b00547cb9023002600a40478076802b02cc1ff906b204600c4837856f082a02f41f0801504bd00c60189067095e00a2018d023020240340a3806901b6030c05983ff20d60f84018906500ea00149ca8115044602c40af9063046e08bc83881198c161e1a08ac38508260154b3e410181b6030c05983ff20d600c483283850826408c05e8075006600140ae80b104463fe40a4800e81b702cc1ff906b006241941c28413204602f41f0906f0ade0782061c0b307fe41ac81180bd006610bc06140b3816641ac811803120ca00a40268fcb01b612bc8338ff908260e1472980ffa22e42a206dd023016641ac05e8033018741bc0a6856f02d600543bc40b9a8022f5a059c077005100560189065005247448fc8867002a419a049c38508264f543b587eb1ca500c60148119022a3e5a014c03120ca408c0268fcb20da00a480680d10066379c3ae80fe806300c408c8f96805300a4835906d00623e5c049906f085e146c9b29065009a3f2c24a80391ff2408c2ba94b081331f6c4018e54812700a4835906d006615ac811814d017a05ac3c087df01264194080884c812702f42b58033029a05ac3c087df07162132014c0990a3a00c47cb80292ece00148f5809900623e5c014906f07fe109483680752d92408c0a6809307b217dc111803d17ae00b40f981e302e250fc82d81dd2d82036a049c56d009a3f2c0198311063e0c948329067092a0e1c049409980623e5c014906f07fe1094836804d1f9600cc9b290f507ae41948338311204612541c3841e80530ffc28d815d07da00a48be4031a0da01347e580330062408c05a80b3002641bc2128099201a146c8749065092a3fe40678d211c6615941f091f70d7a544a04cd023009a3f2c009906d01a2051c07f875d1ca20264832877b21d2477429340b3809a3f2c018906d0066001475e80b5029a15b4723801302d60f84061877d20ca483c9359067073a10b487a8467276a27ea03dcdef1f2d0056257814f20dd004e83580b9009a3f2c018803300f641b405990650716125471880150e8a004c91440b3816601ec026800500860e6408f805c816701ec836906b009a3f2c01890670712104c05983e720d20c7c8118413009a3f2c018838901660f9c83483e1017200cc2ba8e2f100a1dfc0b59359029a40341f6906e80f741ac05c804d1f9600c40b6906702aa419408a902320d23fe41f390a91da201ea0aac41302a905b605c804d1f96) (q (ReplayFast.packedGroup 6 0x51ec4df852b0a763a044e3439986b21ad41cc89c70782271477c85ef059e270c4b7881d17ca26dc1f6897c87e30b342a0439987820e644e243c18bd60d621d9c82b0a6a3a121ccc3b3137e14a41ac85ef0732270a1d9c5c706b217cc94e439986b22f944be952f13250d661ac811f138600f40404359823e17c44e1411f939200f44e589932b7625f49308873101e1ed408f83990dd20d644de83a906620ce49ca845713710ea6b66944686b3272408f83990c2e271c370803d1396264c2d695bb12fa0234166926110e2430c4528e57223a02cc4dc8181137e13449cd912b0c4610eca1f9403081a48046f58358873327241e08992823f27244c989bb0c3a0f0201ec9c9132600f44e183b3023d06cea08970d1af9047e8c3961112fa48e44dd403d9392264c01e811f065a063443a91392655047e43a86cb0d9e1aac26189c50bfe17a44de84cb137100f64e48993023e00f40a889a504ea1ab435e8399137a06cc364938f10e60634b5189fd101e00ec33689392c3a26fa1ccd737075100f608f89a5132600f44e4411f9392264c08f89bf28f606041cc89bb065a14c40c683f112fa18844d193e301c6130c8c881b287e31a8c166871729e10e661cc83f112f90e6608f89bf1ec6271c4ce85571e5651ec4e48699114a186c3c5814506ae0ea4b17813305ca0d6a08fc7d30d7a272434c88a50dba054417281810a52047c1f8897d0f16186c4e3839903ce26da1f8c6df28a1047e4e485e5138a1aac3658873101e05440c085290e2e1b7436f86991376047c4be81512ab626f40d985f127e20cd44dc43ef8b2229240cb92e887db29445f343eb89ca30ca1f3c197051a257c24f87ba87bf0ecc4c943c1aaaa25ba1dfc5ef190d0ece0cb896e875b18742988f64875720f40cb938c87530d5c25584dd27910e8696092e285831a6c160439d8d5a580a14ac14b05290e669578bc486eb1b8c63442d78b42169a02dc68500b502b605682d686e314ac7494367a26a26621b0c50302890d3e36d873486830d4ca52432789965fa2190c69b221d0c4e2cd8f2c86231a1438242c18c2e0b0202dc67d00b50c26166894885af02bc16b4307813a54b2152d5370d150a7e34c8d3c84bf0544643423f841617d2117c617132108966e78c56842b203c92d807683ef0b9c79441e79df2458421a41dda882328a0e0c145235906c623a81b0837f166caff93e707ae02bc05180ad1799063eb55948a83074dac0318d1908f506060b881810be633020c0c1810bda05c20c0cb9102e206045809187031d060665e86ab172205c40c185f1030232ea0c1c6cb10e61ed441e8b9102e20a1c3398183031f17c465d418382e216dc9f983312a7632520b8ca67030606fc65e818f030633040b89703037e32f435586c910e6203c0e08ca301e624645c880812e1a504417280b103ba5d44a6794d7138107760b88ca3190a24641988335192a5d748b541c1972207044fe80f283873f6c3698fe68383414c580417181e624640c18cc102e206345d9816a82e305c45ce8183010203ca0b8c1831982299c0b881bf197a03cc58081c104a648fc63941c18d561b243898878837f1794079418f837e2e420b8c1711982060e2f780f282e3321426b914f138103ce48c8cbb030605c4660818f038227040ee84c32e0603cc352801d004e09fcb269439219a0f7c95081c3147656120eeccbb1722060c0b88cc103ba038c8c39201160107760c095b28383060c65d8b9102e233048c38b01038248e466141c194ce321465d8b9102e2330426b86cf10e6203c0ee883d032e5224a4b80e30ce628cc2db4171830605c40e041dd9946051419c898682e31c845c88cbb14ce1d4c2f58197138232f40b8883d1eb24e84b678b0101ce0cc40f38ca282e332ec5c88a67032e1e4c0ea824f103a32ec0b88b9114ce065c15b872103ba069c0f5cea126650776164808d060d07062f58c8519762e446398a670382330c0f08be51601070665e81c12c7e07720f3c0e321ca12a20f0c19704a63d644d941dd8b22598c4af41c18db21a846518145067214ec3b88cbf16021b8438e90e28307299c5c881831802321465d81d91929060e0ee81c11982321465d8c95066e2e4453381970306456c15b87530986270440b930d1945060e64a861d066e330c0cb85bb10121b6434d8c730f1e33f4371818283bb07046608c851976325419b861d17221b7c0ee82ad18e6299c0c1c1970b7621143cc81d504a6060a0eecc85197632545c88c0114ce076619b861d032e4ee452441c1992a2e4465d861d1a5d06fe0df8cc1180206d415f803b250e00140cb881b197506fe6608c01037e3c4c58041bf998230040da86ad24da4924a87418f9722321434d85ad18021ab469280dd192a4ecc365861d06ba0cdc071887519464fd44cd8f21197a33f452286c10b425484a098a03050505c653380dd198217ac0b88cbc83074ffc5804181832e299a0bac7b5149105c660081b517225b740cb96c503a105b616389b482d744041964155a65211dc8b9813327b1054e3128997263a52aa0a8c5ef1749053e93b8cd2824b16742e2411f8c421e2a08ad79b0c710406351859881ff2b1c5168a130336294a07cd52715822d9c0c98bee8063218401840ed88f225d2075cbd70d19036e9b5868c81a3059c8b496e0818711ac5aa40b9aace) (ReplayFast.packedGroup 6 0xafc6678fb1152e01f461a4141805604062d481e5038d035626e80230dbe1b8472b86e3288256f400189cd0d0611d445e8e892701008e23a804902820404011914f01aa395c26e9441068a05f437183dd000622f437186df0d8a462c1ca82af097a10cc0af83930ac65aec163417d80461a940b680d528821b1423a947c81ab008c8a787ae8047453c0be8023250a0d1a011c0230202050436296ae80471a9402481df0d8a03540a0847502fa05b494a8023036249ec18641df81aa137472b80490d8a0b3423a86ed0dbe1b8c95e84a52b7a000c68e82dd05b62f84b1c417d86f6035606a82cd08ea12a49b5817c81ab03f406a416d83be0b3484c810188ea137cad4816d06960d4c08085e722f657c2080c16d2b52137c0a0847502020d020b6c4df2b524ffc0b6808d277d05b636284751eda0e5caf8414182da050457181a513d905b60a08305288205b2182c1412b5105b60b686a50d1e1b14166827f0d260124182416d859a4a6c13f828108ea050425480fd06fa00b20a0c16d04fe0a041a4806f005a0c740a0816d04fe0a041a4806f005a1a3c4d08345063a1a4c02486c5059a1a94182d55b0bea0c141e54349809209fc16688830b8609fc02482cd110606a40b6c27f00920b34296404f83524af2024c0490d26149423a8349009e09fc1408075005a0c941ea816d059a04fc10886110dc2556c36284c10e0627b41484525809e0124140827f069201d40168325287206c406ac2cd01a90d2602486930c1e1b8416686a506090c4e03a8718809f03f4684804e838f1844acc8614837f3ca4110404f80920a0413f8693059a11d402792bd005a4f1c330831d0c2a078c712874d027a05b6140837922ad0506362847509be12f206ad36b27520172027c049050209fc349804f059a11d425481410cc2084430a404f809209fc1408071005a346c0d440498092071c26e80d50dc24a5423a84a9009e48041894049838e137c8a781bf15c21b1416684750d4a4af4024816d26d1012606a8475095201241668d98838f035488341bf81aa441c26e8f710dc24a54570859b0be9035636286e1252a03d42cd82cd08ea1a9406a92bd01fa4da20b6c281004e1b140b690f0834b0d24a0881bf038e4cf496381bf2e1a0b94a0885c3061206fc1a485c3065a0d240df81c70bde15d436f86a30b7a12044d0945d1b063704ad38331034a1c5c2f886bf2ea633046468d0b1d361a548ab853519561314556886f087e35aa0e3d411227e4d8c86b41bf8be246142c186bf2e1a15d40d9834905ca17940e38579034a43f40df85251dc217c436f86a30f5e5164b6f811726111496a088717059a3ca42cf80830a4906fe2cd91b515aa08240df45838aea1c5c1728579034a17142c1869122ae1c2432f94112e1a471a2c1c5c50d260b942f282b1038f071c7a78a8a8b034b1cbce45798aea03240d941a58e2e17942f89411070200ac00f96510b3a17140d282cd0dbe4e721a4c575036602142ba82e52e1a5d740d994110d4645ac2de834926720ef48e38ad48aeb597c49492b1122a15d42bc85e50bde44d40a289330be21604b81892312225524367861b10e608544664581a26a0514499965f0dbe2f4cacf945111e915e62f7892e8aeb24ccb2f85ef0bca0d84491892f12522434355971e8ad71bac3de828d14de064c584453b8b222f8a293c6c12f511496967821c8a171d9c34645039b7a4502275cd932a0112c697293a289570d940248220893f133440b449188fa42f4a10447b8d661f94a9185d108d245fa23cc767120a088215dc5f3059647c415d824688b71d3c4ea44558bea18d450744499cbe0c2a221cdbd01621c3411e865e885b1b4c92043038c9e450411e8302883f09d4b2b82d126fe073467544198aa246a425544158672205a201c6eb111210063de960c87834e9c5cb43b384a605940ea914b24bd06f61ac86b7028f0f044e283b31376051c0de83590e3a0e644e586af0802130c1f681810db21a8420189bf0a721bf444a889b105615dc21d84151386192c4e383f11f4a25f220ac5ef06b1100e1d989bb138a06f41cc89cb0d5e1b641ac86e327fe264c4be869f0722270c23e866d138e186c5ee943b0a6a207c28f83b929f50e462c8896c837b10041f6835909be05120a3c9c5076626ec1f681810732272c45286230c4a271c0a381450a5226fc0969399079a06f428541478766051c419883d06b227141cc89cb0c4a271c2f789c30dc21c74350896f2856438c4be41479376188c1cc89cb138a18944e3840306b217cc4dc871d0802130c1f681810d4215dc2bc843b0882051c9cc94f1079a1a449c84147938a0d6431189bb0732272c31289c708021b4c20185ef138617cc4dc862d0c56130c1f68181114622844df81470eca26f20a3c33927e20e44b218813028e1fbc3ab836d2d05100e1f681810732272c29a85392e2226fa1d9c9c50802130c1f6818106b214c420a89b9087e17bc4e192d322a60ee442183b3080510562f98358880710041ac84df137a0fb40c08399139613a44dc93731d9226fa200c3590bd627142f789c30b22264c4b781970e3a0fb40c084010dd2051429491e9137e21148c887bd286d10061cc89cb0db20d643508a9117c6271c1f8897c87db0fac1ac4399873206041f6934713790fb61cc818106b217cc4dc81511386))) (q (ReplayFast.packedGroup 6 0x3c442d485410116279c09c80e0812f578c38a86b50d4201a40338739035a1834305914102be46cc9168517010a3dec7c584b3294650bc7c04095860a1c5435a81f10d4202540d6860b2a1a450406f91b2812b0c141a095e30df21a8404b809500ce01ac09a851b02ba037c1bc921b01f6531c7ba80d70bee181c0058fa71f1a1da48544135abc61c5435a86df0d42019c03594bf2a1a3c7c0ad82e9280e0b747cf82a11eea1a5c30380fb29e204d40058f8d02160e62182c7150dbe07c43508305061a0d1c0f887150d6a01a4036806b201e06b4121818900da01a4035900f03e21c5435a863703590d1e0f887150d6a01a4036806b068e403c77c81ac868f07c418283418e2a1b7c350830d826e1bda182c7150d6a1a84036806700d63e8c76a81ad060a52fc8a080df0c1222d2182c06700da01ac7d18ed50ea2009c2c042ed8ade060216ec06700d60ae47cf42db8bde2472126c24d03e351540f893fe843b52e4a5d917c83e301b4033806b0dc6396c0f88df5043a37fa0f8ce5b2b861b8c04682a92e8607c400180af07b50aa672d806d00d63b7c4298d7b1dcd093638f806d00ce01ac1268e5b244a37d476f91af1af6162a126c1f5049a23a4462806702a223c42f589210b221e44459424d89ca469c12690870a6a378417688cb0547241c47f89312c3222da126c8a30546232c0a8824c8547243c9da871f2cba2b8c09c81350b1a43a476a424d80ce01ac07387a712390876a5d837483eb07d449684e5057507d60fa8181125a1d4c489821d0576137c487421d80d201b40358eed1046207c10e82cb103a47545cb86df1dea23e4478946d0bce248210ec06d00d23bb44108811259a228a0fac92d05961c8435094f083b701740a241c785961c6c4d441c182ca464a007c11100ba070430e81bf0222003c0e38b25066e4fd41208b58838f070400785ad049a14c43d441c1837e037457d805d022306040e092ff001e16b412681c106720fa433884c70d9e21cc41e85b7022221f43eb887b1056051406888710f7e11ac33a80dd037e2bec5fd81c703ea076c64f41f581ba349416882a3087a55fc29e96a12252188c29a824f26ea50fc0ee8946838f0ce41f48671098e1b3c439883d0b6e203c250803710e21efc236846f0cea199c06e829d171605d4a9a8191121638340ed81b9193e0c64abf41c1801e03740e08d1f1852134485f887318522ef40ba8a8c8383070400785ad049907060a287a88223051400780dd1a4a01143638ce1022207046718c0f19b218743cf86ad087e4fd43648cf710e61fe4b3383f28383037402292ff18d9044600780450d8e33840a280dd19ce0444651861d25cd003e0ed800f038e07042f681f483831874a71833d038232b20fac1c703ea003c0ed80dd162205140c0821d25fe30fa10ec61d05a23d6c97f8bd0838f07d4007861d03b606fc8a7805d28820dec0e396750662038c9fa8b6d15de262c5e38ad883eb003c30e8045037e07d402e944106f60cc49fa8b1883eb003c0ed804503ea343497f8cfa83eb01140fa86a9001e18742f68cf70b22011406e85ad174210e453b41f5828a003c30e8045067a4fd4bd085ed1a0d003e02280dd18da076c06e81bf0302003c8a7805d13022cec5729675159e038c5e3400f8302076c1c180dd037e05142f6800f186e3604a8588730f6a2f245248a98801f037457d8c9101ba2fecaf58d25098e5af4311943f1e9621c48618e690a7a14d443d882b26aa0b446a1887d0fae1efc43c880b01ba518c06896a102ca093c11581dd1ace251c4a291a1036a2634007829683bb0b3427a91e507e9076e0228d2501ba29ea0e3c0dd037e2cc45ac8cf327ea0cc419e81dc837f06fc8c38b9b0d521b2c43890c310e6215430f86d922da56ec0e381810a6214a412088e717162e3c5ca80b308ee150c5cb41c7828a06fc30f9187235a2e6a0dfd1870302071c367887310fa20f442a87d703b605142988529037e2e2c06e86bf05ca07d495781e683eb03745cb83c121220cc410e83b91dde42840fa862325660be210ec6a524462dac5c741bf837e2e1a0efc405081a022c18941db838e187cacf86dd171e06fc5c3861f037e06040e386cf2b3e1b6c5cb887d0fae21ec41581db0a6a15dc21d8ad5049e4ff20e3c18109aa264c263914f171906fe0228181230e13645cb86db037e1b3c4398fa5118e05120dfc4c309aa264c15a82a883631a9427f89e11e1d053e16d90a482670c74ac640719d4a0e0202ec2cd01aa453c0388475140e0174060813e80e3053c8a780d500e209b476b4071829e04cc166822101fa03d4038811f005a08740d88023241206fc38e80d521320a420dfc6a50a82556c1ba80028363312c392826b2e95053e06a82cd229e4dac0a14101859a50440df40d582020354b93411fa4fa0882080c2cd01aa44742f9811f28820d4c16692ef06aa0d148a780d509ba395c01184750d4a129c0d880f5173a038c0a7803b03be58bc080414f97da344c5048c5f1b962f1c6ee411fa8820d4c16692ef0be6453c01182c51cae071c08f81b1173a0504ade82eb16e6053c849411f859a53cc38b84dd038e453c01182c505d62dcc8149001212e043c08f41df83ca50fc2d48c0d1d065afa0e3d44106a60b3497780d51cae008c352803b03620794a1f863b02823a0cb5f8ffe82fb) (q (ReplayFast.packedGroup 6 0xa9a04ac027009221cc03486cb0d56248436792610046256c26585ed128101ae013804910e649840358931004e012443986cb0d5624842f48027009221cc03486cb0d56248404a86cf011605b4131893d098e24fa04ac08b004e012443986cb0d562484321887f00db009c02488730d9e134426586cb0d562484454914f194501ae013804910e61b2c355892124c2022c47082630bd2235c86088ce80d30124439802725c223fa024c8e5015e1e94045802700ce01ac02488cb272e24742cd80fb02d5012602480af011601a40c6806d123a0d5c49c406d815e012408c806987c2009c243925b0f6a20f4045806900da0a3414380e30ce619d43348095123a16dc86a83310dd205542898912809302bc3da808b12160384465813529fe012447f4135804e0634196891d0233065c45b40e18f4a022c013806700d64e5c08c891d031a166c0b540af81c204d409b81a1121602bc0c688e501160f343da883d050e247433982172145068648580af01160f348d8865b19f104de4fe8135826e04d4465818d0f4a00e4033806b03fe094c07d88b2826b27b4013832d0116224c05740e18ff21e9404580270d3201b4033806b07c203844878533026a068419688d90c42080c1fb879d049e10ec36c8ad512cd06863d2818d0232232a09ac3e10342063409a41a1804e0cb448e413591ca009c48787b527ee0a1c139891d004e022c36381a303420d6405792170be246dc040411980ce01acb7340e18ff20464487408b81c2009c01c82f5007601a403689271dea215c42d8875105a209493086cb0d9e424426183311d3204d4045895b1dda133c1d289ad115904d6036806b028a4422070c13501c227b44b1413581c2009c09a885710ea498436589670d5607b209ac0e1026a248448e8027028f1b1c242413580da01ac2cb946d0c06259c30d89fd11c1038648e802700720bd401d80d782a20692045c0270d9e130c9204039804e035c09a803903de051a01cc027035a00e406b8907008a022c93080e112d106b648380d7004e06b4022926109b224c20d6c135123900e609a8027120e06b406b8907004e49840f7803901c223e20f7c02701ae498409a890712ce038692b80e08073065c0cd802701ae498448388c3007222c209ac0d7026a009a0f6c5e5124106b602280d7028f240435686cb004d04d62f280e1aa16248206bc90710e6035c0708135189604de48e87a500ce01ac46593970c3e50c41024135923a243c013804510aa3bd449384d90e4a1fe425a867f0cfa04644988b491215046603680670c3a0fe2070c87310aa02bc48e8ef525f2249a057d25b00d201b405740d78d4621cc92d806900da035c39281510302046401c80e11261046647287a5004e1b1c033806b119622dc0c982050c36249c26c8fb481f7232c92d87b50f4a01a4036806700d6063410282870dd2186c3108675124e242c28995ff079a244a06bc0d70d46496c034806d12621c940a8818101c3144425a891281af1ed406b88cb11ca23fcae088b681af1c6c92d806900da231c24c80af921e3bb4489409592160d9c487408ba74e46ec77a40658d363442013c92d03ea0934483808b0d72009c03281f100da01ac0c088cb012a0b3c05790810e7240ac15582f7030e581c84440af8d72019c03582b9028e239445b816504a6064c8cf925e812b1ae4034806d015e405415c8095201502be036806b015e49a4a5b907b04a622da057c6b900da424c15c9031012b05940a3408b804e0194034806d00ce319c1758907126223fc1689017015e3eda013c1f1004e14d404588cb00ca0a8a045c1f1120e232c0c0808b0fa2025204bc1872c0d025638e88b704a6358c78388a28117019c3d288b726420b6a013c0950116025c01382a9015f04dc8d340978116009c04b86b70b8e0194033806b015e3e84175815b280e12ec8ab84e9238502be06b80af11fd035e1688906815f060416e806700d6241c0a381651f19025e0328930804f022c0f886a1244a009c10e851d0d6e2c32013c08b004e18340f88119244a1a842f98097280e02bc5f486b7103102be35093992436514a04bc0ab03d2007471540278c1a022c0f88119244a1c74324865f03d2009c0c38115239245f4b888fec811707c4045811903e2022c04b81ed03de02bc015926e812f022c0f8806900ce183404b8f8901c2035a04bc09700d2019c0708f7901f63e1c2b6818081f701a403386d31efd038621283ff018a17cc2334097811618340f8806900ce025c7c280d78e3a197c3249270812f022c30681f10e3a060403480670ade197c32492711ef1022e034806b1efa404c04b80d701c24044045818081c30ffc2128f1115461842045c06900d6022a06bc18100d201ac7be81f102ee022c808409780d201ac809806900d640240c0856f0c9a404204ac5eb1241022e2b7900880cb07c435086df0d6a1c5418295e3012a022ca5f950d1e3e025c03288690c6e49ba032c2e700c9025e30581ac80cb019405880c11ef9022e0459141012a07c418280971efa578c38a86b50dbe1a840328f172a6e035c07094912d56442a070cf05031e02141eb40d79efa1c547838766811702540f88305012e3df4af186b50dbe1a84032815f0116155caf2948f2216021469396aa81170c140f880950e12025c7be95e30e2a1a8403285570c22) (ReplayFast.packedGroup 6 0x1712186c30d0c6e472c38b815117be06944489206861b435c8e5965f02a217c41868939064a54cc56a430dacbe0c32192c3fd17d236240f4432185c2190473342d9807a21cc34c879d235a35120f7ce57189d05be2688ca2828f0b640b781ee81171b1c196403d811600f40a886cb0d5649841908147011600f436784c324c217b4a438e59068e278c19283490e7e12421a4c9ad290e57c439f90f4864b11fc19295f0868f1b84352847522ee503c2d18a1520f10c8601e86cf09861cfc1a48353011649841a3803d02a21b3c2618473048255441aa8d291aa20c84bf24355899635846d489712bdd0d4e045803d02a21b3c9308c870996135c6d18a0b22ee2b8ca1c84b902650d262f6834781161b2c3559261007a05440a3cdd72d2e1b2c35586cf24c2353cb6384cb230e369c0118b6c811700f40a886cf09861b2c35586a70cc619946b9947b2d36588c740854d268e392c15385852f0a135c70f89d71afe25fa01ec6c7007a0d1c045803d068e1b2c3559261069200f40a38346869317c46a74347868e008c36786cb0d5649841a484d106a617b45b681bf1bad0d4e64381bf16550d266e681bf16bd0d1e36786cb0d56498436396f50bda5eca01ec03d03020514b869411034a0b9436786cb0d56498436384c709a25f942f68dc72a3e255c1a38f292a362b545508a911b490d1e3638dc7037e2d0a1a0c2fd194900f636786c7030213548a7803c865b32b4267835886332be41a08b0906320cb21a0c339159216b4a758fab093e06f209ac4c5026a26ba196c4cb119a121c0a2818107d24bfc367956308d211ac57d887b160e2bfc415960b00f50c665648af90672233424389ab16164434354926115f652d4439845909722c1c40781bd00f625744c342fd98b22e32103c6e905fa0be4103814b0ff90a7e14f86630cde489a186ce3f04de028435e8637227e10d49278e7b294d009e0138e70860b009c70842f7804e4782174c0271e450b8e013831885bb009c6f142db804e15c2155c0271fc90aa60139482819b009c06642a3804e3c6a150c02726e9098e01393de849b009c9ae423f804e3f0a10ec0270e51085e01391fe8413009c8e24205804e4a9a101c0270e6507fe013875683f3009c94441f5804e49d20f8c027242107be0138754802f009c00b412f804e468205cc6d718fe0dcc640408f811e04bc2d686c714be2b7c0cb819503fe2ebc9a2823f1759023e09781f50b5a0a9c04781f117762e5c93086a910e602e41988adf03de09040d641ef90aa164c30b96b2811f04bc0fc81ef0b5a0a9c4aa887317762ebc5cb8bb7268a18940478bac83f316b4153895510e620f42eb81f1825e07be0cb8a5e825f16b4153812f03de07c4101412f83f2461c09786a50faa45ba0fcc12f03fe09040fc412f821216b4153820517762ebc4f486a9268a59945d68b9708b208249268bb1025e083e1e68c3b0e5d08262d682a717764984439883d13d22ebc36b80e324022b3430f85bb092e567a102c20524c221cc9d080e71901081608485ad054e34d44f180e72b65080e439895483ff008c56641f583ea157a0fcd1870c3e47ca0fac18d0e4616b40f8886d290e18d414881a7041e082c0f182090cbe5b5c6df91eb13f6152433f976683e31b0c08485ad054e07bc43992610d9e0cac4f141ef907a4e9c64541ed82a217d20d6ca8903470cdc4ca41a1866a28020bac61f1ead05a65899631169500a6014816917ca1c5435a865b04e25e6c8e480c7088500a60b48be50b5a17ac0148ba315a628142ac8d4d147100a60ba85910df202bc0b48be5140a068430f91e91086211440a87bd034606b408492b900525904216867504ea09e41468c471822293ca598791075a38cc90241ad83462f9450281750342187c8f488450f7a16b40d38169057a54048208c1104a6293a0d1c1a30986220415c86f9015e06840b4842d18e207844b984d3154d068e5f28a05034216b40d38169208e31c41298a6483432f940d081a3035a1b4c0f692b9130907b636986f917ca05a45898a050b5a069c0578415167a13c480c8165169506b637c8be503462814057838311020ae44c2841508322cf20d1c6f9015e130c44082b9130a134c2168b4a83432f9450f817500f22ba20bac5eb17b605a45f28d01169e0784555416d8c3e066c97494fe82d71e24945416982d20b8c8a0864f0ab505a60b5941102d105ae15d86d301460274b044169aeae4b5c2814071a8221b7c31880712e9d0556166804c826f0aec91b4135867219ac37283768233281420a40fb899a1052014c6e5005102be65c80af01f60a9c2f98cb681f717c420d8d3a81c34b5c71f40af815e320c07085f1196103865c78c93230e2bfc2f68cb3173a538c19e8ca0815f02bc5c78cb1230e48e457f40af8be2320a04ac0a101465b2a045c383010101e60da8175032e3d9a036c0e7093501ae6d98de903f24102034c0270292033c85491c50ec6480c3a1877d00f209440b44067823e5baa024c26b28b645746ba4039842a2cfc4198f34804f009c02488730d961aac49085e500d2009c024887300721b2c332926100ce01b44b38791118501a6013804910e601a436586ab12421b3c930808b00d60254470826311ae131c26a84d111a6227c6e188ce812b0254036c027009221cc36586ab1242022c131806d0bda))))) (q (q (q (ReplayFast.packedGroup 6 0x30c0478c868187054405cc0b9190e06146468077190e04a404040b980ee323434c86d71a4a00f443a80b903621e2c59386171a8234945cb803d10e6203c3da808d059a030c6989179046e3cca0d8c5ad1a66051464680770187008c69240b9991a01dc692803d10e616b434c86d71a464cbc3ce4077848601dc60e408fad2a297a03bcc8d0486083c153808f01720b7c22980c31a660b340d8970300ee0c441e6822d0ca233e203bc145191a00f4439925b101e01dc10297e48623051401e8873101e1ed45d88d2b1a6e45e40b18237891e0ea2102c14507c2323401e887b105621c4861887324b6203c03b8c6f194624ec29c939b232644ac9db857d046e4d540a5820485cf11ac29c8bc127e106c6166808d07e204c48d8811f0362050c07b8ece83630b1c0d840c3991a00f4392913121c20b2c061808d04d64dc486585be81872cac5908b251692030c59142df804634ca05ccc8d0486023c107803d10e6321c36b80b900462c7c5ad8b2481733234121808f007a21d44398c870d321b5c0a2878b0c3a02e45d6408f807a21cc643808f13725c941528c8701722e22152cc87011e12e44dc420f807a21cc64382a703e606fc30f8f59011e2eec4c991ad2e4a2ebc69f8533175a11641074111835e0442121c0e1010107de5ce8082830b035c0404087a1fe021a095c1972bea3d92088c2cf056102b60888145131d020e0c28083022204a40a280150d7a1c5c31b8ef90e16057c29a80e11dfe487c1218ad510da10ecb4086cb10f620ac0568e7b08ae0d1c15240ad810644fc09440838d7a061404187170c6e1c2c29a80e11df20b9c16792af05ca00f443e87d710f620ac0a280150256328c63782f9049e2b5421d951b015a15da095c1850256131c0c0412b810604ac35e87170c6e1c2c29a803d10f620ac0c2814503ee10ec152c577030107de31b92af282207da095c08301c206140a282a5227e04aa152c015030a020c07086bd0e2e18dc38592af05ca00f443e87d710f620ac439925b107a05141528c6f03ce2ff2152c63703120ee4070853506e244fc00a85350df2060405784c70aee10ec56a8a8714f22c4cb488cfe834b19141e34083810606140d2416f899605ba136d1470f39020e13682cd25de0b94166808284db1a640c28145007a21cc06b81b30f3a09b4581829f8c2e2c1a136c185037e186c66341b3aae606fc8a3408383665044b86826d010658cc184412b807a21cc34c812a830b061401e8873053e0b942a986bd1ae6054436f82cd06125004977813101624794041927e853f51ec34c89ab25be250c4a588db0f3904ae3ce812b2d0e2e045da41859d0204a2095c6990f3a0a7cb434129802a00ea070c9fd0619021620786e507dd01ae6d9806b1f063ea200ad6a30029013e0678262802b1c6c6a4804f189e005407082cb226602149a640ad89a20a9a027c2cb0e36062c094831105c204ac15282cb002a02b46968141009e02c40e28ed901062a0a094c6bd025604a41a581c505be0a941a941298e3610ac094818486a70b8405691d32aee35b21a5c015291a4d2c900412b82564c52188c0150e360b7c0c28d2d1e9219141e8870d06221c42095c2df0256028c6de945a8693300c5c98cb1194a270c35690ee861f0b2c1e7944a85bf0b2c977404f8032013a095cf491ada020c165871b061e1b1c095811702850a9646386e726820b7c165871b00420a921a3c6c710fe3082145d54b095509a6bc291772999071e38d870d117235b2095c2cb0e365d52094c8ef1e9100562ab80150d7a18dca5340158d7a04a400a92bb0e361c3ca5381c7261604aa0e3c4310aa904ae02281c71ada020c71280e318061ab413a86cb10e61ed4968828a8253005495d8045038e1c6c479812b223619fc33c81290e1e529c6b682691ae904ae95d8045038e2dfc356914728f606045e18531148e222cac98bcf09864b2a00ad47b038e4aec0229147002a2cdc23e851f25ae0d24095928b2d020eec9a484310d1606041ec870711165aaca908c3d028a3da200ad2bb038e11f409482cb25ae1c6c00a94cb15e2062c9d9946f01c602140a14015a57601140e3847d0a3e0f2409496c905964b5c8a3947b0e361b7c66e818b028a51bc0428a83002a45b44fb83472dd90d2638d8521106e148c343848308621c3c1ec91331ad90d1e92e96808413055c104432d807a2df2192cb83036a290a0fbc71726be07dc32f4321a30a38da0c7c18f13d90a868c29370831f1c9424c895101ae1b7c13587250d460c845ce8e3f0be251440c295770542435c31b818f157d0a86ba191d3293d0a565ce8032835752ac734842305a209d43eb87bd0e7a0be417d94ff225202ec0a682a082ff1b7473b417d833605d2092c14b04520a543bf81f88097054438b81a5283100ce186832528225ed4963830d2d4605440d2803b064a17bc6c195a71b82012c48188df11ee00cc460404b809605f41a5812482fb1af423a85e50be2012c2f79411070205f425e84a3286905f623a84a702a20694b51830d00760c9435e86df08ea1a8c2f2928d0be25044bda84e117ae3ad468c817c809711d435e86df0d4605fc770804b035612a2192c5e50dbe1c5ca8b8357061a50449e38e5708ca476c09c840a8097012c36f95c4861b0c3486b93e70c6e1c5c1928357269d0c968e5859b199a) (q (ReplayFast.packedGroup 6 0x19d4976424393fa32dc01e88730db232c411dcb8f19260dcc650423380aa17420bcc059196e08cc11d85c702f216b41658243048a431c0244245846608ec2c88cb7002a32e435481c50baa54f2121c0590e4a32dc11983f102f301640bc423b80b20b2c8ae8243196e08cc022803d10e620f400a8cb90db208ec0e2818d274e36ec6b4824106e6363a11dc23b196e08cc022803d10e6215441e801519721aa41178cb48487016411d8cb70466011401e887310aa20f400a8cb90d520b2c5ed824104d61c945e590cb13264d145df822f111908ee02c8cb7046605e6022801519720b2c8ae803d10e620f42d68a05274e05e41e04233996e005410ccfb51961019630e86d91112100403242058f66430c6af8e6883b701640ed41eb969e02e450f41db991e43ea0c2c33900ed05ee2f98076815f0614057417996a256ec6db413195a606fc5ec411f8bde32c206dc1952f5903063e687c903fe09340298296816302ec0a6812e812710441f183150889016602c80c9076a461402f803f1f1d016602c81310de2197a02cc6f500b21a8c0d380411d9e05ec93980b10cfe19e497d823b0dea016435181a700823b3c0bd9273022e04c408f80c1255205e405886790d02397c159827080b302c41db80db2bae016406d958b01c602c409886a30dea1a8475683b507460ebc7a28f371e5e28a4110821901821d9c1228e8f0212393c0a480cf01263d3472f81db0bb659ba06dc23b01b608cc08e826e81b702c433c867f098657f2058d1850476036c08b8f8e80b308cc0f582050486038c133827100b210dc33c86811cbe0acc12495a5016109c602c823b023a04c437a86f10d42576496b844884cf090caeb823b02621a8c35080db023a3bdc2fa91852bee171c2ed8e051d5a1bec765424384761bc4352824300ee036c08e81171c525dfc0b740db8dea1a9406d4243876e081421b823b026219e434086f50de21a84177830b0466045c02c95d9027a576c159815d049202c2119c6f50d4a142a102c23b048608cc10286f50d4a01dc13380db02de09be08b8e2884671bd40718143230a1bd40718143047608cc08e87668467038c121823304de09c47a28e91030109c635284951d16328a137c26f04e2575c71042718cf219fc736426f875e3cba133c6a10d4a047427f424384761bc42c596f10b1108ee11d83b70746577211dc2430d461a9403b864d1e16099c78187f50bb208ec78091c31e1e12bc2028f15144615bc73f42679e1601dc13383851e01099e35186a500860d7c1b2831f230a102212fd0a91da24f32121c64d0de2090c12f8f03095e162a12fc13104860edc03b8eeb1e1602fc2b286a30d4a015420983851e022104021836507c251dc73f831f088e10243ff8e3d05563bf2121c6f10b1908ee3fa83a31e0208de1c58076840b08141d88233873619e433f84b6840b04c4378865f0d4619e4350867f073e4fa42ec85f483d71bd494d41db9c9e3a3c7a28ecb1e4a3cdc7148293017a08cc20982f6826307ac09881db040907ae0f5867f0bbe08dc08493f920c108de0f585df040a19fc83082370d461a8476183b704d646145148caf189d08de0f585df02620814350867f06b20ad4b8e872d1d3d083e9438bee826308140f585c7049e1a8c33e86a10d4a04c4133826f034e4b5c71f85ed0c9e196c03b820f06020b0cb1a87ad29460dfc058823b145201140b780f90d461a84514926110e658bc3da880f24b608da11dce751d3a38d47518eb31d2e105c2a542378d461bd435280ff2a12151c8e786a315522f64ae08b4c841f07ac2f680770cb6193c10286a30262069c33e86790d421a9474f8f0b145201142a384cb1e1e083c3d685e2841f08143518131034e1a8474f8a29038a12bc78a8e7f1e4e0bb2102c2050262539435082bf0d461a940d38e9f145216bc07f80832d4a03e41688efc840b53943408205047a08ec158420582625e6c13891c683d71a8c33c86a10cfe478c2fa41db8cf21a040ed83010565076e33c8681055d06c604683c90686102a047cb9d010100e629c803880ef01dc04741918c3e2cba047c08f191101de2f58076815f1e7437588950355023e05780770bde321c52f808f17122a4464540af815e515403b40b9832e1abc04281b504ea0b440c888772ad6040c05c8f6a83230b4413a86af0b221a6c92c9149112a225c44e819d03221ed443587c3105e1f5c2e692e301a6448c17d831b0216052418241858d361bac3de879d112a1f04357859120e652ac97182d122460c8c5ae80b981a618b4315810b04c502be52f80af190e02e4566808f0dae14ea061c2cb048d02e603b85ef011e1b5c643839115f102be2f78076811f030c04780b9030a02bc295805d1a69061603b86e303b60b3475540b9883601da047c0b9054e035c04740b9811e030c5958bbb051e02e2047c0c300ee023c20d8c2681872e2406186e900ee17bc6438af914be53a441d90c30fee01dc38e86e90d424ffc1f886e31916320cae394fa8187023c5c480b980ee17bc6438a5f032a07cc0d38bf903c231ac15b81ea811f297c03b83bf0dd20fbc5c44077991a01dc05c808f04be1a6436b85ad1a4a00f4439879d054a348a047cc8d00ee02e40618c871a4a00f4439883d10aa023c1e084f3172e1aa48488185175e06b41178978830b40bc01e408f991a) (ReplayFast.packedGroup 6 0x3740b04017a7d6005a0b0c05d281e337c0b0417980ee029c04d8c6f0672132c007816f28f605e436380dd06be3d0c677817b28f6139c1758c2d215d05eea3d82c505d630b484741798d521ab460b416f80ee029c04d80290232020c63784cb161e205443d8f4b217e305a08cc0a7001e026c01d811901fa03d406e805d02c32b8c9a88a030cc22ee208cc0a722ee003a053c09b00ee04640538c15174e058468284d100ba16bc9c741618136029c08c8077268e1b1c1758e09229e136c16289d309ae425a053cc03014e058408c8133973a2c0a053c119229e05841cc86ad013605bca6686c910f620ac0f9811902c200ec053813281db18dc9f240a7814e03b2099c05903e634e2053c05908ea04cc7b186bd014e522c5f584c10a6a0604be8968a814f016423a81330d7a1a4c0539653238622d2053c4751ec61af42b080590d263cec45a921b014e4f1c99b813a814f128c053413380b21af423a86cc81db016435e84750dc2441c252938105ae12ec07a831d02665b0c34b976101da061cab2416f82c24d1c08c41619996300c04d811905a205840bc8275032253340b794bd275a4aac438887d021605ea0c8d14f023105ee3df816682f306042f094bd229e2d4a0b0cc0305a2026c0b086c7023201dcb9282c505d62c0c0bc899309ae30620bcc56505a209d470d896f09ae42fc48d827505a221cc438887d0f6a430c3df87d7035652ac734839d2d420bec315862d2496055c12b82dc82c3017408cc09b00ee046463a81611725059e9d682750d5a0a743eb94bd2d7a0b4445792ad2d42108c115814d017622140f84161821205842658ca482c3020c704816f10e621c443e87b50f7e1f5c70094d1050a300c17d82f90176020c356839d2a1e0a740a48227194a332c0b396bd115e108c16e412f817604ba08cc083013601dcbc2811917de026c03b97850232264c04d80772f0a04645bf809b00ee5e1408c808302de21c48618873101e05840bc94bd1cd2059429a8181179e2b5c1938f27178505e604d80772f0a04645d34161813601dcbc28119174e016404d80772f0a0464041816f10fa1f5c43890c310e6203c01d96a1295652f4734824f0c46059429a943f03ba00a45e7852b27e2085451181318e460fc208cc08302de21c43df88730f6a04640bc81f302c204c461e978718dd05860b7887d0fae21c43df90c310e61ed44d888ab02c2274c73494ff2a1e5a8411381cd05c505e604181190d521b640b788730f6a21f43eb8871218605e44d888ab02c227d44c489d31cd253fc17c883f28c605340fe825704a2108c78c82dc82f3020c0b7887d0fae21c43df88730f6a04c46378c3d22464c7c08592e28263020c0b788730f6a52b46014119810605e204dc131013604620bccc6114164bdc6d1411981f601141a440fb80b2249204dc1310232011403b809b09ae09a44d880e32765026e04d81192f2605e204dc059008a0054910813101f6533404d8c61189258b4165915d15e1026e02c8077008a046407d8131244200a4a66817b002a05bc43d882b10e21efc861887324b621d434c86ad04ea0a740c0817f01362d9c30d82cb22ba376a04dc5290a72350c9cd912b2326434416a82d326aa110415481f901361dd431485110a1e17e423883c282f74eb40bcc045180505be7a58b1c8263016409885b305961c944ea86f68263313c07dc04501f6005466540fb823e0114363813102de0b0ca66805d1e9621c486186c700ee0d7c27f909f01f6288a0b7c077023e453c0b7805900ee047c7a58871218621cc4078131008a1c9407d84b51ade328c8cc80288263023409885b3245d04c636382c31ce5047e02c82c913f64c548c2830e823301145c940fb80b20b2c392826b0cf653c4014c0fb005231c207dc1310ea605e40614029971e04c408f802919721b6408c817b01f602bc30f88d50bd607aa07dc17b023204c408f8029197203ec0848a0504324524ab5965710ee02ec2b4814d084608ac02882dc815f1b6434f80ae82f704c408c828f27fe17cc22d4119826203ec7d58bfe81f7047c0de80fb02ca046411d86d90d3e064430f817b14ca066c30f925f2f2a1f4a0bdc5650db20514a8c8a9a81f7047c0c081310bd606f408c819b0262090c124824d01f605ea126cd8d28562a6a124c8450f7a512414642438232066c12188450f7a296a121d65b0261046608c8131059a17cc026421984ea0b443db416989a601da08cc219169a06f40988169098613a426f807702322cf20b4c24305ea05a45a58219037a04c45a685f300ee28140d384d32041090e1f58130847704c465c8029023d08662f7813082f317cc098411f823e04c665b81791972020c14a8cb102f232dc65c8083173a0a5410c9347026108660bc8cb71972020c5ce918715fd082617286bf03cd05e60bc821882cf09d4168856725ee131c96292ad297a5af445780e502ce108c104417980b232dc0bc823b00761b84007940115fe32dc0bc823b001e1c8c5ff8c71171e5454a8084c3040908ee65b824915fe08ec4fe8cb08477090c65b86a9007a21cc42a883d15fe08bc36c805d0475090e1218aff196e092610c95bb171d086637c8218848701741214245811a0d342fa424380b25054a0089fd048632c40a28cb7007a21cc40787b50d521b645c7818119420ea478c84c702c6))) (q (ReplayFast.packedGroup 6 0x1ec06e803d10e60084b6693a08043037401e887310aa011472b807b107a021c354822f0d8e0d641668021031a065c949809914c643bc014835103620794096802c810f01ec06e803d10e6011436383591cae020c166802110aa203c41e8cad0116039c9bc93b1045e00a466a835103620f340438d848133065c536408783ca211a03dc07b0dc201140fe804500f60b3406e803d10e616b40c080b30df24bbc0798b8d0132021c01440f3808a16b436380fa81670604022807b01ba00f443985ad0d8e02cc014809901e62f5407dc241048903ce91c8044816748e41e6808d08121b840c882cd11f6194411640998a52131c10a407b81ba00f44398855107a01145cb83c10c2e164c3e3405985ca1afc21a404580f601643928045007a21cc0598f5901322e5a059c07b160e0a9c02c4099859607aa03dc059008a00f4439883d002a16b49d380f900b2011401e8873107a01ec7ac80b280f701ec0148059008a00f430b88750d3204c402c8045007a21cc41e93a7031a071484883311a060b2c392818b02ce01ec2fb84592b36526cb5d80990c96442c2178d7b029e189409e977914320caca54407b81f60162037c51f0051016603d80f3053e0164079806f00f6366c0ac803d10e208a442a883d0d321e740a28b0b160e23245648afd0d5242449d38373069e0cc4199833f15f609e4118949a81e708a47ac807b107a2e5c059d4a1145d01be363824100de395c05981ed037d02ce120807b045220f4059829f16ee06ca059c059048201ec0ac803d10e2430c43a82290d320a7c0598131005102ce23b8d9b10aa1a643ce8b0b160e3554582406f80f608a40598229107a056403d82410b5a2cdc03781b30d3200f443a82d515f501be02c8229037e3d640a3405980f6056401e8875045220f42d686990106016447692bf005201bc59b879d2e5a23ac7ac88d080df01bc01292df299206fc198909111b901660ac82e5010601ec01e8875045220f42d6869900b2395c4d581bf01e62c1c30b909102fe0cc4014825108ee45cc2ae813906b506ce8488b6880b301ec0ac803d10ea08a40d985ad166e1a640598f2100b106ce57d8f59171502ce2d681bf0366082203dc0b300f60b740df8229163608260c08b5b15f502ce124807b85ba06fc0ac803d10fa1f5c03d80b31616082457b40b3a55e238a03dc2dd02b208a492d880f0166115c72b803d10f620ac54781bf03022bf426382e700f600a2059c2dd037e056401e887b10561b1c03b8181119a0c6457b84d115fa02cc01481c1229e0d6216ec2dd02b24b7c4d58459170a5a5c114883d0b5a0b7c30f8f59173646b417182fd0e5e14ac01442e38dc24b7c22c8b852b425ccc2c742dfa5be11645c286e106322bf412095a118865ccc26d93a525290b76b4b807702b208a441e82dd028e3d6418c8afb05fa454c1208b0485bb51ec35f824c82b316b40ac42298b5a21cc01e815981365a5c0074147828e09045c596d100ee0cdca718b94828f30e45c5814717aa0cf4299899a828f46b429982fc8227135479f93351ac605940e080bf045220d408981590a6e051a16ac331066e3c8403b943300510b4e24380830a0214ac16c4093812644aa163c61d282d0ade0418029007a21d434c8f2105b2362c63e852b2d2a2a32159c33500ed0abea3f8180841f083c63042ab8ece088209fc6e11106570c09f411f84d648f415b811f055e0aacb9592d7058e10a423082b2858f138c08f42b7823e09ac15782ab247a5cac96b959b08c2113c159c14f05850abe27c82ba8557063cb4e918516c90aa612182cd1672224c5b741678e4a059a152c7250549078ebe181e306110a9e1658266854b0b3412141cf845608d40e7411da096416499f89cf08423f140848ff1009e406a05bd189139e4614064805f03aa412c084811d1f2200fc05b8fc5097e3fc480d9731029215946f841a1940206846094293822e46a202cd47b0051012602c804880e30164038428580b23a92138c05907e109be02c85b084d3016425a426780b2457212bc05913f5094602c9222849b01646ca424980b234e2121c05929e108ee02c90de83fb0164a0041f980b229020f8c05921f507ae02c854083bb016474141ab80b246ca0d1c0592889064602c90e2830f0164240417b80b24ce20bcc0590cb905be02c893682cf016437b416180b21a5a098c17f0301016e30882c700b5046600e801f0b55023e04d86c7011e020c040408f81361b1c04780330101023e04d86c7011d026e053800f00ee026c3638119026203741af816724c221cc407816106724434587817b0051058602c80a701360464007803b0dc20584a00817882c31b1c03b80a70262059c93088710f7e21cc3da811901ba0d7c04d82c501060584007856505a205bc0d182eb211d05be16886a929fe4b8c0ce912322ca2ac46e241678232029c09880dd06be020c007896b0d9e21cc65687b5237230dc4f894ad179104c608c816100ee029c04d816700b2003c098803a82cf059c0bc80dd09964f741ae816f292505e60418b7b188a56ec573416782121ab406e816702f21e841a041798d5a1b2c43e8871218621cc041817906724fd45c58f5903562cea0bccbbd1eb22cb20b3c6ad0d9621c43df887d0106383c5fe89a70996059a0b7cb791eb22b920b0c0a7001e026c01d816f02f2) (q (ReplayFast.packedGroup 6 0x17d40c48e57049a145c90581a300b500ee041803b03ee0924013407b81760492033d1850e5a019a026c04d0bca003c2f680a6809b0224026827f0d86009c047807b157a21b431a939309de581c9da96d7135a4dda049c02d004d023e044804d04fe009c105886d0c6a1c8cb0392428113179401e88730f6a0134044808f04e6003cb6682891725023e04480270c6a3b34014804d050209fca43831310da09cc34a803d10e2430c43987b50d861794045818103561ce4b0381e90bda59a40558077065e1344049867b0de6023a049c00f16ce572c5f7408f850209fc01386e102de587c0ef4089809a1a5401e88730d861794013800f0d32022403d886d0c6a06acb348ac327961e7203dc04d059a09fc2f28093011e196403d4093a3ca06a203dc2cd00f5023e138802681131794052404d804e01342d086e1293a05ec361816108d202240c0872308b25252044c0270b4200a4041803d0bca003c5aa8cca809b009c2d0817b0dc25274361816108d2023c02685e5010600a401e80270b420adc52c8b5513f1013601385a102f61b84a4e86c302c239640a081f90112009c16685e5001e362c0148469007a21cc92d94870bda0ee42898121009a03dc09d408f804e1b840fe80270dc216840bd86c302c2179401385a1189e521c39181152b11015e1418160804f024c4f680268077395c0474027801e1a6401d803d10ea0264014802701a23c8464b4027801e247c0138099011600ec04d809500ae116475c9394812b025401e409b801e0264014803b004e047c0598c4f05a6329472b97250185026601d803d004e022c37181fd01320b2c04a409984ae009a01dc027001e029c323803a804f0604013809b007a21cc04c80d9031a02b4007809b007a21cc3da8b93050e19d40b180bc815b003c34c80ac81b3009c04d803d10e6003c34c80ad004e026c04c82cd0126023494993711106513406c827f0561009e04c800f004e060406e8e57011a480422b9371081a038c01d8331007a21cc407947119490376013800f0d32071401d803d10e602b60528cc7192e186413640a5801e5e2a013c1810126026404580ad007a21cc166800f0d32009c01480a501aa051413680dd011a115c42f927f078a102206ec00f01a3161c6634027807a21ec4158871218621e43cb8873031a0e0c294800f0d3209b401384c7017b01746524027801e03449cd919328fe44ac0e7814b017a331c48d8619004d03460078cca815b0634166800f00761c94135826900520c2c10782cf055d0266007869901320514056803b007a21cc059826c815b02640a2800f01261c9413480ad01660b62056c00f0126465c05980ac8133003c04c80a703de00ea04cc00f0d3200f443a81810132488401480b302fd026604c803c8167096c66340998116025600780951605024e0418b9d0116024c041800f026604a401e8015001e02565c9800f16ea31d2049c0330105022e0078a69008b011436382951f690116041945e804314d47b08028801f003c02e8044801f01140108d25001e00b637081fc804300f4439883d005a06349d3804501161c8c010827119510086045803d10e620f4016818d274e008402282c70e4609c464d408b804200b40c6803d10e620f404582c70106327c016808b028a16b4954803d10e620f40c682c7274e21ec415925b101e1ed401080450d8e0b340c084c7171654d4143961327420d644848c9b04e609e413b833f0666038c1018775254600a490b970902864794712821117ed022e01e8873005a0634045402d807a21cc407802d00ee024c0148b0f004221d434c972d1921024e3638045059a00b412185ad0cb217d403dce5d0441015e04f8094805b5a5c0418145004200b48d680572aaa2a9455a8a9880af020c515402d8042020c01684fb0c2e187403d8a611716011401082cd16e200f443987b5032e522414380e304e65c24712921719361424a1f8057109500b60418383004200f443a85ad0d3200a415b972d0c2e327c34c803d10ea00b4b96887d0fae21ec4158873004232445c58a61030231b4a6190f907560344049407b8d8e00b40418021007a21ec4158873101e21d434c80b3005201ecb968239276202640738358816701141668243008a0b3432c82aa80f7020c0148c1b00f502665e48181132607045cf407b810600f443d882b10e600846378ca316b635844f28239038100b601081c50e4a011416480210b5a00b403d861d04860ada045c07b08962d6c651407b80423242016c18d004200f4439802d00ee01ec19e883d274e326c02280878592099a03dc83d2c2616dc2dd85910c3a5aa2016c045059200840e2818d04ce00f4439883d00420f04b098339107a4e9c6ae9612804300b406e803d10e6215401086e90b26011403d93ab031a20f4b9d9090805b01ec01086e9275600b404c4021805a008403b807b01ba00f44398045010e017404c8ca90672584a043c0dd007a06ec439402d80f600b406e803d10e606349d080e324020112016c6e1004201142d6802d01e60b3404691b1240205e4701402d808a00b437082cd252648040bc81e501e203dc282402da3620112010c0452402011403d80dd007a21cc04682cd0042215407180f101ee4e840c6813f0322063494981d723620234166845704de194c28283b9287e3bbc04c4021808a) (ReplayFast.packedGroup 6 0x18dc95781e701da00a40c487d10a6a11ac1dc850c807701d4002805901ae003c00980830c3e00ec056408380b2001406b8131002604cc002805901ae01f476d800f00ea16445f9803b028901d6002805901ae004c0998125013601d403ec00f0cde037404c81412a5501d6002805901ae004c0998edb001e16440988bf30a62060202cc7170dbe064201ec059007a03da038cc771ede31b202ccbe50bde00141568c75000a0ab452e8edb030201642f785f3000a0ab403885af00ee2bdca158843108a20543de95cb051a19d407194b32cba31ba02ccedb0bde17cc00282e5055a01c403a863703120ee495785af00ee06045188acb26c250ac5cf884500b21e6412781d480eb31d40c08b870b5e40f48f488450f7a210c40a807718f20a1c33a94b32b0e31ba038c01318ed015e42287bd0255011e02385ef1479012e5128a5515762a8451f833909d500ce34894c0800b00cc00286b500e204dc02584ad1e1a31749bb404b800a1ad403880130be617bc36f805724762b54030801d0036012a038c0050be600cc35a80130e2e1b7c276807111fa01d425e807d000a17cc35a801309da01c4019871711fa037c8c2813a80fb001438b81171dc501d6142976080af00cc18180048097046402b40338066001415d87170da65ca2019d2d72a65009613a8094800b004c38b8005277a4c0c7634005800a48e40124005800a1af49578637061a009400980ed1df2057c2fa845715aa08f490f81a5038d001600981330066051c02580048067011402d86bd002604cc019808300fa012e01e82be8067004c0998597012a004c09987170d6657043dc87b310161efc8a282cf25e25602012c09b004a17c476d8171004a03844fe80330be2024c03b80450ff600a4012804b0e2e09a2012c00f004a016c033c19701b90096007861d002604ccad680dd001e016c52480948027019c22f80670e2e18f400985e5004a17ac03a865f25163b6c2f69731018a0274007816b008a53640c6810080eb3b6c38b86df2ab60512012c0671db600941b092af0bd6045400794d9008900962f680130c7a019c3b0928b1db61c5c32f8be91c75004e2f6863d0e2e58dca0880250bca17ac83f800f00ce3b6c089876100521b7403b824f059e05ac7949137024a04c488883370025009603b80671db600640128075013a02a49578467256200a42f585e501f60114088800f06c610fc85c40678e2e1b7c0c8876100ce08f472e86bb251618f438b86df04a20bfcbcd80cb2c6e0ef443681a309662ae2039c13117e5019e38b863d0bd61794007816b0cbe11343b0845d245a21b402285930db617b476d80672eba03ec22992a901664afc0398029015614a45f140678e2e18f42f5816b0cbe11343b0845d245a39742f682e105ca0afc2fd806b04360262024c43f00ed004e87380f2802327f430e800e800f001c164818f00ce0a82003c007010e0112003c00705920122003c5ed0266001c135971b28b61144231809f002600440c7800f0592029c15290db0052212405e8daf02c6051a009c9510025029e2fb812c813f25440a79314800f17b42fb82c904d61c9498a9545000e4694b9a8478800f4c541258951000e027c0518e4c800f17dc2f680d1262a001c762826b0e4a551415a82cf031e003c31182c90266436c42483fb11322544bcc863f002236bc09c8159054a00a4b538493014d03464a8845108c65e6498a40bd81a2063c00782c904d6058405e416382b211ac36e818f001e17b4099840f0129058629c8cf082b30354049404988ae0122007c00f1991052e00782a8828f003c1924141801e5ad209fc00f0ad504e600782248267003c6674131801e28a2096c00f185504a600796d2824b003c59c4121801e2dca08ac00f12c9044e00795a68223003c4a940fb801e258207bc00f18f503ce0078cec81e3003c5d540dd801e2e6206cc00f170503460078ab6817b003c56240b3801e2302056c00f168d02ae00788de814f003c6c340a5801e335a04dc00f193902660078b08812b003c6044093801e32aa047c00f125d022e007892a8113003c5fa4083801e2bca02dc00f14dd01360078adc808f003c5214045801e334a01ec2cb04a1009e00780d716dd003e0228027054e00f416680270dc2003c046804702f20884be2927e808f1b8400a943f0322253c5394015811a064416686530ca20774109400f807a0b34023802900b6020c0c092ef001e36b400a947f1c120a3c63a8015009a0cb443e87d710f620ac3b786a9001e2b0c8b68539007a009c64b811321a2270c03b821f194a131c87c83e52255020e049803c80b7003c00a8cca808f003c00a8ccb007a0b3497780270dc207f4026800f0d5233145c981812a1621cc3da80470a6a017402d8ca5031a131caab8e01264e270a023c04d001e3314a8588730f6a005401e802717260b3497793b728c20b3c7048623287e020c143827307a658bc1588f29250a011a041c03d004e063402dc2cd04860f4cb178f2903c500f6022804d001e331401e805b008a022c007950b10e65df45c9403d808a00f40078c0280b701140078b02807b00543638fb5001e009c153803d10fa1f5c43c879710e61ed40458b93160631d4ae58be704a65d6413981108077395c2fa4015809a009c3638015010607dc01d86bf0dc2038431b82e501da)))) (q (q (ReplayFast.packedGroup 6 0x16c129957b059e0ac40d79758809b009c098403f832e016a00ac1b51845004600a8011004e0492008c0150022026a014c9fd001d005601f800f0c2e0114370801503e20b340264015807e003c30f8099000a005401f800f0c2e0114052809303021b840658191011a0b34014840904de102c32894030515005600280a5009a005400385ed026600fc00786e5011603dc02d809501720372026c03f001e187c04c4015807e003c30f8099007e003c30b80450dc201340c384570dc2005467c885f272a50fc330404d88ae16a467c894f0c1a4a4a025c0190289008e13a86b11ed5006602e8019034e453c0618023235245da011c08f00460b0c047804d000e00640258131203200640478007026210ec0078069008a53642b9818080d3023c00c80c30bea001c22a8ae10c6a025ca05404d8046023c1628019000a048417580b72091012e02580d7018611d466d404b81ae030c011804d17d2421400280690596012c17991eb000605ba034c0d7009a030c8428be9000a008c178808f003201748a78359058a048481486572091013606b808f00462b8c9a3806900ba221c062808901a201348a782c505d6196c62640c5811e0064571833122ee038c061935109b6035400780230a4e0314258813280d3453c0478023058601a206bd14f011e008c161904f00ba023c00c813081ab0064047805d02490066061808f0031030e2f8808f000a035409881a70186023c00784dd08ea510425382a70662038c06c80448187023c01182bf05d60484824408f89be008c35b813708ea5952011c0230bde008c00c85f10047008c2f980d68047030c07e80f50046038c06b9441068a0cc40478545008a003c09880d99cd6037206bd14f2352030e8bb81812cba003c06b861f08ea59d41948359018603740cd85b90fa603dc0b2925f00b5035eb2e80230131034606c82d101e1032e2948083007103160128288810314cc04e82b3094101f60c2800e805f00bc4ee406f885e020200dc06f01c60b2c09e872700fa2a0c08f923d03e205748c0801b2ef638f432f407da5ae0992037c2a701c60b2c09e811f150651dcbbd8177003601bc0bc91bf000501bea3b80e31506047cbbd801b054e05dc165813d247a056c03e806e817f400c085902c817b1a6c201406780ce003a05bc05d026101be03c806e80ef0e3403b40b3871e01da056c36d00ed02ae1b7807681530e1403b40a7871201da04fc33b00ed02762668076810f0e1c03b4083898a01da040c50107b501f6280917c80530f34014407988fa00a203ac6e3005101ce3778246807702fc01d4069800a180202cc69b2e59015e359914480670544019404b800a0c1a01fc0051f6900f636f8c668077105c1744033ad2e0e9a017c5ad13ad009e00289ec803300140404013a31238ac91d803f2456004c01385eb0f1a0ed491d84ed00ee17bc002803d08b2006402585ef12f6146461282bb000a00bc0198ac114a629f454986af05a214cc5428700806717bc4bd871d252e1b440029721155e5734629402f8bde28745268a9f0b2205b451b4019800a17bc00980270bd6193432d91890f1a0ed4395923b1c560074276803d08b2159415d81c900ee0064637802f0d6e12f425f80330076016458a81e1035900ee6cf8da302a630f2017cb431b3a065412988bb2085006600285ef0026009c2f5865b23120ed4395923b1c56007401f84ed007a116415d81c9230a01dc00c802f00d206d403a8057007501a60d08ac720ad00be83a8f9d204e3f447fe833504bd006600285ef0026009c2f5864d0cb646243c683b50e5648ec715801d007e13b401e845905760724084802f230a01dc00c807500e62bb45998b1716ce06d419a8f5f20ee3f347cc8ffb204a0964315806880e701dc8c48073036a3d7c12985af19d20cd481c40738d3a01dc6308c2f034201cc36c85330c42049a03ac69d18b62d846eb8d0f1aee1b64168907c803311642b291890026009c2f5878d0c9a196c1da872b247638ac00e84ed0576072400c80770bde0ce402c84bf0a9e00ec77881950446410c08e905480b338ac01f83b524761cac8c4805927ba4e8c422879900e703fc05b4059821206d403c942720be3f3456582591ff64fbc812403d8f1a00f202bc3391f7100f6715803f076a461435b84bd097e11f421481070ac500ee5778ad916c2076459a40278cb60ed4395832080271c74783923a800b009c00282e50026193471591412a1a006471d4013807a0bd40138059000a0b94a8285f3230a004c2f7871715aa2cdc0c1840d081213dc18f89588027001476d8181007a00ec01385f300ee1ad42f780131db61c5c02c805709ee06f4269807500e614c403e818314c101f601e80270bde00ec02c87171db6004c02b84f7037a01d40b2807d159248145ca407d804e17cc03b803b007a016438b8edb002617bc02b84f7037a1ad4269807500e614a40148477032e16e43e98b2922a901d65818a691726064c1d9407382ca01cc03a8b95240a28ba03acf59233501cea758f512335015e0a28b8d194a329c57e8a6300ae50aa01dc0270be601dc76d803d0bde121c0a28181026a1c5c5c986b515d63c1c0de402780263b6c099800500b2035c00785910076121c0a2802700fa01ca013cedb0076121c0a2803d000a016406b807505ca1afc38b80270296) (q (ReplayFast.packedGroup 6 0xde01382d1000209d470d8a68800309d4311800100120b44b6c87c30fa60be412780d10026197a004c0270069000600080270195000613a862d0d5e0b4401b805100020024048829d10ee1f0c0cf87d30f0a097417c403781aa0b4413a869f0c5618b435786d900c244a489185c9036e172c03d853500c61f443e987b510d61fb414494ff08d2034c01b819f09761e0c26180d9043a0c5c03b406385f6018c17c407ba6f6018c9bf406b82120102031c149025d018639e87c3113a1f4c8a682fb01620be2011c59104ea0b443578023053233ac0a687c10f8a1f0c3da880b0fa629242e882f900aa04ba007c117001d017606f800e80b702940074041816e003a01fc2d104ea595c7348ceb22764dec0cd88950372052405d87b525c6492c442825c80630374102400f807e003a017d3bb003b039c0de400f809a003c03380d9003a16940518062803b003c03380d90f5e01ec013800f00ce036400e8041006241348258eb5015200ba020c00f00ce03640aa401d80ba003c03380d902aa003c0338eb5005e036400c91a900b6060402480630142018400e8e1d26d601040f4806a80bb009c007806701b2006475a936b00b901ee00780671c5901c600c80c480832b3c0738b2c805717ec02081a90056007405180c9018e00140688027009a0e04030807b231e00644ac807080f7035c04d80df00c101c6084808701d601c403d8083011603ca03dd0bb216e42348198055082601ea043c087216642d405490ae810f03ec8588087215903ee11b80a7215503de0028a708017006c0178293001501c6075818501e100960128070807b009401e40f5804a3152079c02519e9001e9ff800681e3009470440ef804a3342076c0250b5d03ae012894c81c3421c00340df8572001a06ec4fd000d0366274800681af1ae400340d58d6e001a068c71d000d03360128d168197009453e40c5804a31ba061c02514e902fe01282ea817b00945d440b9804a2a0205bc025057902ae0128a7e814b1b4c003409b8daa001a04cc025142d02560128b18811f009468a405f804a2972021c025170d00d60128c74803f009463b400da07650a4822400b800e17cc00c8007005e007c7f1800d0aa23eec7de8149230a002c15c8ec31faa015401a8fcf044e010c7e481cd0df602ac99640438b86388a01ac0071d72028402181050396179cb6a401f801a001c18e8eb901463a242f3801912b1003600381c31fc2021c7f1800d230a3f3c00f8fd50bde17ac8e18019080e14640e68fc900820a4400381c31fc2017c05180871fc600347e7801f1faa461400583810b8e179c37d8fc9034e0b340a1401f800e3f840e19185001600d40438fe3001a3f3c0298ded0c9e3ef400f8fbb1fd2052405a82350bd6009400591c307025d84106841d2f3607cc431408b9da6001a044c00700ea17bc9ff8b4080fb02242b28145011601f47ee9005011e264c04a80cf0036020c5bd80ef0eb247e4854941f0af6477c41c4095800e13b485a408f804a0252045c007004a0b3c03e80890aca05140178099011631bc04d82b9132605942bf84c3011d026e01289168117001c01286f9005e470400380251326132437c94b7005e026c0b2808b09d24dac3d796db04362b2c0fd810b10b1022e04590068137001c01286f9011e5d3470b409980fa3ac400380250df2470401740938036020a03ec089012601f404bc01b02d101f603e80930112009481a8165170d025608482bd005d024e4c98117005d023e7f59035021a043c7de408b82163f9a044c181000e17cc003802f01120ae4045408d8c3e2882045c0070e3e139460f4089800e00940178ed3057901fe01294e7170d01f600386d3005d01a600384871da60512017c0070be600ba033c4ed000d00be00392b9005d0176206804313b100be00392b71c5a006484e800700ba4dac20685ef005d0176816805d214e043c801405d800e13a408491a9017e3f6a02dcd191d6a018c0308fd71fb6028c00f80a907023f62026c5eb000d01160c283e6807f4c1c00340138026001a012c0070596006c3a98246803717cc003401181ce01b403f400fa56e001e00c809301ba0114073835901ba006c01f800f056a00940028129028a517400380110f1644e40268286808b0374002800f000e04a400d814528ba004409f401b82a2003c003803f034e04c400d82cb008a059c39f8e130236142a022c00f02a2001c0d3813100360114709823a808b003c1658007007e011408d80ea808b003c01f96bb225e4cfa01fc005001e001c01f8fb5034d00fe01f800f000e013201fc00f1d420b2c0b3402984f20332007c0dd008a00fc0a2802928ba001400881290126060404c86eb0f7a0174041805b032602f42f8800e80bb001409491950cea572c02d4045807e05140148011000a04a402d89fd001e019c05e403f812603740a8800f0052001400880450f722024052803f27160262022c0f702a2003c01480050022029401f809903360174143884506d100fe0a886d9001e1c8c13881fd008a01d42c9852b007e222202ec7ab0fae054436c800f0aca066ca7e80bd01ce03a4299820704a6016a014c0f70126037402e806901360cf40144069866227f4a9d807c80bb5174008805d004e003c0c296970301017604c8005025214bc3ce8793009a2d8c98c809504e6) (ReplayFast.packedGroup 6 0x8c0a28029194a37340b284c9002100a600c81f30d5e00040148ca302ca025c41880888053010c00c814500da20cc0c081c10061008e00e81fd003601ca010c0030041007600c80030056007407b802300ba00140138b671416329404780f901ce094c398828c8047007407b80030056009c0028b67011e2bd4630401d80060074010c02714d1007601380210006300c015801d0046039c014802b0006007400086af006a1f4444a86fd0a6a00dc14687bb102a2c0c1298d6303023c9c00d8081192d00d601587b5051a064ca754029804e000c01a40218002000c0158275036a4374004401584ea0b4400a401d800600640138ca48007006400e8a6301a2006400e8021000200ac0cb8029032209c465489ef13a20b3c1dc8002805300740158019018a078457e4021803a00640028cac803b008402e802b003a00ea010c0050042302c36c8983005200845fd402980021abc020802b0052164402d80d5003606141d58849112a173437e836b0a6a12dc25c80790a72060201dc02b0052006c2c8818512bd00a6015803f12de039c02180290dd2006c0c293a31086205401d8675093900a6015803f12de001453880210036039c00086af0b22061404e938710262034404880b218616dc2e685cf033a02b496180290dfd00fe015800514e21b64068802100ba006c0c28983149600fc0be966b142609c452b403f8032051422c80688043006c0158185008e000402486d901a213ac35982750b221a7c027883d0f6a21ac7b7909100ae11ac9be8031007e286c0108a26809f000402484eb0d6609d42c88849112a1734a55836b0132013c16082710171013e06a805b08d2449425b4049875621248c64047830a16440028a71032e01da01dc185093a0244961402b809a013c00c804900761b6402d801b005628dc04180470302260c39f8a34809f00ac51f4049803200ec36c805b003600ac51b804d008e28fc0c28983146a1cfc0a28049003200ac51b803b0db202345084049803200ac51b801b0302020c0a2800514e2009c51e8185006200e429c9151009228d2015c02700562e4a021c01b013900ee0028b9a8057006402680430056013c5688bd1007650aa027c02b0036010c0c28ac9261e00eea1280da8057006400d80d1007600ac5c6403b80322e34295803080570614b35802a806301d4003402585a24b8c08187b30f6a430c3df87d1295639a489182f905f60004211822b02ae02ec16d80c1280a18ba00bc173002d004e0cb80132291002e026800b00023312005c025001500ae1388b96804b001c3a7801b13a9002e000800b0082034437c800f004a02f404a80ed01de1ac413a8a490f661efc14c82350536430c3dc85071012187c00088390846055c9c185b5019a18bc7aa80c103ae0954100402580020b440098ad90c3e09840ca8c410fa21f3c0eb883d218652845cb8f550b69004e168800104ea29240cb841f0f660864ab584230f7e053411580bb01824e0c317400f947e02ac512861f0336540405782192cae15a40188ab2801b013462d400b8002013460240018036188c2e38625000200940058c072386016c16b860e8017188c37c80250036002c068805b0026197c76180bf01ea021a005c01b00160094068805b0c46009c009865f1d861be405f808701e2065c03f400b8016006c02d80270055002e005802500d5002e01280010c5618b4020801b00b6003c8c28013001a002c8108ff71f2a02d410b400d9f8e40747f98f93019e02d40a4823e8017171c2e580a7001a002c80f804f1fe900963118024806f53ac0c981951725009600d805d01a248ec70e865e804701740de4001804600040214023803600043128b970dc2008c0128261036a094c3e9879503a50096147804100ce006401386d9147a28dc30f81851306314c51a81db0289008e0008023004e2e4a011c001145e164416886af036a008c02880552b55008e01181b505a200dc14b869b0b22009413e827b036a016c168862b0c5a1abc00c80530ba22124428884f101620bc40787d70fe2226417c82fb1cd209640a682630a6a07fc085810f02ca1f8429f8059276200ec6518e150165014e06a805b06d612fc25e853500f24dec9bf8e690292096444a889703ea496c3ca81d123ba06640918db10a2900de34d85910046009413e827b036a035402d82d100020a3c315862d0d5e1f043e2873d0f8620f4405889d0fa6263473482f905f60dac29a8259029a006425b807900b25a9c01d807d076a02b41518199013e16da012c6af0db221ac3e096d88047164406a805b05a218ac31686af08d219d401181b52db233ac3e28535101657544c640238cea0b44357802305361f14030880b00a608ca011c46901aa016c028925500f50006315862d0d5e1b6434f82750002164401b805b01aa0094168802300a606d4030912300f6018c29a87d110d611a425d402580020094042805e804b01c400086250c46009202bcf6f04ea02442c885ad2d9e16dc04d848925c5009623480d500b616442e386d9014211ec41d802500ae006c64c96cf280602e2050c1b500bd026e96180e301da480406140918dd2123424584b1051101de21394fe80af006400d8185018900962e38024806f0004a80861f033656b2000c6f9000200dc01381f304ea0a3c07680cb050e1ecc3df80f100ad))) (q (q (ReplayFast.packedGroup 3 0x318c003c6e1000d003e36c805d0056000452a88bf04ea0094358937d2956452486e800f01d2039411388950062005c295846b0b2a3d72007c0d1001d003600c8ca6801300040064003809a007c000c0030012009c000801100ba0074070802d006207f4019806f00790006008805d0056008400e800300461abc0008015003203440188c3d18a214e437e889524b60dc41dc803d0321008e0018023000a3732011c01900063294049801901a2000c652801100ba00ac00e869f000a00c463083a104ea038c13880190d66329423586dd028a376c2cb903f0cee4c046a388252379004600c802b003a000c0028027037a) (ReplayFast.packedGroup 2 0x2c12004c02b01ce001c000852b008a29aa003c0011989000e015800100ba000c6eb8c6501ee061413a938309d6377c0038b6c8007017401580030002002c0078abb001209d49be9149039a4372007c05d001600ac0018001030a003c0cb80130022012c299808b08b230c2008c6d9005600040ba94d915de)) (q (ReplayFast.packedGroup 1 0x1401580010006001c0c28009141a0f7c00583ed1316012c4ff803100ca020c01c89ea801700bc0154009800e061401580e7001200c4000802b2776) (ReplayFast.packedGroup 0 0xd8027009a000c000800c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40222 : (runProg 6 (evenMask 217) (s40222,get4 s40222 0) p40222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h68 h75 h78 h80 h84 h90 h93 h107 h110 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s40222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R (R Z7248 u28 28) u75 75),(R u1 Z3 1)⟩,⟨(R Z1098 u30 30),Z4885,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1957,(R (R Z5424 u29 29) u93 93),Z1957,Z1957⟩,⟨Z2741,Z6082,Z2741,Z2741⟩⟩,⟨⟨(R Z273 u14 14),Z3868,(R Z7646 u28 28),(R Z273 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5123 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5522 u29 29) u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2953 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,Z4347,Z514,Z514⟩,⟨Z1637,(R (R Z5228 u29 29) u93 93),Z1637,Z1637⟩,⟨Z2295,Z5627,Z2295,Z2295⟩,⟨(R Z3234 u64 64),(R Z6538 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4773,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u67 67),(R Z5322 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2485,Z5746,Z2485,Z2485⟩,⟨Z3475,Z6925,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7407 u80 80),(R u65 Z28 65)⟩,⟨(R Z1128 u118 118),(R Z5066 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1996 7),Z5448,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z6138,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3993 u29 29) u93 93),(R Z7745 u28 28),(R u71 Z321 71)⟩,⟨Z1368,(R Z5152 u84 84),Z1368,Z1368⟩,⟨Z2162,(R (R Z5543 u29 29) u93 93),Z2162,Z2162⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4403 u29 29) u93 93),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2344 u110 110),Z5655,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u126 Z3303 126),Z6580,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z897,(R Z4794 u90 90),Z897,Z897⟩,⟨(R u68 Z1853 68),(R Z5342 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2544 121),Z5777,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z6973,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,(R Z7512 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1167 71),(R (R Z5084 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5469,Z2048,Z2048⟩,⟨(R u120 Z2860 120),(R (R Z6196 u28 28) u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4184 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1443 u90 90),(R Z5182 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z5570 u29 29) u93 93),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4511,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1734,Z5271,Z1734,Z1734⟩,⟨(R Z2426 u43 43),Z5689,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨Z943,(R (R Z4819 u29 29) u93 93),Z943,Z943⟩,⟨Z1893,(R Z5366 u90 90),Z1893,Z1893⟩,⟨Z2596,Z5833,Z2596,Z2596⟩,⟨Z3574,Z7084,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z3823,Z7581,(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R Z1207 u56 56),(R (R (R Z5104 u29 29) u84 84) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2074,Z5498,Z2074,Z2074⟩,⟨(R u57 Z2936 57),(R Z6254 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z436 u75 75),Z4251,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1588,(R (R Z5208 u29 29) u93 93),Z1588,Z1588⟩,⟨(R u107 Z2272 107),Z5596,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6476,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4668,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1760,Z5298,Z1760,Z1760⟩,⟨(R u107 Z2446 107),Z5716,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3422,(R Z6891 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z1049 u29 29),Z4847,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1924,(R Z5397 u90 90),Z1924,Z1924⟩,⟨Z2658,Z5871,Z2658,Z2658⟩,⟨Z3642,Z7147,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R Z7295 u80 80),(R u1 Z10 1)⟩,⟨Z1103,Z4892,Z1103,Z1103⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5429 u29 29) u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2758,(R Z6102 u75 75),Z2758,Z2758⟩⟩,⟨⟨(R u78 Z290 78),Z3876,(R Z7691 u28 28),(R u78 Z290 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5132 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2140,(R (R Z5527 u29 29) u93 93),Z2140,Z2140⟩,⟨(R u121 Z2957 121),(R Z6328 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,(R (R Z4377 u29 29) u93 93),Z546,Z546⟩,⟨(R Z1655 u80 80),(R (R Z5233 u29 29) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2310,Z5634,Z2310,Z2310⟩,⟨Z3257,(R Z6548 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z856 65),Z4778,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R (R (R Z5328 u29 29) u90 90) u93 93),Z1823,Z1823⟩,⟨(R (R Z2503 u80 80) u110 110),Z5761,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3500,Z6929,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R (R Z7444 u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z5071 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z5454,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2839,Z6154,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z326 71),Z4024,(R Z7762 u28 28),(R u71 Z326 71)⟩,⟨(R Z1388 u75 75),(R Z5166 u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2187 u110 110),(R (R Z5547 u29 29) u93 93),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3019 57),Z6382,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4408 u29 29) u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1701 65),Z5256,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2351 62),Z5662,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,Z6592,Z3317,Z3317⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4802,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1857 68),(R Z5347 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2551 121),Z5785,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R Z6982 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R Z7522 u28 28),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R Z5090 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),Z5482,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2877,(R Z6212 u75 75),Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4197 u29 29) u93 93),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2255,(R (R Z5575 u29 29) u93 93),Z2255,Z2255⟩,⟨(R (R Z3092 u52 52) u64 64),Z6432,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4524,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z5276,Z1744,Z1744⟩,⟨Z2431,Z5696,Z2431,Z2431⟩,⟨Z3378,Z6680,Z3378,Z3378⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4824 u29 29) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,(R Z5372 u90 90),Z1902,Z1902⟩,⟨Z2626,Z5839,Z2626,Z2626⟩,⟨Z3610,Z7090,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R (R (R Z5109 u29 29) u84 84) u93 93),Z1222,Z1222⟩,⟨Z2083,Z5508,Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z6268,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,(R Z4263 u90 90),Z460,Z460⟩,⟨(R Z1600 u93 93),Z5214,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2276 107),Z5602,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u62 Z3191 62),Z6492,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z779 u14 14),Z4719,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1764,Z5303,Z1764,Z1764⟩,⟨Z2458,Z5728,Z2458,Z2458⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩,⟨⟨(R Z1070 u93 93),Z4853,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1930,(R Z5402 u90 90),Z1930,Z1930⟩,⟨(R u116 Z2695 116),Z6030,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3649,Z7166,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7338,(R u1 Z15 1)⟩,⟨Z1108,(R (R Z5057 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5435,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2767 u118 118),(R Z6112 u80 80),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z303 7),Z3880,(R Z7734 u28 28),(R u7 Z303 7)⟩,⟨Z1353,(R Z5141 u84 84),Z1353,Z1353⟩,⟨Z2147,(R (R Z5532 u29 29) u93 93),Z2147,Z2147⟩,⟨(R u121 Z2961 121),(R Z6338 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,(R (R Z4384 u29 29) u93 93),Z559,Z559⟩,⟨Z1659,Z5237,Z1659,Z1659⟩,⟨Z2319,Z5639,Z2319,Z2319⟩,⟨Z3261,(R Z6555 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z873,(R Z4784 u90 90),Z873,Z873⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R (R Z5333 u29 29) u90 90) u93 93),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u57 Z2509 57),Z5766,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,Z6951,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7455 u80 80),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5459,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2849 u56 56),(R Z6172 u75 75),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4123 u84 84),Z7777,(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1392 u75 75),(R Z5172 u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2221 107),(R (R Z5560 u29 29) u93 93),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3031 57),Z6392,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4419 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R u62 Z2362 62),Z5668,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,Z6628,Z3322,Z3322⟩⟩,⟨⟨Z919,Z4807,Z919,Z919⟩,⟨(R u116 Z1861 116),(R Z5355 u90 90),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2579,Z5819,Z2579,Z2579⟩,⟨Z3550,(R Z6995 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R Z7527 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,(R Z5095 u84 84),Z1184,Z1184⟩,⟨(R u120 Z2062 120),Z5488,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2912 120),(R Z6220 u75 75),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4212,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,(R Z5198 u90 90),Z1560,Z1560⟩,⟨Z2259,(R (R Z5580 u29 29) u93 93),Z2259,Z2259⟩,⟨(R u116 Z3106 116),Z6448,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4540,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,Z5288,Z1751,Z1751⟩,⟨Z2435,Z5704,Z2435,Z2435⟩,⟨Z3385,Z6708,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z4831,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1909,(R Z5377 u90 90),Z1909,Z1909⟩,⟨(R Z2637 u52 52),Z5846,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,Z7103,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5114 u29 29) u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2100 57),(R (R Z5513 u29 29) u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2945 57),Z6284,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4291 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1604,Z5218,Z1604,Z1604⟩,⟨Z2280,Z5609,Z2280,Z2280⟩,⟨(R u126 Z3200 126),Z6508,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z811,(R Z4755 u84 84),Z811,Z811⟩,⟨(R Z1787 u43 43),Z5309,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2467,Z5734,Z2467,Z2467⟩,⟨Z3443,Z6900,Z3443,Z3443⟩⟩,⟨⟨(R Z1075 u93 93),Z4858,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1937,(R Z5411 u90 90),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6044 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3658,(R Z7207 u75 75),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R (R Z7401 u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R Z1124 u118 118),(R Z5061 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),Z5443,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),Z6128,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R Z7738 u28 28),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R Z5147 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2157,(R (R Z5537 u29 29) u93 93),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6352,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4396 u29 29) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1672 1),Z5242,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,Z5645,Z2334,Z2334⟩,⟨(R u126 Z3293 126),(R Z6566 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z880,(R Z4789 u90 90),Z880,Z880⟩,⟨(R u68 Z1848 68),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2535 121),Z5772,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3515,Z6963,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7493,(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z5465,Z2024,Z2024⟩,⟨(R u120 Z2854 120),(R Z6184 u75 75),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4136 u29 29) u84 84) u93 93),Z7803,(R u7 Z338 7)⟩,⟨Z1430,(R Z5177 u84 84),Z1430,Z1430⟩,⟨(R u107 (R Z2237 u75 75) 107),(R (R Z5565 u29 29) u93 93),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u121 Z3048 121),Z6408,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4469,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1726,Z5266,Z1726,Z1726⟩,⟨Z2404,Z5683,Z2404,Z2404⟩,⟨Z3333,Z6644,Z3333,Z3333⟩⟩,⟨⟨Z935,(R (R Z4814 u29 29) u93 93),Z935,Z935⟩,⟨Z1871,(R Z5361 u90 90),Z1871,Z1871⟩,⟨Z2585,Z5827,Z2585,Z2585⟩,⟨Z3568,Z7012,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3806,Z7545,(R u68 Z185 68)⟩,⟨Z1199,(R Z5100 u84 84),Z1199,Z1199⟩,⟨(R u120 Z2070 120),Z5493,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6240,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4231,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u29 29),(R Z5203 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2264 u43 43),Z5588,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6460,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4575,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z5293,Z1756,Z1756⟩,⟨(R u107 Z2440 107),Z5711,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩,⟨⟨Z1024,Z4839,Z1024,Z1024⟩,⟨Z1920,(R Z5391 u90 90),Z1920,Z1920⟩,⟨(R u116 Z2645 116),Z5858,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3620,(R Z7130 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3862,(R Z7633 u28 28),(R Z268 u14 14)⟩,⟨(R u57 Z1245 57),(R Z5119 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),(R (R Z5517 u29 29) u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),(R Z6300 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4311 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5223 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2285,Z5615,Z2285,Z2285⟩,⟨Z3211,Z6524,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),(R Z4768 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),(R Z5316 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2477 u64 64),Z5739,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,(R Z6917 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z1082,Z4866,Z1082,Z1082⟩,⟨Z1949,(R (R Z5419 u29 29) u93 93),Z1949,Z1949⟩,⟨Z2722,(R Z6062 u28 28),Z2722,Z2722⟩,⟨Z3672,(R (R Z7217 u28 28) u75 75),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R (R Z7252 u28 28) u75 75),(R u1 Z5 1)⟩,⟨(R Z1100 u30 30),Z4887,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1963,(R (R Z5425 u29 29) u93 93),Z1963,Z1963⟩,⟨Z2744,Z6084,Z2744,Z2744⟩⟩,⟨⟨(R u78 Z287 78),Z3873,(R Z7648 u28 28),(R u78 Z287 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5127 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z5524 u29 29) u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),(R Z6316 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4364,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1641,(R (R Z5229 u29 29) u93 93),Z1641,Z1641⟩,⟨Z2297,Z5630,Z2297,Z2297⟩,⟨Z3245,(R Z6542 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z851 65),Z4774,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5325 u90 90),Z1818,Z1818⟩,⟨Z2488,Z5748,Z2488,Z2488⟩,⟨Z3488,Z6926,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R (R Z7413 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z1129,(R Z5067 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5450,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6148,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3995 u29 29) u93 93),(R Z7747 u28 28),(R u71 Z322 71)⟩,⟨Z1369,(R Z5153 u84 84),Z1369,Z1369⟩,⟨Z2177,(R (R Z5544 u29 29) u93 93),Z2177,Z2177⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6366,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4404 u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1695 65),Z5250,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2345 u110 110),Z5657,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6584,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z909,(R Z4798 u90 90),Z909,Z909⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5344 u90 90),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u121 Z2547 121),Z5778,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,Z6976,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3782,Z7514,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1169 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z5471,Z2052,Z2052⟩,⟨Z2862,(R Z6200 u75 75),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z363 71),(R Z4187 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5189 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2242,(R (R Z5571 u29 29) u93 93),Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z6416,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4516,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1739,Z5272,Z1739,Z1739⟩,⟨(R u107 Z2428 107),Z5691,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3373,Z6672,Z3373,Z3373⟩⟩,⟨⟨Z958,(R (R Z4820 u29 29) u93 93),Z958,Z958⟩,⟨Z1894,(R Z5367 u90 90),Z1894,Z1894⟩,⟨(R u116 Z2602 116),Z5834,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3575,(R Z7085 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z3824,(R Z7588 u28 28),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z1210,(R (R (R Z5105 u29 29) u84 84) u93 93),Z1210,Z1210⟩,⟨(R u120 Z2075 120),Z5499,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2938 57),(R Z6256 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z440,Z4252,Z440,Z440⟩,⟨Z1589,Z5210,Z1589,Z1589⟩,⟨(R u107 Z2273 107),Z5598,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6478,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z775,Z4679,Z775,Z775⟩,⟨Z1761,Z5299,Z1761,Z1761⟩,⟨Z2451,Z5725,Z2451,Z2451⟩,⟨Z3424,Z6892,Z3424,Z3424⟩⟩,⟨⟨Z1053,Z4848,Z1053,Z1053⟩,⟨Z1925,(R Z5398 u90 90),Z1925,Z1925⟩,⟨Z2665,Z5902,Z2665,Z2665⟩,⟨Z3644,Z7153,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R Z7301 u80 80),(R u1 Z12 1)⟩,⟨Z1104,Z4893,Z1104,Z1104⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5430 u29 29) u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2761,(R Z6104 u75 75),Z2761,Z2761⟩⟩,⟨⟨(R u78 Z291 78),Z3877,(R Z7693 u28 28),(R u78 Z291 78)⟩,⟨(R Z1312 u28 28),(R Z5137 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2141,(R (R Z5528 u29 29) u93 93),Z2141,Z2141⟩,⟨(R u121 Z2958 121),(R Z6330 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z547,(R (R Z4379 u29 29) u93 93),Z547,Z547⟩,⟨(R Z1656 u80 80),(R (R Z5234 u29 29) u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2313,Z5636,Z2313,Z2313⟩,⟨Z3258,(R Z6550 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z859,Z4779,Z859,Z859⟩,⟨Z1829,(R (R (R Z5329 u29 29) u90 90) u93 93),Z1829,Z1829⟩,⟨(R (R Z2504 u80 80) u110 110),Z5762,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3501,Z6931,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R (R Z7447 u28 28) u80 80),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z5072 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5456,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2842,Z6156,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z330 71),Z4025,Z7769,(R u71 Z330 71)⟩,⟨Z1389,(R Z5167 u84 84),Z1389,Z1389⟩,⟨(R Z2188 u110 110),(R (R Z5549 u29 29) u93 93),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3020 57),Z6384,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4413 u29 29) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1703 65),Z5257,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2354 62),Z5664,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3318,Z6600,Z3318,Z3318⟩⟩,⟨⟨(R Z915 u90 90),Z4803,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1858 116),(R Z5350 u90 90),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2556,Z5788,Z2556,Z2556⟩,⟨Z3534,Z6988,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R Z7523 u28 28),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),(R Z5091 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u56 56),Z5483,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6214 u75 75),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4199 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5195 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2256,(R (R Z5576 u29 29) u93 93),Z2256,Z2256⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6434,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4528,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z5285,Z1746,Z1746⟩,⟨(R u107 Z2432 107),Z5697,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3380,Z6688,Z3380,Z3380⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z4825 u29 29) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1903,(R Z5374 u90 90),Z1903,Z1903⟩,⟨Z2632,Z5841,Z2632,Z2632⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R Z7592 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1223 120),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2089 57),(R (R Z5509 u29 29) u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),Z6272,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4272 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1601 u93 93),Z5215,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u107 Z2277 107),Z5604,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6494 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4751 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨Z2459,Z5730,Z2459,Z2459⟩,⟨Z3430,Z6896,Z3430,Z3430⟩⟩,⟨⟨Z1072,Z4854,Z1072,Z1072⟩,⟨Z1931,(R Z5403 u90 90),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6032,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3651,(R (R Z7197 u75 75) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z7340,(R u1 Z16 1)⟩,⟨Z1110,(R Z5058 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1984 7),Z5436,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2769 u118 118),Z6116,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R Z7735 u28 28),(R u7 Z306 7)⟩,⟨Z1358,(R Z5142 u84 84),Z1358,Z1358⟩,⟨Z2149,(R (R Z5534 u29 29) u93 93),Z2149,Z2149⟩,⟨(R u121 Z2962 121),(R Z6340 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4391 u29 29) u93 93),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u1 Z1663 1),Z5239,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2320,Z5641,Z2320,Z2320⟩,⟨Z3263,(R Z6556 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z875,(R (R (R Z4785 u29 29) u90 90) u93 93),Z875,Z875⟩,⟨Z1845,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1845,Z1845⟩,⟨(R u57 Z2512 57),Z5767,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,Z6952,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7464 u80 80),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5460,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2850 u56 56),(R (R Z6176 u75 75) u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z334,(R (R Z4127 u84 84) u90 90),Z7778,Z334⟩,⟨(R Z1393 u75 75),(R Z5173 u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2226 107),(R (R Z5561 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3033 57),Z6398,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4420 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1720,Z5262,Z1720,Z1720⟩,⟨(R u62 Z2365 62),Z5670,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3323,Z6632,Z3323,Z3323⟩⟩,⟨⟨Z922,Z4809,Z922,Z922⟩,⟨(R u68 Z1862 68),(R Z5356 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2581 u52 52),Z5821,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3563,(R Z6996 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R Z7530 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,(R Z5096 u84 84),Z1193,Z1193⟩,⟨(R u120 Z2064 120),Z5489,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2913 120),(R Z6224 u75 75),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4215,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1571,(R Z5200 u90 90),Z1571,Z1571⟩,⟨Z2260,(R (R Z5582 u29 29) u93 93),Z2260,Z2260⟩,⟨(R u116 Z3117 116),Z6452,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z720 7),Z4548,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,Z5290,Z1752,Z1752⟩,⟨Z2437,Z5707,Z2437,Z2437⟩,⟨Z3386,(R Z6884 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z4832,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z1911,(R Z5380 u90 90),Z1911,Z1911⟩,⟨(R u116 Z2640 116),Z5852,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3616,Z7107,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,Z7597,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z5115 u84 84),Z1235,Z1235⟩,⟨(R Z2105 u43 43),(R (R Z5514 u29 29) u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z2946 57),Z6292,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z470,(R Z4292 u90 90),Z470,Z470⟩,⟨(R Z1605 u93 93),Z5220,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2281,Z5610,Z2281,Z2281⟩,⟨(R u126 Z3203 126),Z6512,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4760 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨Z2469,Z5736,Z2469,Z2469⟩,⟨Z3445,(R Z6903 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z1076,Z4861,Z1076,Z1076⟩,⟨Z1945,(R Z5414 u90 90),Z1945,Z1945⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6052,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3661,(R Z7208 u75 75),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R Z7403 u80 80),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),(R Z5062 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),Z5444,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),(R Z6130 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3885,(R Z7742 u28 28),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R Z5149 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2159,(R (R Z5538 u29 29) u93 93),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6356,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z588,(R (R Z4397 u29 29) u93 93),Z588,Z588⟩,⟨(R u1 Z1674 1),Z5243,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2336,Z5648,Z2336,Z2336⟩,⟨(R u126 Z3294 126),(R Z6568 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z882,(R Z4791 u90 90),Z882,Z882⟩,⟨(R u116 Z1850 116),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2538 121),Z5773,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,Z6965,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,Z7496,(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5466,Z2030,Z2030⟩,⟨(R u120 Z2855 120),(R Z6188 u75 75),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4143 u84 84),Z7808,(R u7 Z342 7)⟩,⟨Z1439,(R Z5178 u84 84),Z1439,Z1439⟩,⟨(R u107 (R Z2238 u75 75) 107),(R (R Z5566 u29 29) u93 93),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u121 Z3055 121),(R Z6409 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4473,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1728,Z5267,Z1728,Z1728⟩,⟨Z2409,Z5685,Z2409,Z2409⟩,⟨Z3337,Z6652,Z3337,Z3337⟩⟩,⟨⟨Z938,(R (R Z4815 u29 29) u93 93),Z938,Z938⟩,⟨Z1879,(R Z5362 u90 90),Z1879,Z1879⟩,⟨(R Z2586 u52 52),Z5828,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3569,(R Z7048 u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z3808,(R Z7568 u28 28),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1203,(R Z5101 u84 84),Z1203,Z1203⟩,⟨Z2071,Z5494,Z2071,Z2071⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6244,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4232,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1584,(R Z5204 u90 90),Z1584,Z1584⟩,⟨(R u107 Z2269 107),Z5591,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6464,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4587,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5294,Z1757,Z1757⟩,⟨Z2441,Z5712,Z2441,Z2441⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R Z1044 u29 29),Z4842,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1921,(R Z5392 u90 90),Z1921,Z1921⟩,⟨(R u116 Z2646 116),Z5859,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3635,(R Z7132 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3863,Z7637,(R Z269 u14 14)⟩,⟨(R u57 Z1250 57),(R Z5120 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),(R (R Z5519 u29 29) u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2950 121),(R Z6304 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z481,(R Z4312 u90 90),Z481,Z481⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5224 u29 29) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2286,Z5616,Z2286,Z2286⟩,⟨Z3231,Z6532,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z843 65),Z4769,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),(R Z5317 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2478 u64 64),Z5741,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩,⟨⟨Z1088,Z4867,Z1088,Z1088⟩,⟨Z1950,(R (R Z5420 u29 29) u93 93),Z1950,Z1950⟩,⟨Z2731,Z6068,Z2731,Z2731⟩,⟨Z3675,(R Z7219 u75 75),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R Z7260 u75 75),(R u1 Z7 1)⟩,⟨(R Z1101 u30 30),Z4888,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5426 u29 29) u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2745,Z6086,Z2745,Z2745⟩⟩,⟨⟨(R u78 Z288 78),Z3874,(R Z7688 u28 28),(R u78 Z288 78)⟩,⟨Z1296,(R Z5128 u84 84),Z1296,Z1296⟩,⟨(R u121 Z2128 121),(R (R Z5525 u29 29) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z6320 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4369 u29 29) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1653 u80 80),(R (R Z5230 u29 29) u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2300,Z5632,Z2300,Z2300⟩,⟨Z3254,(R Z6544 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z853 65),Z4776,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5326 u90 90),Z1819,Z1819⟩,⟨(R Z2501 u110 110),Z5749,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3491,Z6927,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7415 u80 80),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),(R Z5068 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5452,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2836,Z6150,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3996 u29 29) u93 93),(R Z7754 u28 28),(R u71 Z324 71)⟩,⟨Z1372,(R Z5156 u84 84),Z1372,Z1372⟩,⟨(R Z2183 u110 110),(R (R Z5545 u29 29) u93 93),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6368,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4405 u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u65 Z1698 65),Z5251,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2346 u110 110),Z5658,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6586,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4799 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1855,(R Z5345 u90 90),Z1855,Z1855⟩,⟨(R u121 Z2548 121),Z5779,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,Z6978,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,Z7517,(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),Z5472,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2865,(R Z6204 u75 75),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),(R Z4191 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1445 u84 84),(R Z5192 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2253,(R (R Z5572 u29 29) u93 93),Z2253,Z2253⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6424,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z705,Z4521,Z705,Z705⟩,⟨Z1740,Z5273,Z1740,Z1740⟩,⟨Z2429,Z5692,Z2429,Z2429⟩,⟨Z3375,Z6674,Z3375,Z3375⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z4821 u29 29) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1899,(R Z5368 u90 90),Z1899,Z1899⟩,⟨(R Z2611 u118 118),Z5837,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3577,Z7087,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z194,Z3825,(R Z7589 u28 28),Z194⟩,⟨(R u120 Z1212 120),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2076 120),Z5502,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2939 57),Z6260,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,(R (R (R Z4259 u29 29) u90 90) u93 93),Z450,Z450⟩,⟨Z1597,Z5211,Z1597,Z1597⟩,⟨(R u107 Z2274 107),Z5600,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 Z3181 62),Z6480,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨Z1762,Z5301,Z1762,Z1762⟩,⟨Z2454,Z5726,Z2454,Z2454⟩,⟨Z3425,Z6893,Z3425,Z3425⟩⟩,⟨⟨Z1056,Z4849,Z1056,Z1056⟩,⟨Z1927,(R Z5399 u90 90),Z1927,Z1927⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5910,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3645,Z7158,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z7322 u28 28),(R u1 Z13 1)⟩,⟨Z1105,Z4897,Z1105,Z1105⟩,⟨(R (R Z1976 u110 110) u118 118),Z5431,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2764,Z6108,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z293 78),Z3878,Z7708,(R u78 Z293 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5138 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2143,(R (R Z5530 u29 29) u93 93),Z2143,Z2143⟩,⟨(R u121 Z2959 121),(R Z6332 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z550,(R (R Z4380 u29 29) u93 93),Z550,Z550⟩,⟨(R Z1657 u80 80),Z5235,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2316,Z5637,Z2316,Z2316⟩,⟨Z3259,(R Z6552 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z864,Z4782,Z864,Z864⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R (R Z5330 u29 29) u90 90) u93 93),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R (R Z2506 u80 80) u110 110),Z5763,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3503,(R Z6934 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3756,(R (R Z7448 u28 28) u80 80),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1141 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5457,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2843,Z6160,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z331 71),Z4047,Z7771,(R u71 Z331 71)⟩,⟨(R Z1390 u75 75),(R Z5170 u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2216 107),(R (R Z5550 u29 29) u93 93),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3022 57),Z6386,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4415 u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1704 65),Z5258,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2356 62),Z5666,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3319,Z6608,Z3319,Z3319⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4805,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1859 68),(R Z5352 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2560,Z5817,Z2560,Z2560⟩,⟨Z3545,(R Z6992 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R Z7524 u28 28),(R u65 Z70 65)⟩,⟨Z1177,(R Z5092 u84 84),Z1177,Z1177⟩,⟨(R u120 Z2059 120),Z5486,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6216 u75 75),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z387,(R (R Z4200 u29 29) u93 93),Z387,Z387⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5196 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2257,(R (R Z5577 u29 29) u93 93),Z2257,Z2257⟩,⟨(R (R Z3094 u28 28) u64 64),Z6436,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4532,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,Z5286,Z1749,Z1749⟩,⟨(R u107 Z2433 107),Z5698,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3382,Z6690,Z3382,Z3382⟩⟩,⟨⟨Z971,Z4826,Z971,Z971⟩,⟨Z1905,(R Z5375 u90 90),Z1905,Z1905⟩,⟨(R Z2634 u52 52),Z5842,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,Z7099,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R Z7593 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),(R (R (R Z5111 u29 29) u84 84) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2091 57),(R (R Z5510 u29 29) u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2943 57),Z6276,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4284 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1602 u93 93),Z5216,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2278 107),Z5606,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3195 126),(R Z6496 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4752 u84 84) u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1768,Z5306,Z1768,Z1768⟩,⟨Z2461,Z5731,Z2461,Z2461⟩,⟨Z3433,Z6897,Z3433,Z3433⟩⟩,⟨⟨(R Z1073 u93 93),Z4855,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1933,(R Z5406 u90 90),Z1933,Z1933⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6036 u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3654,(R Z7203 u75 75),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R Z7356 u28 28),(R u1 Z17 1)⟩,⟨Z1114,(R (R (R Z5059 u29 29) u84 84) u93 93),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5437,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2770 u118 118),Z6118,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3882,(R Z7736 u28 28),(R u7 Z309 7)⟩,⟨Z1360,(R Z5144 u84 84),Z1360,Z1360⟩,⟨Z2151,(R (R Z5535 u29 29) u93 93),Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R Z6348 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4392 u29 29) u93 93),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u1 Z1666 1),Z5240,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2321,Z5642,Z2321,Z2321⟩,⟨(R u126 Z3291 126),(R Z6558 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z877,(R Z4787 u90 90),Z877,Z877⟩,⟨Z1846,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1846,Z1846⟩,⟨(R u57 Z2515 57),Z5768,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3510,Z6955,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7479 u80 80),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5462,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2852 120),(R Z6178 u75 75),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4128 u84 84) u90 90),Z7787,(R u7 Z336 7)⟩,⟨Z1426,(R Z5174 u84 84),Z1426,Z1426⟩,⟨(R u107 Z2232 107),(R (R Z5562 u29 29) u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3045 121),Z6400,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4421,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1723,Z5263,Z1723,Z1723⟩,⟨Z2401,Z5671,Z2401,Z2401⟩,⟨Z3325,Z6636,Z3325,Z3325⟩⟩,⟨⟨Z926,Z4812,Z926,Z926⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5357 u90 90),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R Z2582 u52 52),Z5822,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3564,(R Z6997 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,Z7539,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1194,(R Z5097 u84 84),Z1194,Z1194⟩,⟨Z2067,Z5490,Z2067,Z2067⟩,⟨(R u120 Z2914 120),(R Z6232 u75 75),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4221,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1572,(R Z5201 u90 90),Z1572,Z1572⟩,⟨Z2261,(R (R Z5583 u29 29) u93 93),Z2261,Z2261⟩,⟨Z3120,(R Z6454 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z722 7),Z4560,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,Z5291,Z1753,Z1753⟩,⟨(R u107 Z2438 107),Z5709,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z4834,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1914,(R Z5381 u90 90),Z1914,Z1914⟩,⟨(R u116 Z2642 116),Z5855,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3618,Z7123,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,Z7608,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5116 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5515 u29 29) u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2947 57),(R Z6294 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4300 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨Z2283,Z5611,Z2283,Z2283⟩,⟨(R u126 Z3206 126),Z6516,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4761 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R (R (R Z5313 u29 29) u90 90) u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2472,Z5737,Z2472,Z2472⟩,⟨Z3446,(R Z6905 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z1077,Z4862,Z1077,Z1077⟩,⟨Z1947,(R Z5417 u90 90),Z1947,Z1947⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6056,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3663,(R Z7210 u75 75),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7404 u80 80),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),(R Z5063 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1993 7),Z5446,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),(R Z6132 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3886,(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R Z5150 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2160,(R (R Z5540 u29 29) u93 93),Z2160,Z2160⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6358,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4399 u29 29) u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),Z5245,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2339,Z5652,Z2339,Z2339⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6572,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z884,(R Z4792 u90 90),Z884,Z884⟩,⟨(R u68 Z1851 68),(R Z5340 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2541 121),Z5774,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z6967,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,(R Z7502 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1163 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z5467,Z2035,Z2035⟩,⟨(R u120 Z2856 120),(R Z6192 u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4168 u84 84),Z7834,(R u7 Z343 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5179 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 (R Z2239 u75 75) 107),(R (R Z5567 u29 29) u93 93),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4475,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1729,Z5269,Z1729,Z1729⟩,⟨Z2411,Z5686,Z2411,Z2411⟩,⟨Z3339,Z6656,Z3339,Z3339⟩⟩,⟨⟨Z940,(R (R Z4816 u29 29) u93 93),Z940,Z940⟩,⟨Z1885,(R Z5363 u90 90),Z1885,Z1885⟩,⟨(R u116 Z2589 116),Z5830,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3570,(R Z7077 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3820,(R Z7578 u28 28),(R u68 (R Z189 u67 67) 68)⟩,⟨(R Z1205 u56 56),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2072 120),Z5495,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2924 120),Z6248,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4240,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,(R Z5206 u90 90),Z1585,Z1585⟩,⟨(R u107 Z2270 107),Z5592,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6468,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4624,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5296,Z1758,Z1758⟩,⟨Z2443,Z5713,Z2443,Z2443⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨Z1046,Z4843,Z1046,Z1046⟩,⟨Z1922,(R Z5393 u90 90),Z1922,Z1922⟩,⟨(R u116 Z2647 116),Z5862,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3637,Z7140,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z270,Z3864,Z7639,Z270⟩,⟨(R u57 Z1251 57),(R Z5121 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5520 u29 29) u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2951 121),(R Z6308 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4313 u29 29) u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5225 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2287,Z5625,Z2287,Z2287⟩,⟨(R Z3232 u64 64),(R Z6534 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4770 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),(R Z5320 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2479 u64 64),Z5742,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩,⟨⟨Z1089,Z4883,Z1089,Z1089⟩,⟨Z1951,(R (R Z5421 u29 29) u93 93),Z1951,Z1951⟩,⟨Z2735,Z6076,Z2735,Z2735⟩,⟨Z3677,(R Z7223 u75 75),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R Z7283 u75 75),(R u1 Z9 1)⟩,⟨(R Z1102 u30 30),Z4889,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1973 u118 118),(R (R Z5427 u29 29) u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2757,Z6100,Z2757,Z2757⟩⟩,⟨⟨Z289,Z3875,(R Z7689 u28 28),Z289⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5131 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2136,(R (R Z5526 u29 29) u93 93),Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z6324 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4371 u29 29) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1654,(R (R Z5231 u29 29) u93 93),Z1654,Z1654⟩,⟨Z2304,Z5633,Z2304,Z2304⟩,⟨Z3255,(R Z6546 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z854 65),Z4777,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R (R (R Z5327 u29 29) u90 90) u93 93),Z1820,Z1820⟩,⟨(R (R Z2502 u80 80) u110 110),Z5752,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3498,Z6928,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R Z7419 u80 80),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z5069 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5453,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2838,Z6152,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z325 71),Z3997,(R Z7759 u28 28),(R u71 Z325 71)⟩,⟨Z1378,(R Z5165 u84 84),Z1378,Z1378⟩,⟨(R Z2185 u110 110),(R (R Z5546 u29 29) u93 93),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3018,Z6380,Z3018,Z3018⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4407 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1700 65),Z5254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2347,Z5659,Z2347,Z2347⟩,⟨(R u126 Z3306 126),Z6588,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4801,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1856 116),(R Z5346 u90 90),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2550 121),Z5782,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3530,Z6981,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,Z7518,(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),Z5481,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2866,(R Z6208 u75 75),Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4192 u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5193 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2254,(R (R Z5573 u29 29) u93 93),Z2254,Z2254⟩,⟨Z3071,Z6428,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),Z4523,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨Z2430,Z5694,Z2430,Z2430⟩,⟨Z3376,Z6678,Z3376,Z3376⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z4822 u29 29) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1900,(R Z5369 u90 90),Z1900,Z1900⟩,⟨Z2613,Z5838,Z2613,Z2613⟩,⟨Z3579,Z7088,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R Z7590 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2078,Z5505,Z2078,Z2078⟩,⟨(R u57 Z2940 57),Z6264,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,(R (R (R Z4260 u29 29) u90 90) u93 93),Z456,Z456⟩,⟨Z1598,Z5212,Z1598,Z1598⟩,⟨(R u107 Z2275 107),Z5601,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 Z3182 62),Z6484,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z778,Z4691,Z778,Z778⟩,⟨Z1763,Z5302,Z1763,Z1763⟩,⟨Z2455,Z5727,Z2455,Z2455⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩,⟨⟨Z1062,Z4852,Z1062,Z1062⟩,⟨Z1928,(R Z5401 u90 90),Z1928,Z1928⟩,⟨(R u116 Z2694 116),Z5950,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3647,Z7163,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7337,(R u1 Z14 1)⟩,⟨Z1107,Z4900,Z1107,Z1107⟩,⟨Z1977,Z5433,Z1977,Z1977⟩,⟨(R Z2766 u118 118),(R Z6110 u80 80),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z296,Z3879,(R Z7733 u28 28),Z296⟩,⟨Z1341,(R Z5140 u84 84),Z1341,Z1341⟩,⟨Z2145,(R (R Z5531 u29 29) u93 93),Z2145,Z2145⟩,⟨(R u121 Z2960 121),(R Z6334 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z553,(R (R Z4383 u29 29) u93 93),Z553,Z553⟩,⟨(R Z1658 u80 80),Z5236,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2318,Z5638,Z2318,Z2318⟩,⟨Z3260,(R Z6554 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z869,Z4783,Z869,Z869⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R (R Z5332 u29 29) u90 90) u93 93),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2507,Z5764,Z2507,Z2507⟩,⟨Z3505,(R Z6949 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3757,(R (R Z7449 u28 28) u80 80),Z35⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5458,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2848 u56 56),Z6166,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4121 u84 84),Z7772,(R u71 Z332 71)⟩,⟨(R Z1391 u75 75),(R Z5171 u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2220 107),(R (R Z5559 u29 29) u93 93),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3029 57),Z6390,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z638,(R (R Z4416 u29 29) u93 93),Z638,Z638⟩,⟨Z1706,Z5260,Z1706,Z1706⟩,⟨(R u62 Z2360 62),Z5667,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,Z6614,Z3321,Z3321⟩⟩,⟨⟨Z917,Z4806,Z917,Z917⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5353 u90 90),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2570,Z5818,Z2570,Z2570⟩,⟨Z3547,(R Z6993 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R Z7526 u28 28),(R u65 Z71 65)⟩,⟨Z1182,(R Z5094 u84 84),Z1182,Z1182⟩,⟨Z2061,Z5487,Z2061,Z2061⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6218 u75 75),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4207,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5197 u90 90),Z1553,Z1553⟩,⟨Z2258,(R (R Z5579 u29 29) u93 93),Z2258,Z2258⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6440,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4539,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,Z5287,Z1750,Z1750⟩,⟨(R u107 Z2434 107),Z5701,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3384,Z6700,Z3384,Z3384⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z4828,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1908,(R Z5376 u90 90),Z1908,Z1908⟩,⟨(R Z2635 u52 52),Z5845,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,Z7102,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R Z7594 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2093 57),(R (R Z5511 u29 29) u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2944 57),Z6280,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z463 u14 14),(R Z4288 u90 90),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R Z1603 u93 93),Z5217,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2279,Z5607,Z2279,Z2279⟩,⟨(R u126 Z3199 126),Z6500,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z783,(R (R (R Z4754 u29 29) u84 84) u93 93),Z783,Z783⟩,⟨Z1771,Z5308,Z1771,Z1771⟩,⟨Z2463,Z5732,Z2463,Z2463⟩,⟨Z3437,Z6898,Z3437,Z3437⟩⟩,⟨⟨(R Z1074 u93 93),Z4857,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1934,(R Z5407 u90 90),Z1934,Z1934⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6040,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3656,(R Z7204 u75 75),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z7364,(R u1 Z18 1)⟩,⟨Z1116,(R Z5060 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z5442,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2777 62),Z6120,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z310 7),Z3883,(R Z7737 u28 28),(R u7 Z310 7)⟩,⟨(R Z1362 u28 28),(R Z5146 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2154,(R (R Z5536 u29 29) u93 93),Z2154,Z2154⟩,⟨(R u121 Z2964 121),Z6350,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4393 u29 29) u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1668 1),Z5241,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2332,Z5643,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6560 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z879,(R Z4788 u90 90),Z879,Z879⟩,⟨(R u116 Z1847 116),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2518 57),Z5770,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,(R Z6961 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R Z7491 u28 28),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5463,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2853 120),(R Z6180 u75 75),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4135 u29 29) u84 84) u93 93),Z7799,(R u7 Z337 7)⟩,⟨Z1427,(R Z5176 u84 84),Z1427,Z1427⟩,⟨(R u107 Z2236 107),(R (R Z5564 u29 29) u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6404,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4453,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1724,Z5264,Z1724,Z1724⟩,⟨Z2403,Z5680,Z2403,Z2403⟩,⟨Z3326,Z6638,Z3326,Z3326⟩⟩,⟨⟨Z932,(R (R Z4813 u29 29) u93 93),Z932,Z932⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5358 u90 90),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R Z2584 u52 52),Z5824,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3566,Z7003,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3805,Z7542,(R u68 Z182 68)⟩,⟨Z1196,(R Z5098 u84 84),Z1196,Z1196⟩,⟨(R u120 Z2068 120),Z5492,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6236 u80 80),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u29 29),(R Z5202 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2262,(R (R Z5586 u29 29) u93 93),Z2262,Z2262⟩,⟨Z3124,(R Z6456 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z723 7),Z4572,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5292,Z1755,Z1755⟩,⟨(R u107 Z2439 107),Z5710,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3390,(R Z6886 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z1023,Z4838,Z1023,Z1023⟩,⟨Z1919,(R Z5390 u90 90),Z1919,Z1919⟩,⟨(R u116 Z2644 116),Z5856,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3619,(R Z7129 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z7611,Z247⟩,⟨(R u57 Z1244 57),(R Z5117 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),(R (R Z5516 u29 29) u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2948 57),(R Z6296 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4308 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1614,(R (R Z5222 u29 29) u93 93),Z1614,Z1614⟩,⟨Z2284,Z5612,Z2284,Z2284⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z6518,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4762 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5315 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2475 u64 64),Z5738,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3449,(R Z6906 u75 75),Z3449,Z3449⟩⟩,⟨⟨Z1079,Z4864,Z1079,Z1079⟩,⟨Z1948,(R (R Z5418 u29 29) u93 93),Z1948,Z1948⟩,⟨Z2719,Z6060,Z2719,Z2719⟩,⟨Z3670,(R Z7211 u75 75),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7406 u80 80),(R u65 Z23 65)⟩,⟨(R Z1127 u118 118),(R Z5065 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1995 7),Z5447,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6136,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3983,(R Z7744 u28 28),(R u71 Z320 71)⟩,⟨(R Z1366 u28 28),(R Z5151 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2161,(R (R Z5541 u29 29) u93 93),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R (R Z4400 u29 29) u93 93),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u65 Z1692 65),Z5247,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2342 u110 110),Z5653,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u126 Z3302 126),Z6576,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z887,(R Z4793 u90 90),Z887,Z887⟩,⟨(R u116 Z1852 116),(R Z5341 u90 90),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2542 121),Z5775,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,(R Z6972 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,Z7508,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1165 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z5468,Z2041,Z2041⟩,⟨(R u120 Z2859 120),(R (R Z6194 u28 28) u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4169 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5181 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R Z2240 u75 75) 107),(R (R Z5568 u29 29) u93 93),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u121 Z3057 121),(R Z6411 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4487,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1732,Z5270,Z1732,Z1732⟩,⟨(R Z2423 u43 43),Z5687,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3341,Z6660,Z3341,Z3341⟩⟩,⟨⟨Z942,(R (R Z4818 u29 29) u93 93),Z942,Z942⟩,⟨Z1888,(R Z5365 u90 90),Z1888,Z1888⟩,⟨(R u116 Z2590 116),Z5831,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3572,Z7083,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3821,Z7580,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1206 u56 56),(R (R (R Z5103 u29 29) u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2073 120),Z5497,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6252,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,(R Z5207 u90 90),Z1586,Z1586⟩,⟨(R u107 Z2271 107),Z5593,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6472,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4632,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z5297,Z1759,Z1759⟩,⟨(R u107 Z2444 107),Z5715,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3417,Z6890,Z3417,Z3417⟩⟩,⟨⟨(R Z1047 u29 29),Z4845,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1923,(R Z5396 u90 90),Z1923,Z1923⟩,⟨(R u116 Z2649 116),Z5865,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3641,Z7146,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z271 u14 14),Z3866,(R Z7644 u28 28),(R Z271 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5122 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5521 u29 29) u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2952 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4315 u29 29) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1634,(R (R Z5227 u29 29) u93 93),Z1634,Z1634⟩,⟨Z2294,Z5626,Z2294,Z2294⟩,⟨(R Z3233 u64 64),(R Z6536 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4772,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1808 107),(R Z5321 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2480 u64 64),Z5743,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,(R Z6922 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z1097 u30 30),Z4884,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1954,(R (R Z5423 u29 29) u93 93),Z1954,Z1954⟩,⟨Z2740,Z6080,Z2740,Z2740⟩,⟨Z3689,(R Z7227 u75 75),Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40222 ok40222)
