import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s41815 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457357) (lf 828755801064947750) (lf 155653)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 128658296356966) (lf 16040845519) (lf 16040845519)) (node (lf 132506789388489) (lf 8191327221019652587528) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 647215) (lf 3506553) (lf 972885284000301124) (lf 647215)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621101206) (lf 137998775910422) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 62129856716849) (lf 972854491232124940) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972959255) (lf 7822338307344378200092) (lf 5972959255) (lf 5972959255)) (node (lf 14161633475) (lf 125357211287616) (lf 14161633475) (lf 14161633475)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410315186392) (lf 1044917583901655062) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4362346513) (lf 136351656640566) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 8265123246295321624660) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772475619) (lf 7969660047360073564168) (lf 15772475619) (lf 15772475619)) (node (lf 3326235) (lf 855780690384781344) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 8191210143922015158310) (lf 2483101701)) (node (lf 16040583343) (lf 100067101294636) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 13355938164705535475754) (lf 7969660049559096819724) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5435957257) (lf 116558702215196) (lf 1071984267011932264) (lf 5435957257)) (node (lf 4093992987) (lf 8265105215404137693238) (lf 4093992987) (lf 4093992987)) (node (lf 66526426865737) (lf 1130496975293464602) (lf 66526426865737) (lf 66526426865737)) (node (lf 974947) (lf 693635711844433940) (lf 974947) (lf 974947))) (node (node (lf 120407194820755) (lf 9150539909450900865052) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747322053) (lf 119860189937736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 855766397270605846) (lf 17249018081) (lf 17249018081))) (node (node (lf 1315106069256880132) (lf 119860189937736) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416455883) (lf 9150666041026793046100) (lf 120410416455883) (lf 120410416455883)) (node (lf 15571132642) (lf 855758700152094728) (lf 15571132642) (lf 15571132642)) (node (lf 3227943) (lf 104458973855776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188989885118226436) (lf 3375461) (lf 7231979454286396899370) (lf 1188989885118226436)) (node (lf 1080969475564880044) (lf 7896161321232462676012) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400518164) (lf 1130531058946473992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194637) (lf 7969687071156861091852) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 8043555121041219354652) (lf 8560262132181328658494) (lf 12013723795)) (node (lf 4362592311) (lf 131953610063926) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930377) (lf 138000520839200) (lf 136904298930377) (lf 136904298930377)) (node (lf 1126035161941164210) (lf 6494019607249497178132) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 85837127663781805736230924) (lf 123155772080156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687899719) (lf 8265096220299510841420) (lf 56630687899719) (lf 56630687899719)) (node (lf 1008928926708973774) (lf 1130534361105285182) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3514795) (lf 84664811520026) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 1671244) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921869) (lf 136353804124246) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608643239) (lf 8560036922513145774088) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440955) (lf 127550328799264) (lf 3440955) (lf 3440955)))) (node (node (node (lf 81000834017453136398098436) (lf 3309935) (lf 7969903263730184568880) (lf 81000834017453136398098436)) (node (lf 1458324) (lf 9150593961442522431532) (lf 1458324) (lf 1458324)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192090831) (lf 7969759128750899150860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 7527136358968959959068) (lf 999917870841004102) (lf 1237015)) (node (lf 141300197744825) (lf 8412670166292385923136) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610379350219) (lf 16844898340) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577650871) (lf 1044916484390387732) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 8634103159368411021388) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025212121) (lf 1130531064315183192) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 8560262112390119358490) (lf 3244303) (lf 3244303))) (node (node (lf 26941055131661) (lf 1753174) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960038027404) (lf 125359358771296) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528037642343) (lf 7969849198544423469064) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 1044931877552914468) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 882806693175001126) (lf 548899)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 131957099724906) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117024664621465828) (lf 5682263784414951669772) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695889) (lf 3375485) (lf 118759604551750) (lf 1695889)) (node (lf 7010591510958326464662) (lf 109963377180726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 138001058545686) (lf 48934106603593) (lf 48934106603593)) (node (lf 13577312605488510992432) (lf 8560262104693537964044) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972860937) (lf 8412634117704157593628) (lf 5972860937) (lf 5972860937)) (node (lf 46734412161093) (lf 136352327729216) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 1130511270018580522) (lf 6241755165) (lf 6241755165)) (node (lf 1153058409375531192) (lf 828759098526138390) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (node (lf 127556839309448) (lf 8412724220483030745172) (lf 127556839309448) (lf 127556839309448)) (node (lf 15772442787) (lf 828744803935240200) (lf 15772442787) (lf 15772442787)) (node (lf 3490077) (lf 972874282441244704) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 972868784883286054) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698602707) (lf 137997836386312) (lf 14698602707) (lf 14698602707)) (node (lf 131407411962027) (lf 675616912335618060) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940489) (lf 125354795368476) (lf 8191237178713918963774) (lf 9731940489)) (node (lf 3422904347) (lf 9150548930943806783542) (lf 3422904347) (lf 3422904347)) (node (lf 6510288969) (lf 1130511268944838682) (lf 6510288969) (lf 6510288969)) (node (lf 679987) (lf 101165002129428) (lf 679987) (lf 679987))) (node (node (lf 119857237680274) (lf 8265123215508996046876) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111478853765) (lf 8855464086054305038408) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690001951) (lf 138002266783818) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248821441) (lf 8560145016600784257046) (lf 17248821441) (lf 17248821441))) (node (node (lf 1324087980348203042) (lf 128656283091016) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 129207314784459) (lf 8412724221582542372950) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892455) (lf 972852292208558088) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 107756837699616) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960827576452) (lf 3506533) (lf 8781505956480817807402) (lf 109960827576452)) (node (lf 1080969475564863632) (lf 9150539918246993887276) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 1130485979237498892) (lf 117112149942421) (lf 117112149942421)) (node (lf 7315497005) (lf 855760899175350284) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 8633850931400998748188) (lf 8781695118660283990078) (lf 7748434236364146507923)) (node (lf 105565935550638) (lf 8265042170506912530496) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454570696) (lf 16844898336) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023543) (lf 7231979442191768993812) (lf 2023543) (lf 2023543))) (node (node (lf 120956816408724) (lf 126454307012636) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027736546106405347394) (lf 8855392030659290234956) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1008928926440472734) (lf 1130534361507938372) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227913) (lf 84667093221402) (lf 3227913) (lf 3227913))) (node (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 59928551710733) (lf 9150593986731289870426) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407143526567) (lf 7969786148149640167432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244351) (lf 1071975465952673824) (lf 3244351) (lf 3244351)))) (node (node (node (lf 112711552868493) (lf 3457393) (lf 8781623053369664536624) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 137998641659924) (lf 52232641372183) (lf 52232641372183)) (node (lf 131407411994831) (lf 8560081960708442816524) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615985488019) (lf 8265006121918684200988) (lf 999917870841004112) (lf 100615985488019)) (node (lf 1153027620231119024) (lf 116561118134336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 120410684874907) (lf 138004279394340) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693419988264583272) (lf 6125012669280108625942) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819095707) (lf 136350985551916) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 126457528238156) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214564942040) (lf 5682227753418909384712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211543) (lf 4697915424) (lf 3211543) (lf 3211543))) (node (node (lf 33538393350181) (lf 128657491050586) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465227) (lf 131956428636256) (lf 5436465227) (lf 5436465227)) (node (lf 62129454227529) (lf 882780298453483528) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227975) (lf 104458302767140) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 972878685722574886) (lf 1597573)) (node (lf 11879702695) (lf 1917034) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 137998776573974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1117024664621449416) (lf 6272559594774731063308) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 113261375897744) (lf 3473789) (lf 111063023091786) (lf 113261375897744)) (node (lf 9076653869361651826838) (lf 8265060179407863906358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1130514567211335702) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419363505) (lf 675621313334919188) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 9150503880653881835548) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 112163608428616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853149) (lf 1130525563669954602) (lf 14832853149) (lf 14832853149)) (node (lf 892989) (lf 855785094336987158) (lf 892989) (lf 892989))) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 9150593983432754987092) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930162520133) (lf 675614716265152520) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277089) (lf 104465953177632) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8191327237512327004198) (lf 10000343173)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 138001058430984) (lf 14698569875) (lf 14698569875)) (node (lf 1126030764498763946) (lf 7969669056758351577100) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1204243) (lf 136349911810076) (lf 972881979022819390) (lf 1204243)) (node (lf 1414164371210584090) (lf 8412724203990356328502) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 119311441764553) (lf 1130522264061280282) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023635) (lf 81369229426708) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 8855419025868775440412) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 9150620998433449492552) (lf 125907840311429) (lf 125907840311429)) (node (lf 12913148743045081579550) (lf 138004682702958) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195139) (lf 7969876227838769135638) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912193109418018) (lf 116561923440716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053955576194228418) (lf 9150593984532266614870) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61029808365639) (lf 792708304429416456) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211569) (lf 1044942872669356064) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155085) (lf 3309929) (lf 855785096081817648) (lf 1155085)) (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856929839) (lf 972854491231813644) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10537312403) (lf 7084369465202851627036) (lf 972885277557784644) (lf 10537312403)) (node (lf 105015575691422) (lf 7896125303430559924288) (lf 105015575691422) (lf 105015575691422)) (node (lf 51133398212635) (lf 118755108257824) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986798679) (lf 8191210134026410508308) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 8412679180088710447180) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 138004682096710) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765))) (node (node (lf 95669055742114) (lf 136353669906516) (lf 95669055742114) (lf 95669055742114)) (node (lf 100344827939107644646129676) (lf 8634112174264247173210) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071984270166999206) (lf 101164197134344) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408193) (lf 101166210138148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112711552966797) (lf 3473779) (lf 104465953325118) (lf 112711552966797)) (node (lf 101717107957911) (lf 8855491092258906521644) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 138001058529300) (lf 119311441748119) (lf 119311441748119)) (node (lf 8855513644349823500462) (lf 101164465651724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117658348609682) (lf 8855301932278463594524) (lf 8781650096957661364312) (lf 117658348609682)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 9224362949183415074970) (lf 138001058676774) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141303956299961) (lf 101165136347158) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14966841503) (lf 112162400469046) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 131955086458956) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859683) (lf 6493884492663606050824) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 127550328438816) (lf 3326231) (lf 3326231))) (node (node (lf 11812577450) (lf 125359358771296) (lf 11812577450) (lf 11812577450)) (node (lf 5302214727) (lf 126459138850916) (lf 5302214727) (lf 5302214727)) (node (lf 13282196226605860044872) (lf 909801896486158344) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457353) (lf 1044939574134423588) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 106663500726404) (lf 3539285) (lf 7231979452087373643814) (lf 106663500726404)) (node (lf 12819226795) (lf 7084369473998944649260) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 138000521404464) (lf 1728595) (lf 1728595)) (node (lf 61030076801067) (lf 7231790286609372577804) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473613) (lf 94568469331996) (lf 130854232637520) (lf 3288473613)) (node (lf 16711688377) (lf 7896161326730020814902) (lf 16711688377) (lf 16711688377)) (node (lf 8120901719) (lf 1130534358420930582) (lf 8120901719) (lf 8120901719)) (node (lf 132507124957360) (lf 6125012668180596998164) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6107160603) (lf 8265096193911231774748) (lf 6107160603) (lf 6107160603)) (node (lf 125907571876035) (lf 116561655005256) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832804045) (lf 1130507971886301232) (lf 14832804045) (lf 14832804045)) (node (lf 2056413) (lf 972878684648833046) (lf 2056413) (lf 2056413))) (node (node (lf 15235113123) (lf 1572928) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094859710530) (lf 9150621005030519259220) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 107598678076773038304280644) (lf 693629114103578632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 12348686368) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 7969786166841337839658) (lf 13221666949)) (node (lf 132504104607917) (lf 8633995055385167888428) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400632900) (lf 1130514566271811592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315742821) (lf 7010456379322219577356) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403094675) (lf 7379472334386467536924) (lf 999903577189777470) (lf 10403094675)) (node (lf 4362575917) (lf 8634112154473037873206) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 16844619808) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056371) (lf 792714901499183124) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 8486511165991677591580) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 131954818023496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025162959) (lf 138001460625470) (lf 123710025162959) (lf 123710025162959)) (node (lf 3318163) (lf 972859988790345750) (lf 3318163) (lf 3318163))) (node (node (lf 100067236438178) (lf 125358016593996) (lf 100067236438178) (lf 100067236438178)) (node (lf 1679437) (lf 126458199326806) (lf 1679437) (lf 1679437)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359031) (lf 127550328717344) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9887797112474236461060) (lf 3457387) (lf 855780691592855600) (lf 9887797112474236461060)) (node (lf 12416606357) (lf 119858310889516) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 1130507969470382092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13503521126143666798638) (lf 828753600296828940) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117108525670533) (lf 8043600157037493141532) (lf 1071967769371164742) (lf 117108525670533)) (node (lf 1441187619047702576) (lf 8486421113790339317824) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955625001034) (lf 137999849668644) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16712130775) (lf 972858889278636052) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612447) (lf 116559775957036) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 8855419052257054507084) (lf 40136939708425) (lf 40136939708425)) (node (lf 12986944728738600517712) (lf 1130534361910591562) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 855768596293861402) (lf 3293453) (lf 3293453))) (node (node (lf 128654538793122) (lf 125358687682646) (lf 128654538793122) (lf 128654538793122)) (node (lf 121509793849485) (lf 128657491050586) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 1071957875511640072) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 972870983906312228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 918828892453707908) (lf 3408249) (lf 1071961177267748926) (lf 918828892453707908)) (node (lf 135802102669479) (lf 7379562420672666271798) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 137998642053140) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1974385) (lf 855760900383555596) (lf 1974385) (lf 1974385))) (node (node (lf 2214780949) (lf 7822320292945868685340) (lf 2214780949) (lf 2214780949)) (node (lf 6644359235) (lf 8634085138372831739968) (lf 6644359235) (lf 6644359235)) (node (lf 6241869909) (lf 1130514568285077542) (lf 6241869909) (lf 6241869909)) (node (lf 141303956185305) (lf 765694402843934742) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4362346525) (lf 125356540198966) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745161) (lf 8486466160781729382484) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504023779) (lf 5682263782215928414216) (lf 15504023779) (lf 15504023779)) (node (lf 3522841) (lf 972868784883023904) (lf 3522841) (lf 3522841))) (node (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9150666049822886068324) (lf 7449731143) (lf 7449731143)) (node (lf 136905372803303) (lf 909801896888844296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342667) (lf 999917870841004068) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 828759099599880230) (lf 286725)) (node (lf 3154468903) (lf 1867876) (lf 3154468903) (lf 3154468903)) (node (lf 130856783569098) (lf 9150666050922397696102) (lf 130856783569098) (lf 130856783569098)) (node (lf 136904835899593) (lf 8560262102494514708488) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1216014783430770704) (lf 3539321) (lf 1044942878038360132) (lf 1216014783430770704)) (node (lf 105015642742935) (lf 7527172402059630149686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 1130494776001740822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722695761) (lf 909804095912099852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972877321) (lf 7896125283639350624284) (lf 5972877321) (lf 5972877321)) (node (lf 15235375299) (lf 126456722931776) (lf 15235375299) (lf 15235375299)) (node (lf 6510321693) (lf 1130500274902138922) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410315186360) (lf 828753600967917590) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6510092321) (lf 1490998) (lf 6510092321) (lf 6510092321)) (node (lf 128107668906121) (lf 8634058127770183745620) (lf 128107668906121) (lf 128107668906121)) (node (lf 15504007363) (lf 8559955857719852957704) (lf 15504007363) (lf 15504007363)) (node (lf 3375389) (lf 882802288551657504) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 8560145025396877279270) (lf 4630585349)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1130485978969063432) (lf 14698586323) (lf 14698586323)) (node (lf 13355929156955920744490) (lf 8191020978444014092300) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 3288604689) (lf 117658213859356) (lf 882809985267433534) (lf 3288604689)) (node (lf 4228276267) (lf 8412679167994082541622) (lf 4228276267) (lf 4228276267)) (node (lf 5973385289) (lf 1130500273828397082) (lf 5973385289) (lf 5973385289)) (node (lf 974931) (lf 7969687075554907602964) (lf 974931) (lf 974931))) (node (node (lf 86871888846994) (lf 116558702215196) (lf 86871888846994) (lf 86871888846994)) (node (lf 125907840344261) (lf 9150593976835685220424) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690034775) (lf 1130534360165761072) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018049) (lf 855766397941694486) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348923200854310916) (lf 123158724870216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509478091) (lf 131955623329876) (lf 129206509478091) (lf 129206509478091)) (node (lf 127558718603460) (lf 882780298318970888) (lf 127558718603460) (lf 127558718603460)) (node (lf 3260711) (lf 972881979022753824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110510650499205) (lf 3391845) (lf 855777392386883626) (lf 110510650499205)) (node (lf 1080961229026328720) (lf 8265096202707324796972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307530437) (lf 1130534357481406472) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194605) (lf 76968230125580) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 8264916049926136627228) (lf 8781623061066245931070) (lf 14161207443)) (node (lf 4362592287) (lf 136351656640566) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905638600) (lf 16845832224) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 991349) (lf 7010555462912068419604) (lf 991349) (lf 991349))) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883331) (lf 8412670172889455689804) (lf 56630687883331) (lf 56630687883331)) (node (lf 8265145767599913156766) (lf 138001863278660) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 747682203089240090) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 8412724223781565628506) (lf 51132458688581) (lf 51132458688581)) (node (lf 135805726957799) (lf 6494019600652427411464) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506491) (lf 130849266335776) (lf 3506491) (lf 3506491)))) (node (node (node (lf 95117487743109) (lf 3342703) (lf 972874282441506864) (lf 95117487743109)) (node (lf 1507476) (lf 123156845821996) (lf 1507476) (lf 1507476)) (node (lf 48934106488855) (lf 1130534357749841932) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192090799) (lf 8560054939110678544396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838725143) (lf 7822284264148849655836) (lf 1044953867785797702) (lf 5838725143)) (node (lf 141300197744817) (lf 8486457142587358347328) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610245066955) (lf 138002265882660) (lf 122610245066955) (lf 122610245066955)) (node (lf 1117028512710705334) (lf 8191327227616722354196) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 8855464088253328293964) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345490649) (lf 1130531064717836382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260687) (lf 93461307228192) (lf 3260687) (lf 3260687))) (node (node (lf 59926672416811) (lf 123159932829786) (lf 59926672416811) (lf 59926672416811)) (node (lf 990904631520952460) (lf 126458870415456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454243913) (lf 8191210127429340741640) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342661) (lf 104465953177636) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1161964990027153412) (lf 3293521) (lf 101166210400294) (lf 1161964990027153412)) (node (lf 7449468967) (lf 1884262) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 136355146301546) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992019110461640) (lf 666609712812425228) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1433759) (lf 3391869) (lf 122058139484230) (lf 1433759)) (node (lf 9076653869361651925158) (lf 7822338321638029361206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 1130507970141470742) (lf 66526426882133) (lf 66526426882133)) (node (lf 13577312604388730732592) (lf 675621310113693716) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972959241) (lf 8486421093999130017820) (lf 5972959241) (lf 5972959241)) (node (lf 55530505183301) (lf 7822338331533634011208) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305051) (lf 138000118366250) (lf 15101305051) (lf 15101305051)) (node (lf 2056427) (lf 7010555464011580047382) (lf 2056427) (lf 2056427))) (node (node (lf 2617548835) (lf 117660629778496) (lf 2617548835) (lf 2617548835)) (node (lf 127557845983368) (lf 8486511196778003169364) (lf 127557845983368) (lf 127557845983368)) (node (lf 8634112179769926238370) (lf 7010438362724686807048) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522845) (lf 999895880608120864) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 8560199068592405823526) (lf 4630683653)) (node (lf 11216124826914795126800) (lf 7822320301741961707564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 131407411765419) (lf 6272568601973985820684) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 126454307012636) (lf 8560172060188781084734) (lf 11879456909)) (node (lf 1414164371881738282) (lf 117659958689846) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8120967257) (lf 137999044624410) (lf 8120967257) (lf 8120967257)) (node (lf 13651122103079349665842) (lf 855765297221861396) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 119857371898002) (lf 8412697168098940895260) (lf 119857371898002) (lf 119857371898002)) (node (lf 125907571875973) (lf 9150611991234194735176) (lf 125907571875973) (lf 125907571875973)) (node (lf 105784551419033653416149022) (lf 16845832272) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1157561459784024256) (lf 8781505945485701529622) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1324114368627269666) (lf 131954818023496) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 129207314768067) (lf 8486511197877514797142) (lf 129207314768067) (lf 129207314768067)) (node (lf 61029942616135) (lf 999873890375434248) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195179) (lf 107757508788256) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13422895236) (lf 3359079) (lf 972870983906541610) (lf 13422895236)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1130488178260787212) (lf 121510599237829) (lf 121510599237829)) (node (lf 1957999) (lf 882782497342226444) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 8855211860285916020764) (lf 107757508804676) (lf 1220629)) (node (lf 105565935550622) (lf 9150485886046581620800) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454554312) (lf 138002265882656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8121147495) (lf 855765297758978068) (lf 8121147495) (lf 8121147495))) (node (node (lf 120956816408716) (lf 128653330300956) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736550504451858498) (lf 9150539935839179931724) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1004422578034032798) (lf 138002265882694) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260681) (lf 84667764310042) (lf 3260681) (lf 3260681))) (node (node (lf 96218878664867) (lf 126458065109076) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 123159932829786) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941351) (lf 8781442887394336833544) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277119) (lf 1044957166320730144) (lf 3277119) (lf 3277119)))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 882809992917844030) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 125355869110316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 1130494775867523092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 131407411994799) (lf 855785093665898508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118209782145171) (lf 8412580074508629049372) (lf 1044953867785797712) (lf 118209782145171)) (node (lf 140750441922744) (lf 8265105220901695832128) (lf 140750441922744) (lf 140750441922744)) (node (lf 9224371956933029675210) (lf 138004682096676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1693419988264583256) (lf 7010456384819777716246) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966579355) (lf 1409068) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 8855491109851092566092) (lf 44535120437257) (lf 44535120437257)) (node (lf 140752589668572) (lf 630578716770140168) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227927) (lf 5369004064) (lf 3227927) (lf 3227927))) (node (node (lf 26941055082509) (lf 131956025983066) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 136354475212896) (lf 5436465223) (lf 5436465223)) (node (lf 66527500738633) (lf 882780299124572168) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260743) (lf 104458973855780) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 999900283486847014) (lf 1335443)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 137999045009434) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3506557) (lf 972888582535184458) (lf 1187857)) (node (lf 9076653868811560468630) (lf 8412634131997808754742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 137998776270870) (lf 6510288983) (lf 6510288983)) (node (lf 141303419314353) (lf 7969669061156398088212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1946378259) (lf 112160655638556) (lf 1946378259) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 7896161336625625464904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 1130531061228175402) (lf 15101305045) (lf 15101305045)) (node (lf 761917) (lf 882806692101259286) (lf 761917) (lf 761917))) (node (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 123159530176596) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930430971973) (lf 7969669054559328321544) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293473) (lf 107764488110112) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 8560262118987189125158) (lf 13221568645)) (node (lf 132503030849709) (lf 8043699245025388494892) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 1130507969201946632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126030764498567338) (lf 8559964867118130970636) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812111379) (lf 1277980) (lf 999903577189695550) (lf 1812111379)) (node (lf 532541) (lf 8486511180285328752694) (lf 532541) (lf 532541)) (node (lf 136903762043093) (lf 1130525562596212762) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023603) (lf 972858889278324756) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 9150566931048665137180) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377182341) (lf 126457259802696) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195735) (lf 1130511271360757822) (lf 123710025195735) (lf 123710025195735)) (node (lf 3219847) (lf 82468741365782) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360931) (lf 117661435084876) (lf 100617059360931) (lf 100617059360931)) (node (lf 1053962173398221003) (lf 123159664394326) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61029808365607) (lf 855758700152127496) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244337) (lf 5369282592) (lf 3244337) (lf 3244337)))) (node (node (node (lf 42333143965709) (lf 3359083) (lf 972878686393663536) (lf 42333143965709)) (node (lf 1466515) (lf 8634058105779951190060) (lf 1466515) (lf 1466515)) (node (lf 990910679573217476) (lf 1130496974353940492) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129856897071) (lf 855760899175383052) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670547) (lf 7527091322972686172188) (lf 1044942872669454404) (lf 117108525670547)) (node (lf 1581121) (lf 8043699256020504772672) (lf 1581121) (lf 1581121)) (node (lf 52232909905947) (lf 138003608223776) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798647) (lf 8560145015501272629268) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 105564659515436) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018337) (lf 138002265931850) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 7010510430214329516058) (lf 3195149) (lf 3195149))) (node (node (lf 1053937981860438178) (lf 1736788) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 100344827939109294114897932) (lf 8855473103149164445786) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1108013067185963174) (lf 101164197216264) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440961) (lf 855775192826560548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 774704907479523460) (lf 3506547) (lf 972881985465417790) (lf 774704907479523460)) (node (lf 105015777091751) (lf 128654404042796) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1130507970007253012) (lf 122610110881943) (lf 122610110881943)) (node (lf 1080995317913600174) (lf 972878683977744396) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117659959222418) (lf 9150449837458353291292) (lf 8781695132953935151192) (lf 117659959222418)) (node (lf 4765294659) (lf 119859653066816) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956382669815962) (lf 1130507971215212582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 855766396733489174) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999903581552459926) (lf 116560447045686) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333810761) (lf 136353133035596) (lf 57730333810761) (lf 57730333810761)) (node (lf 6913040483) (lf 7969624018563054534664) (lf 6913040483) (lf 6913040483)) (node (lf 3408153) (lf 101166210138144) (lf 3408153) (lf 3408153))) (node (node (lf 96768634470540) (lf 126458870415456) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 8855491123045232099428) (lf 6375989323) (lf 6375989323)) (node (lf 132506789404901) (lf 74772159971336) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162443) (lf 118753161953316) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 855775193363628070) (lf 1089541)) (node (lf 16040452267) (lf 7379517379178834346028) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 138001460928574) (lf 5839167571) (lf 5839167571)) (node (lf 61030076604459) (lf 666609715362562060) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 100066027552796) (lf 1044953873154637912) (lf 5435957261)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 137999044313114) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753663541424) (lf 7010456383720266088468) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 6107127827) (lf 8412670146501176623132) (lf 6107127827) (lf 6107127827)) (node (lf 117111747289283) (lf 8265105225299742343240) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832803997) (lf 138000521019440) (lf 14832803997) (lf 14832803997)) (node (lf 2105565) (lf 1044936278686892054) (lf 2105565) (lf 2105565))) (node (node (lf 1017911383730471075) (lf 112163608428616) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12175328519691929477186) (lf 126458065109076) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 107598678076773038304280612) (lf 8559982879317617229832) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 118759604551712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 8560081977201117233194) (lf 882786900221427845)) (node (lf 132503030833297) (lf 8855355984270085161004) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632852) (lf 137997836746760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7315742797) (lf 7231817308207136849932) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 7527046286976412385308) (lf 1044939574134571070) (lf 12013707411)) (node (lf 4362575901) (lf 9150620988537844842550) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 137999849668640) (lf 123709622493385) (lf 123709622493385)) (node (lf 1859795) (lf 855765297221894164) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477261) (lf 8634085118581622439964) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412670170696942895236) (lf 136352864600136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025162911) (lf 1130522266477199422) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 1044917583902015510) (lf 3350935) (lf 3350935))) (node (node (lf 126455515504802) (lf 126457528238156) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 128657222615126) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798918) (lf 747672309632122888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 111056043720736) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9887797121270329483268) (lf 3162479) (lf 7969849220534656024624) (lf 9887797121270329483268)) (node (lf 1507506) (lf 8412724198492798189612) (lf 1507506) (lf 1507506)) (node (lf 990910679573102740) (lf 137998105100300) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13503521126143398363182) (lf 7010510422517748121612) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295474325) (lf 8264961085922410414108) (lf 118753162035270) (lf 14295474325)) (node (lf 1441187619047702560) (lf 112163071557696) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765570287955625000986) (lf 138000118136868) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16712130743) (lf 1044916484390305812) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 117659287601196) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 119860458373196) (lf 48933703852103) (lf 48933703852103)) (node (lf 12986944728738600517664) (lf 138003608223824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326221) (lf 8191210137324945391642) (lf 3326221) (lf 3326221))) (node (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 131956025983066) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243941) (lf 7231979435594699227144) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 1044928579017981988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 253969) (lf 3424633) (lf 107764488126532) (lf 253969)) (node (lf 135802102669463) (lf 7822284278442500816950) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917878962176150) (lf 1130534358286712852) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 62129856946257) (lf 7969849200743446724620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675913) (lf 7896107269240841109532) (lf 1543675913) (lf 1543675913)) (node (lf 13624713411) (lf 8855446067257749012544) (lf 13624713411) (lf 13624713411)) (node (lf 6241869901) (lf 137999850012710) (lf 6241869901) (lf 6241869901)) (node (lf 141303956185273) (lf 792716001010810902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6509830173) (lf 126456051843126) (lf 6509830173) (lf 6509830173)) (node (lf 99135754527527676485877828) (lf 8855401042256591503444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772459235) (lf 666607513789169672) (lf 15772459235) (lf 15772459235)) (node (lf 3162395) (lf 999890383049900064) (lf 3162395) (lf 3162395))) (node (node (lf 3288719403) (lf 1835104) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 131956697071716) (lf 7449862223) (lf 7449862223)) (node (lf 132506789404873) (lf 7969903241739952013320) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 1044953867785797668) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 7010555472807673069606) (lf 548869)) (node (lf 4228243499) (lf 128658296356966) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 131956831289446) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905372803273) (lf 8781623031379431981064) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1302673) (lf 3187075) (lf 1071964475802632260) (lf 1302673)) (node (lf 135802505322647) (lf 7896107283534492270646) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1130496975025029142) (lf 1777753) (lf 1777753)) (node (lf 62129454063665) (lf 1044912086343876620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214764553) (lf 8043699236229295472668) (lf 2214764553) (lf 2214764553)) (node (lf 1017928978064244931) (lf 128655746220096) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6241820749) (lf 138001058709546) (lf 6241820749) (lf 6241820749)) (node (lf 1153058410315055288) (lf 7010510428015306260502) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 53330676293649) (lf 109964048269376) (lf 53330676293649) (lf 53330676293649)) (node (lf 127557845983428) (lf 8855419056655101018196) (lf 127557845983428) (lf 127557845983428)) (node (lf 15504007331) (lf 675614713043927048) (lf 15504007331) (lf 15504007331)) (node (lf 3391773) (lf 96761721258016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 7969876236634862157862) (lf 1409392645)) (node (lf 62126769446959) (lf 8486367059599694495788) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 13355938164155175485482) (lf 8559955859918876213260) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436088337) (lf 119857237147676) (lf 882809985938522174) (lf 5436088337)) (node (lf 4228276251) (lf 8486466144289054965814) (lf 4228276251) (lf 4228276251)) (node (lf 8120901717) (lf 138001058578458) (lf 8120901717) (lf 8120901717)) (node (lf 974899) (lf 81366276636692) (lf 974899) (lf 974899))) (node (node (lf 981871590655615122) (lf 8634040082585348653084) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 112713432342661) (lf 123158724870216) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690034767) (lf 138001461477438) (lf 53332690034767) (lf 53332690034767)) (node (lf 17248952545) (lf 7969849206241004863510) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 136353669906516) (lf 120410282221763) (lf 120410282221763)) (node (lf 15369781444) (lf 74771488571400) (lf 15369781444) (lf 15369781444)) (node (lf 3309863) (lf 999903577189629984) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9664798852) (lf 3424613) (lf 855777393057972266) (lf 9664798852)) (node (lf 8855301943827497320592) (lf 8634031084182186917932) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307530389) (lf 666609718516678668) (lf 119311307530389) (lf 119311307530389)) (node (lf 7315693645) (lf 747674506507845644) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 8560289153779092930622) (lf 12013756563)) (node (lf 11732417495893667069982) (lf 7822320312737077985344) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1117015867454570708) (lf 104461456883744) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 958565) (lf 855785094202769428) (lf 958565) (lf 958565))) (node (node (lf 121506572181645) (lf 8634112140179386712092) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 8486457149184428113996) (lf 56630687948871) (lf 56630687948871)) (node (lf 1008928926708973726) (lf 1130522266879852612) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178761) (lf 855768595756744730) (lf 3178761) (lf 3178761))) (node (node (lf 7181017131) (lf 119860995244116) (lf 7181017131) (lf 7181017131)) (node (lf 42336231399437) (lf 8634085152666482901082) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407277777063) (lf 7969759126551875895304) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 999917870841004064) (lf 3522875) (lf 3522875)))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 8191327243009885143088) (lf 95118293082253)) (node (lf 1499191) (lf 8634103141776224976940) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1130485979774369812) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192058063) (lf 7010555458514021908492) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5838921751) (lf 7896071240443822080028) (lf 8191327257303536304202) (lf 5838921751)) (node (lf 141300197695665) (lf 8855392024062220468288) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245066907) (lf 16844980260) (lf 122610245066907) (lf 122610245066907)) (node (lf 2039929) (lf 8560262109091584475156) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 128654404042796) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 9150611993433217990732) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153045214564942040) (lf 1130534363252768862) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293455) (lf 96760244764704) (lf 3293455) (lf 3293455))) (node (node (lf 33538124898341) (lf 125358956118106) (lf 33538124898341) (lf 33538124898341)) (node (lf 120960037978252) (lf 128657893703776) (lf 120960037978252) (lf 120960037978252)) (node (lf 66527500755017) (lf 8560145008904202862600) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162439) (lf 118759604551716) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 909828290939273254) (lf 1204357)) (node (lf 7449600047) (lf 131957099724906) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 136355548954736) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117020816129425608) (lf 666609713080860684) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695903) (lf 3416479) (lf 127555697705030) (lf 1695903)) (node (lf 9076653869361651925142) (lf 7896125297933001785398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 1130511268676403222) (lf 5973401685) (lf 5973401685)) (node (lf 141303419363561) (lf 828744804740546580) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261056276323024916) (lf 8633995046589074866204) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 55531042054213) (lf 8043699260418551283784) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (node (lf 2056411) (lf 7969786155846221561878) (lf 2056411) (lf 2056411))) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296242312) (lf 8634085149367948017748) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 1044931877552914464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3244383) (lf 8781559997477323096102) (lf 4630814725)) (node (lf 91882494649641645491191824) (lf 8265042159511796252716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 129207851638955) (lf 6493929530858903093260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 128653330300956) (lf 8781532989073698357310) (lf 11879456905)) (node (lf 1414164371881738266) (lf 8486484158687564480566) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 8120901705) (lf 1130514567479771162) (lf 8120901705) (lf 8120901705)) (node (lf 2056439) (lf 882786895388737556) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 125357748158536) (lf 125908377247941) (lf 125908377247941)) (node (lf 12913153249393756454942) (lf 138003206307928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162371) (lf 882787995034877974) (lf 3162371) (lf 3162371))) (node (node (lf 1324114369164140578) (lf 136352864600136) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8634058124478226456770) (lf 8634085150467459645526) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 61029942616103) (lf 1044909887320227848) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309867) (lf 972885277557686304) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13422952585) (lf 3457383) (lf 972870983906623530) (lf 13422952585)) (node (lf 450611) (lf 8265105209906579554348) (lf 450611) (lf 450611)) (node (lf 121510599237781) (lf 137998104789004) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856929895) (lf 76970511826956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5704425491) (lf 9150359765465805717532) (lf 972885277557702724) (lf 5704425491)) (node (lf 105565935485086) (lf 109964048269376) (lf 105565935485086) (lf 105565935485086)) (node (lf 1794139) (lf 7852392480) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 855765298430066708) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 131951865233436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504854519879) (lf 116561923440716) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1843297) (lf 16844980294) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 972862187813208090) (lf 3293449) (lf 3293449))) (node (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947140) (lf 9150612001129799385178) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1108016365787996386) (lf 855785093397463048) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3350935) (lf 1071978764487606304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479093893) (lf 3359091) (lf 104465953243198) (lf 112710479093893)) (node (lf 105015777091763) (lf 8634112148975479734316) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151126) (lf 1130496974890811412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1080995317913796814) (lf 882806691430170636) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118209782210711) (lf 8486367050803601473564) (lf 1071975465952673872) (lf 118209782210711)) (node (lf 140750441922736) (lf 8412679173491640680512) (lf 140750441922736) (lf 140750441922736)) (node (lf 9224371956933029675162) (lf 1130496976098770982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693419988130267224) (lf 8191048005539336503318) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12819095703) (lf 105565330604086) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745221) (lf 128656551526476) (lf 57730333745221) (lf 57730333745221)) (node (lf 140752589668568) (lf 630578717038575624) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277079) (lf 118753161674784) (lf 3277079) (lf 3277079))) (node (node (lf 97318390292621) (lf 136354072559706) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8855473108646722584676) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642313) (lf 7969876220142187741192) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 972881979022753828) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1044936279760633894) (lf 1597587)) (node (lf 16040468655) (lf 1966192) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 16845283360) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 61030211084331) (lf 828743704692031500) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1140957193) (lf 3539325) (lf 118759604551760) (lf 1140957193)) (node (lf 12953526455) (lf 8486421108292781178934) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 1130525562327777302) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753663541480) (lf 8559964871516177481748) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 50029725442067) (lf 7896161312436369653788) (lf 50029725442067) (lf 50029725442067)) (node (lf 112713432342723) (lf 8265096218100487585864) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305037) (lf 1130534359763107882) (lf 15101305037) (lf 15101305037)) (node (lf 1711431637323710524) (lf 101165136658454) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15235080355) (lf 128655746220096) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 9150611997831264501844) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731139018789) (lf 8559964864919107715080) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 12348604448) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 8781623047872106397734) (lf 10000375941)) (node (lf 132504104607919) (lf 8265060173910305767468) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 1130511267736879112) (lf 1744981) (lf 1744981)) (node (lf 1126029114627145898) (lf 693631310845132812) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1812127763) (lf 6715389547731715719196) (lf 1044939574134489150) (lf 1812127763)) (node (lf 499757) (lf 123157516910646) (lf 499757) (lf 499757)) (node (lf 123709622509769) (lf 1130531060154433562) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056419) (lf 1044916484389994516) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 128656283091016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025195727) (lf 138001460543550) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 972859988790263830) (lf 3227907) (lf 3227907))) (node (node (lf 127005875298467) (lf 119860458373196) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995074) (lf 125358687682646) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 65428391780423) (lf 972852292208590856) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309873) (lf 118753161953312) (lf 3309873) (lf 3309873)))) (node (node (node (lf 42334217805837) (lf 3391851) (lf 7231979457584931782704) (lf 42334217805837)) (node (lf 12282388643) (lf 8855419034664868462636) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217428) (lf 1130500272888872972) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 61030076833839) (lf 972854491231846412) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295408787) (lf 7822239228152575868956) (lf 8560262135479863541828) (lf 14295408787)) (node (lf 35738356260897) (lf 8265060184905422045248) (lf 35738356260897) (lf 35738356260897)) (node (lf 52232909840411) (lf 138004279394336) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986667575) (lf 8781505944386189901844) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 109962706092076) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 8265123241897275113548) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332689952801) (lf 1130525565817438282) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 855785094605422618) (lf 3244301) (lf 3244301))) (node (node (lf 128654538801323) (lf 119861129461846) (lf 128654538801323) (lf 128654538801323)) (node (lf 121509793849541) (lf 126458467762266) (lf 121509793849541) (lf 121509793849541)) (node (lf 1108016365787996326) (lf 972878683709308936) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473729) (lf 792726996127137828) (lf 3473729) (lf 3473729)))) (node (node (node (lf 918820095555379332) (lf 3252619) (lf 999903583229689918) (lf 918820095555379332)) (node (lf 105015777091735) (lf 131952938975276) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 137998641971220) (lf 135804250415255) (lf 135804250415255)) (node (lf 1080995317645164718) (lf 7231979437793722482700) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117659959279767) (lf 105563585773596) (lf 117659959279767) (lf 117659959279767)) (node (lf 5033730115) (lf 8412724209487914467392) (lf 5033730115) (lf 5033730115)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 972859988789952534) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528793629) (lf 117659958689846) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852041) (lf 8265105231896812109908) (lf 48933703852041) (lf 48933703852041)) (node (lf 7181475939) (lf 8559919828922833928200) (lf 7181475939) (lf 7181475939)) (node (lf 3424537) (lf 882796790993436704) (lf 3424537) (lf 3424537))) (node (node (lf 11611226252) (lf 128657893703776) (lf 11611226252) (lf 11611226252)) (node (lf 7449731147) (lf 9150639028225121796196) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 972852292208869384) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195211) (lf 118753162035236) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 872488965) (lf 3408215) (lf 855775194034716710) (lf 872488965)) (node (lf 12819226791) (lf 8264961094718503436332) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 138002266234954) (lf 6107603027) (lf 6107603027)) (node (lf 58830516477995) (lf 7453151215494289850380) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 109961632350236) (lf 1071975470918910040) (lf 2214731785)) (node (lf 4228358187) (lf 116560447045686) (lf 4228358187) (lf 4228358187)) (node (lf 66526963769429) (lf 137999044345882) (lf 66526963769429) (lf 66526963769429)) (node (lf 140753663492272) (lf 7231817312605183361044) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 10404368998033204142098) (lf 8486457122796149047324) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 125907840311491) (lf 9150548940839411433544) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (node (lf 17181917404) (lf 1071957876451164182) (lf 17181917404) (lf 17181917404))) (node (node (lf 1315075282931302404) (lf 116561655005256) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12175328519692063694914) (lf 8855491114249139077204) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 128108474425541) (lf 74769206870024) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162407) (lf 127555697704992) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3514795) (lf 855785095679164458) (lf 1122313)) (node (lf 132504104607889) (lf 9150503889449974857772) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974708232082422267924) (lf 1130522262853320712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7315742765) (lf 693631313126834188) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 1071961172301447230) (lf 14161191059)) (node (lf 4094009373) (lf 126456051843126) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930389) (lf 138000118136864) (lf 136904298930389) (lf 136904298930389)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663781805736280084) (lf 8855446047466539712540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172895966150788) (lf 7896161338824648720460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610245099727) (lf 1130525565012131902) (lf 122610245099727) (lf 122610245099727)) (node (lf 3449251) (lf 8560262110191096102934) (lf 3449251) (lf 3449251))) (node (node (lf 126456052375714) (lf 131955086458956) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132727140427) (lf 9150666042126304673878) (lf 51132727140427) (lf 51132727140427)) (node (lf 108203214782563847118798886) (lf 747672310303211528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 118753162035232) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9887797121271134814221) (lf 3244399) (lf 8560145030894435418160) (lf 9887797121271134814221)) (node (lf 12349489300) (lf 8486511174787770613804) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 13503516619794991923246) (lf 8560036924712169029644) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408773) (lf 8412535038512355262492) (lf 122052099571782) (lf 14295408773)) (node (lf 1441187618913386528) (lf 7896161332227578953792) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765570287955624935450) (lf 138000520839204) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16577781975) (lf 909808493958610964) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 119858310889516) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 8634085144969901506636) (lf 57729796874311) (lf 57729796874311)) (node (lf 12986944728738332016672) (lf 138004279394384) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162383) (lf 8560145018799807512602) (lf 3162383) (lf 3162383))) (node (node (lf 26941055131685) (lf 131955757547606) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960038027460) (lf 136354072559706) (lf 120960038027460) (lf 120960038027460)) (node (lf 66527500755045) (lf 855758700689211400) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 855780690384781348) (lf 3178821) (lf 3178821)))) (node (node (node (lf 385055) (lf 3449251) (lf 909834889216999492) (lf 385055)) (node (lf 105015642841255) (lf 7896071254737473241142) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 1130488178931875862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856913489) (lf 8191210129628363997196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972877333) (lf 8633977032190565351452) (lf 5972877333) (lf 5972877333)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 6241869853) (lf 1130525563401519142) (lf 6241869853) (lf 6241869853)) (node (lf 141303956054201) (lf 855766396733521942) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 53328528777233) (lf 128655075131446) (lf 53328528777233) (lf 53328528777233)) (node (lf 128107668906181) (lf 9150548947436481200212) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369789635) (lf 828743704423596040) (lf 15369789635) (lf 15369789635)) (node (lf 3195163) (lf 1044926379994693664) (lf 3195163) (lf 3195163))) (node (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 136354743648356) (lf 14966972619) (lf 14966972619)) (node (lf 136904835915977) (lf 972852292208951304) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 1071975465952673828) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286739) (lf 3211601) (lf 855785095410728998) (lf 286739)) (node (lf 7449468971) (lf 131956831289446) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 136354877866086) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052579048063176) (lf 5534689831825006821388) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1433745) (lf 3219847) (lf 12348686406) (lf 1433745)) (node (lf 135801968320663) (lf 8265042165009354391606) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1130500273559961622) (lf 53332287348821) (lf 53332287348821)) (node (lf 13577312605488510992464) (lf 8191327223218675843084) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959253) (lf 8265060165114212745244) (lf 5972959253) (lf 5972959253)) (node (lf 1613893) (lf 131954281152576) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1130507971483648042) (lf 6241820701) (lf 6241820701)) (node (lf 1121531562716496056) (lf 6494019608349008805910) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 87046201075363972919820304) (lf 112163071557696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118760746287240) (lf 119860995244116) (lf 118760746287240) (lf 118760746287240)) (node (lf 15772442819) (lf 6493929528659879837704) (lf 15772442819) (lf 15772442819)) (node (lf 3440925) (lf 96762392346656) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 909818389160575014) (lf 2483134469)) (node (lf 62126769446957) (lf 9150449846254446313516) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 137997836353544) (lf 14295916691) (lf 14295916691)) (node (lf 131407411962059) (lf 8781316788803793485836) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436219409) (lf 123155772080156) (lf 7969876249829001691198) (lf 5436219409)) (node (lf 4228210715) (lf 8855401025763917086774) (lf 4228210715) (lf 4228210715)) (node (lf 66526963769417) (lf 1130507970409906202) (lf 66526963769417) (lf 66526963769417)) (node (lf 811091) (lf 747678904554356756) (lf 811091) (lf 811091))) (node (node (lf 119857371906203) (lf 117658213859356) (lf 119857371906203) (lf 119857371906203)) (node (lf 125908377215173) (lf 8486529204579442917448) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690034719) (lf 16845832262) (lf 53332690034719) (lf 53332690034719)) (node (lf 17248952513) (lf 8191210135125922136086) (lf 17248952513) (lf 17248952513))) (node (node (lf 56628540137507) (lf 126457259802696) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206375243971) (lf 119861129461846) (lf 129206375243971) (lf 129206375243971)) (node (lf 15571132612) (lf 74772159660040) (lf 15571132612) (lf 15571132612)) (node (lf 3326247) (lf 1044939574134423584) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109960827576452) (lf 3457381) (lf 7969849217236121141290) (lf 109960827576452)) (node (lf 1080969475564880016) (lf 8855392013067104190508) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510330785941) (lf 1130484879725854732) (lf 121510330785941) (lf 121510330785941)) (node (lf 7315693613) (lf 101164465258508) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 8781650082664010203198) (lf 14161240211)) (node (lf 864796144030826654) (lf 7896107289032050409536) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117012018962530504) (lf 138001460477984) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 958549) (lf 972878684514615316) (lf 958549) (lf 958549))) (node (node (lf 86321998758028) (lf 9150620974244193681436) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027664488512367419458) (lf 8634031101774372962380) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1008928926708908190) (lf 1130525565414785092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211529) (lf 882790193923620890) (lf 3211529) (lf 3211529))) (node (node (lf 7181033515) (lf 123159530176596) (lf 7181033515) (lf 7181033515)) (node (lf 51132458688525) (lf 8855446081551400173658) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805324288167) (lf 7010555456314998652936) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162431) (lf 1044953867785797664) (lf 3162431) (lf 3162431)))) (node (node (node (lf 112710479126669) (lf 3408241) (lf 8560262124484747264048) (lf 112710479126669)) (node (lf 34638307581975) (lf 8855464070661142249516) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 1130488178797658132) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192058031) (lf 7969786150348663422988) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291965458) (lf 8043645193033766928412) (lf 8781695125257353756746) (lf 10256777044239291965458)) (node (lf 106115624272048) (lf 9150539929242110165056) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245001371) (lf 138003608223780) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466164312) (lf 693636808134836246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579287) (lf 131952938975276) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 125358016593996) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709958095064) (lf 5460866824533992112136) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326223) (lf 107756703219744) (lf 3326223) (lf 3326223))) (node (node (lf 24741897609229) (lf 126458467762266) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 66528037642341) (lf 8781505937789120135176) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211591) (lf 882809985133166628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 101166210482214) (lf 1335429)) (node (lf 11879702699) (lf 136355146301546) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487368) (lf 137997837049864) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1117024664621465800) (lf 6124985642184786214924) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1695919) (lf 3441021) (lf 130854232637510) (lf 1695919)) (node (lf 9076626847213796245654) (lf 8043699250522946633782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 137998776188950) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192074417) (lf 7010438369321756573716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261056276323008520) (lf 8855355975473992138780) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55531042086981) (lf 8265060189303468556360) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853197) (lf 138000118448170) (lf 14832853197) (lf 14832853197)) (node (lf 893021) (lf 8560081966206000955414) (lf 893021) (lf 893021))) (node (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8855446078252865290324) (lf 1663051) (lf 1663051)) (node (lf 57731139264581) (lf 675614715594063880) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211553) (lf 1071953475719790624) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 972868784883367974) (lf 9463472261)) (node (lf 11216124835161333678096) (lf 109962706092076) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 1130500272620437512) (lf 14698569923) (lf 14698569923)) (node (lf 1126030764498763978) (lf 7010438364923710062604) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 96766755176584) (lf 131951865233436) (lf 104458973921342) (lf 96766755176584)) (node (lf 1414163271698956314) (lf 119858981978166) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 123709622509781) (lf 137999044706330) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023651) (lf 81368558338068) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 8634058096983858167836) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 8855473093253559795784) (lf 117111747289221) (lf 117111747289221)) (node (lf 12913153249393488019486) (lf 138003608961118) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3187075) (lf 882787995705966614) (lf 3187075) (lf 3187075))) (node (node (lf 1324114369164197927) (lf 1638472) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 981897982156300482) (lf 8855446079352376918102) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 57731273252903) (lf 765686706262540296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 999906875724562464) (lf 3178801) (lf 3178801)))) (node (node (node (lf 109960827576452) (lf 3228009) (lf 8560262121186212380714) (lf 109960827576452)) (node (lf 1499315) (lf 9150548925446248644652) (lf 1499315) (lf 1499315)) (node (lf 119311307415701) (lf 137998104821772) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856929871) (lf 76971182915596) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5704491029) (lf 94568469331996) (lf 1044942872669372484) (lf 5704491029)) (node (lf 864796144030826654) (lf 7822338327135587500096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52233044189211) (lf 16844980256) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147447) (lf 7969849205141493235732) (lf 8121147447) (lf 8121147447))) (node (node (lf 120956816359564) (lf 136349911810076) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736550504854511682) (lf 8265105227498765598796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 53332690051153) (lf 138003608223814) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326217) (lf 1071941381091754010) (lf 3326217) (lf 3326217))) (node (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939109294114947084) (lf 125358956118106) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266394278) (lf 882806691161735176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375425) (lf 1071984262045827104) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552835717) (lf 3391859) (lf 909831590682116158) (lf 112711552835717)) (node (lf 101717107957927) (lf 126455380754476) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110882003) (lf 1130500273425743892) (lf 122610110882003) (lf 122610110882003)) (node (lf 1080995317913796782) (lf 909828289194442764) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100066162565266) (lf 8633941003393546321948) (lf 8560289168072744091736) (lf 100066162565266)) (node (lf 140750441873584) (lf 117660629778496) (lf 140750441873584) (lf 140750441873584)) (node (lf 9224371956933029609626) (lf 1130500274633703462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956300009) (lf 747680004065984534) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 9150666036628746534988) (lf 48933166948361) (lf 48933166948361)) (node (lf 140752589652184) (lf 6272523563778688778248) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293463) (lf 122052099211296) (lf 3293463) (lf 3293463))) (node (node (lf 96768634470540) (lf 1785946) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 13282160193960349040712) (lf 8560172030501967134728) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342663) (lf 999903577189629988) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1071957877524906022) (lf 1597603)) (node (lf 11745452199) (lf 2031736) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 138000118751274) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 59930564976683) (lf 7010429357724455305228) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731789) (lf 3383707) (lf 127555697705040) (lf 2214731789)) (node (lf 16711622839) (lf 112162400469046) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 1130531059885998102) (lf 5973401673) (lf 5973401673)) (node (lf 1153054011731804336) (lf 693635708891643924) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6107144219) (lf 8043735265026314502172) (lf 6107144219) (lf 6107144219)) (node (lf 117111478853827) (lf 9150539933640156676168) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101304989) (lf 138001058758704) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 101165136740374) (lf 2105595) (lf 2105595))) (node (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500821782594) (lf 125358553464916) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 59930162274341) (lf 693629111553441800) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195173) (lf 111063023042592) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 7010555475006696325162) (lf 13221601413)) (node (lf 106114751766673) (lf 8412634126500250615852) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 137997836664840) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194667) (lf 6125012663782550487052) (lf 7584194667) (lf 7584194667))) (node (node (lf 10134659219) (lf 7084324429206577840156) (lf 972881979022901310) (lf 10134659219)) (node (lf 499741) (lf 125356540198966) (lf 499741) (lf 499741)) (node (lf 136904298930391) (lf 1130534358689366042) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056403) (lf 765693303332306964) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 8412724189696705167388) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 9150666034429723279432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195679) (lf 1130514569895690302) (lf 123710025195679) (lf 123710025195679)) (node (lf 3252619) (lf 1044917583901933590) (lf 3252619) (lf 3252619))) (node (node (lf 127005875364007) (lf 123158993305676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 9150621006130030886998) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 65428391780391) (lf 1044909887320260616) (lf 65428391780391) (lf 65428391780391)) (node (lf 3326257) (lf 122052099489824) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9887652997286160605188) (lf 3441003) (lf 855780690921766960) (lf 9887652997286160605188)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 138001058463756) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 110620845065368920025317422) (lf 1044912086343516172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 7896026204447548293148) (lf 1044946171204288582) (lf 10537312389)) (node (lf 35738356162593) (lf 8412634137495366893632) (lf 35738356162593) (lf 35738356162593)) (node (lf 50033349713947) (lf 138004682096672) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130791) (lf 7969876226739257507860) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 112161729380396) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 8412697194487219961932) (lf 57729259987013) (lf 57729259987013)) (node (lf 53332287299617) (lf 1130531063375659082) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 972878684917268506) (lf 3260685) (lf 3260685))) (node (node (lf 128654404575394) (lf 123159664394326) (lf 128654404575394) (lf 128654404575394)) (node (lf 112713566560397) (lf 8855491117547673960538) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108016365720846502) (lf 1044936277747367944) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506497) (lf 855777391849848868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 918828891648401540) (lf 3375481) (lf 1044939579503476798) (lf 918828891648401540)) (node (lf 101717107859607) (lf 136350985551916) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 1130514567077117972) (lf 135804653068439) (lf 135804653068439)) (node (lf 1076488969238724782) (lf 855760899712466956) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963870386419851410) (lf 7527172387765978988572) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 5033746499) (lf 8486511185782886891584) (lf 5033746499) (lf 5033746499)) (node (lf 6510321755) (lf 137999849930790) (lf 6510321755) (lf 6510321755)) (node (lf 136905775325369) (lf 1044917583901622294) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 53330676293663) (lf 123157516910646) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874249) (lf 8412679184486756958292) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181492323) (lf 5534689829625983565832) (lf 7181492323) (lf 7181492323)) (node (lf 3490073) (lf 91264163037216) (lf 3490073) (lf 3490073))) (node (node (lf 11812577420) (lf 131956428636256) (lf 11812577420) (lf 11812577420)) (node (lf 6375989319) (lf 128658162139236) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659657) (lf 1044909887320539144) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244363) (lf 127550328799268) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 7969849215037097885734) (lf 1409359877)) (node (lf 16040452263) (lf 9150404810258172526636) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1130480481410842632) (lf 6107619411) (lf 6107619411)) (node (lf 13355938164705535475786) (lf 666609716033650700) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3288473609) (lf 112160655638556) (lf 1071978769453793374) (lf 3288473609)) (node (lf 4228358171) (lf 8043744286519220420662) (lf 4228358171) (lf 4228358171)) (node (lf 6510288981) (lf 1130494776270176282) (lf 6510288981) (lf 6510288981)) (node (lf 974965) (lf 693635711173345300) (lf 974965) (lf 974965))) (node (node (lf 120407060603027) (lf 8634031075386093895708) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 117661166649416) (lf 125908377182403) (lf 125908377182403)) (node (lf 8265136760400524181660) (lf 138000521101360) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249018097) (lf 7231979443291280621590) (lf 17249018097) (lf 17249018097))) (node (node (lf 10773348923200854310916) (lf 117661166649416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813212455107) (lf 128657088397396) (lf 113813212455107) (lf 113813212455107)) (node (lf 127558718603460) (lf 101164196823048) (lf 127558718603460) (lf 127558718603460)) (node (lf 3211559) (lf 130854232637472) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899020805) (lf 3539297) (lf 972878685991010346) (lf 4899020805)) (node (lf 864788446912544912) (lf 112161729380396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 1130525561388253192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194661) (lf 693631313797922828) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 7895981168451274506268) (lf 8191327250706466537534) (lf 10403111059)) (node (lf 1564735) (lf 128655075131446) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 96764875374624) (lf 136903762026697) (lf 136903762026697)) (node (lf 1728691) (lf 7010510426915794632724) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663781805736280076) (lf 9150593952646429409308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172896167501956) (lf 8043735291414593568844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122610245099679) (lf 1130531062570352702) (lf 122610245099679) (lf 122610245099679)) (node (lf 3482023) (lf 8781623039076013375510) (lf 3482023) (lf 3482023))) (node (node (lf 126456052433063) (lf 136353133035596) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928820162635) (lf 131955757547606) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407277777123) (lf 7969741112153366380552) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391803) (lf 122052099571744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9887797121271134789636) (lf 3285391) (lf 972874282441424944) (lf 9887797121271134789636)) (node (lf 12349489300) (lf 8855446056262632734764) (lf 12349489300) (lf 12349489300)) (node (lf 52232775721031) (lf 137998105182220) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192090855) (lf 7010528436916257636364) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 954848892909928580) (lf 100066027552796) (lf 127550328799302) (lf 954848892909928580)) (node (lf 106115691389105) (lf 8265096213702441074752) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765561280206010400794) (lf 138001460477988) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16577781943) (lf 972858889278717972) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 123158993305676) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944727638820388896) (lf 138004682096720) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211535) (lf 909811792493494298) (lf 3211535) (lf 3211535))) (node (node (lf 33538393350187) (lf 136353804124246) (lf 33538393350187) (lf 33538393350187)) (node (lf 112713499443340) (lf 8855464099248444571744) (lf 112713499443340) (lf 112713499443340)) (node (lf 57731273498697) (lf 855758701360300040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195205) (lf 972874282441244708) (lf 3195205) (lf 3195205)))) (node (node (node (lf 647199) (lf 3473785) (lf 107764488208452) (lf 647199)) (node (lf 105015642841239) (lf 8265006136212335362102) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270019068054) (lf 137998775877654) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 62129856913457) (lf 8560145011103226118156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214780937) (lf 109961632350236) (lf 2214780937) (lf 2214780937)) (node (lf 15235326147) (lf 123158187999296) (lf 15235326147) (lf 15235326147)) (node (lf 6510321749) (lf 1130531060959739942) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 972859988789985302) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53330676293661) (lf 131953610063926) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502109321) (lf 117661971955796) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369789603) (lf 7010429355525432049672) (lf 15369789603) (lf 15369789603)) (node (lf 3277083) (lf 855777391849848864) (lf 3277083) (lf 3277083))) (node (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 8855491124144743727206) (lf 16040714443) (lf 16040714443)) (node (lf 136905372803301) (lf 1044909887320621064) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440973) (lf 1071984262045827108) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p41815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7dc8e58d310e66315c6824d17816202d48ec8ca098af345c69891d10e6607dc9058c56a41f071450651ffa3fe020a900d201241b0fbc61d520b83c21c5c34d8d2b0d0229d2904c05704521d4c903c8870f61345e69891d10e66345a8fcc03100891cce0fb91cb043a1c64386870b04e60b2416881b905a602340a8817102d2005c0c4814b076e1ccc6608ca318aa33746818d211a3a04c426a81e711811cce90391f90e6607740f08c4ea40f1c640a5870d18a6336c6508cbd1a1a34440f5813109aa2302902c76b240721d43b052018402478461d80830d0247fe3b2822d0f6b1ce43da51fd800a0d228fdc61b19214786053809f187547468e8821d0d7247840dc51f788d2039a3bfc85f0efd1cce103870d0e160fd430d8a5303921eac399875f0106028c64d84d519a5474669886b923a24786139825aa34b1c5c04291a4a3a3004c8ec8017001e08748e881f10e1a1c2c164886905a20b4c039808d02a205c40b6812d076e47846438c8518fe3254640820123ed47ae0ee91b2a3c347848f591f9840e34746718ccb1aaa47de0ee80a307f646ca8f5c70b0c3628428f0ccbd1a0632846888d0d0146080405a83fb09aa47828e8c70b23d534c638591d1236e087469881f123d706440ec4d31a36e34c48e6c2df04e60b228dbd1cd236e335a8f4c26505a647c28e6cceb1a02062c8f591e923a247dc691821303da345410191f9239a0b4413281a90f4221d43b0809107ce020a8e6d1d123d607b468a820302e235948d480830ec21cdc3d091b904ca47328fcd1eb19ae47a404e91c7188547368e682c8a3ef33ac680818b23a2076c11181f123ee47d40518cd6a3ef08648f483e7235202440b88d64a3eb07f404191b30ec20b4c39b82c90f4209940d451d3a3a61e728f9c21d051d47c6114914f035147be442879ca3d747448f581f4a3db221c3be51eb98c647440fb8cd7012e46dc10981db0e1a1c2c0ec8ceb0026005c01391d9196e04c402b87510e5e1dec8f582cd011a05c40b683b71aca32646ac80b509aa04728f5d1d1239a07da8f4d1d1010a021c16682371a460b4c43481db0e2e357c66b82ef236e09cc68081fd235944ae1dc870d07ae35446a48d5f07d60bcc1a991e51aca0ff42a3854b0a9a117489551e7910a1f928f2c3eb02be020c3ae87610e5e1cdc40287e90822148c1a351e3910e1d7a8f0c11d0efa1ccc8efc75f010547468e88d30a34f1c5c8d351dd8e1a049a8edc085047d47660b482caa3af02dc07751d58eda1e8e42f87a2a3a722143a251d1a3aa474c14a896b239634541668085047e47428eac96b2396345410991d0a3a725ac8e58d1505920b7c8e8cd2303ba33aa8e7c89710d9473616f8d30a3971c2c8df51c98e721e928e3c02f008921564468854a38b09d407751c38f4a020c39c8764a3831c348da51bf843207528dec37f009546de0a8870d02a605548db51bb80fa46e60c781a8a36f326465b91b5817e04aa8d9c2292363020c8d7c7af110a1d728d6c0a704521ebc397875d01060fac6a851ab806a01ca8d4c3f71aa121a6042808705a11cfe39f8868a34f021c05691a585de0b32165c70d02550b26165808b0591468e38582210cee468604682cc8f770c8428c84528e871d0c3dd519f89661c128cec193032a1b028cdc5fd0e011bae21d88170dd61d063a08880a333140c0bd855a8f9f1f3c16d519780ce0f928cac6cb0bca1b9a09ec117027945e68bc87bc8e7b21ec39e87d305b1464e368834108d54646127825ca30f05c48c382cca31f1b6c14b8704a2ef1c7c8bb518d8842146c8c5c0db08a946263e787b9912e1ee28c3c08f0a9146160b882cea30715648c0c811111a20d28bfc6c30dd545f6287871ca2f7039413548298f0e204e43e88128eef1d043bb47c3905220f43e14823912e208a8bcc89710ed45de2fc8700a2eb1814380481b912e206a8b9d16f0d8145c611e8235012145be00980150b1545b628e8067029545ae36a849301ca11b28b4c21903a1459e10b81d2a2cb146419683dca2c712f43908700a2c30c4400587dd110a1cb28afc50f07520f728aec6e70ab2456e43d887d106d45660068015066d455e0568044a2ab45546fe835d1be945568a58dff06c237ca8a9c7210e4a18428a8c22b229f1e7444287aea29b021404485468f8f22143e3514b86e60d6c6fb51498fd6451e42f876ca28b1c54422887d111d450e3858c3f22830ff41db513f8db2150289ec6950d3a085489dc401012144e605e8432a26f14541f051358e461c22899c37f008d20ae442882aa26302dc06f512f8a2a0f92896c381009144ae1a391298822449e3f29125910a2012240c2150ce911ee24086b108f5448e38b87190add151661c84d5187d15062a2808d0a81448635f825aa23f1c5416c888b111a1f4288ec6cf09561baa88dce2f020239ea88cc6b7222f147438e44d989f60e4c31d84d90e2a208c88ac8971111444e10d81d4a22306440e8510f90f2210e4468842a21b1adc885c5150e39442627d839309bd441e27b84daa20b1b0c36684990dd5440e35d86b10ba61734880c21f03712e3e8808b8f09162eba880c491093a2dea87fc6c30d9e1baa87ec425084e0062328c64f0ca2020a87dc643044e1a2a87cc24d05820acc15550b3a18e42cc2dc9020a1ef13dc29190f5883e1362373c6c30dcd) (ReplayFast.packedGroup 6 0x22c3858677262616a46478c9706ca47f298cc555082d4c5e0a880850116196c98ac2c50cf20b4c1235313811a022c38585c50ced4886045870b237206a49108c84a623022c38591b903524c3e9108cbca61b0fec8d44c6598ca47040b486b90d5a0694985c2931305480e90181ae99ab33543478cd6a6131c345575307813a4c0e0508cce98cb4c0c8e0816b192a4c140b48c8b041231fc04e8151011a1c3438580830eba22143a893071892007495e8c65017204a4096805907720ecc64883c119254c1e8e08c7f25060414632530587ee323a981c16904ce4c0607f8cc6a5ff0fb41fb8d4ca5fb34641338c86a50f084c94347ad90621eb297dc68f0cdd4be613a92a2a5ef085433b52f5a5de32da979c16f08e603c2978c0cb04c14bbe1538d148fc321d43f052ed816e4712975c37d066d4ba63e687eea5cf1c2c0f681d4a5cb1a3c3395239a472020a971c083082e44943ae52e1842a1a5296fc15123ba493296ecd03054e346296dc7d305b94b6635c825aa57b03ec95e4c7181f631c296bc7490ea94b5627b841f0a46136a969c52317c14b460b492cf84260b32966d2a901054b2e33287170d294b2638c870d042208fc04280ab024e4b1e16580b9029d4b1638592c383ee07d4960c20f03b14afe38592b48f7f22343df5281859602e48e0928118ca4af60828c7ea57707d411f52b9901a1f343ad52b7804232723e9c87b0fa51cee39d880ca56b064410b81d8a56708440dc52b18dd24abe38a8879111a222a956c00d005e4aae0a78128a553217c3b152a7810a47e2375c6c3083a129427c86ea8e831d0440b52a5a2b6156a951c2df05914a8635c8260a4ff1ae493f472f8e5e33ba412c88d10491f3e3858a108f7b1ef444b87ce90f721f443d529f8eca020a94ecca72382322a94dcc89253347046524811911a204294bc0ad23f14a561db8d36a5270764683529185a6492a947c70b237206a49108ca0a51b0b7c652524b8e16492c1608b04a5171c5c34d52899a6e0fd46a052858e164a12943c16905a14a160eb81d50026022c16551c182ce4702941c70d0172050c094528181fe03ec634527fa4da097293ecca10c3632b28d3c085234d15162a28c24a4f702d4902527983f607f467652778802151a68bcd111a16345c8fbc16323ed49d617b800aa4e70fdc67b527182da49be13a82d0a46b02a491a526d81724762935c0852355319e9358c67188e04bc6254c67827204c4633526b98d2326c09a8c4ca4d31c5c38580450096022433b86730bf61a728e2c16d23894996385866f0cee19e41f391fea4c3498c65e524f99960554648524da49e31f40a98c7ea41b054465e815302aa32848e08c84915b088c45651e38392020c8f187aa8f5322143d448ad915a483401781f7239625ac4f4924d18a548364568045010a021c4348295059922b69308d310e5e22b4932920d1a621cbc456926124ca028c92d91f518594996051870b24ca08640ec801724b61c3438583e707de0fd41db8d52a4cb4954932526781fe3242932c0a323ea498e07f8c84a3eb1c2c0c791f5038a2842930c72f1a621ccc35a86ad0bae332492fc5b91415496e10c870b03aa07640ed818923e949561f783f91a9948fe43a87a093d307ac0f08cda915b05b413a886905a2023c10c88ad197a03bc00680b7008a31b40828c2c8e9321d43a448ada38222b464d91c101de003405b804518ce041461248ada3821c64386870b01de03d40068015016e01141db814913d248fc4568c7693d31c343858ccb115b186c4f48117115948fe386870b025e04140838c39187a186c2398545125d1cbe69882010e6648fc92a816d04ea0b2416882d3011e086467680ef2382327c65d815324b61c64386870b002a02dc1db8c6b029233e4097861b125e020c26a875d19fa1cbc2a3878d0a9a061a92ec61b19f149660548044a4ab1ccc64192551a62496c1008cbb01460554041875d0e5e1ebc92c826505920b4c117868119f549660aa925b240a03fc07c8c2b18d600c402280850112496292dc3ef19f54816041920501cd496692c8cf6a4ab02c405a9254a4b31c3422e84690a9633f292bc8970f7949568ec8c9ea4a7023416852518e162c12927c15502b6326a903c7ab240e08aa926c1dd189d492e3858abea49333e42dc8d4aa48f221c3a951b1a36208aa922c2652371490e64f92418b7232aa91fc0a719f544563558715222a21b28e7c6ab239e210291ec8870f55480e90187a0a477054c098808300b248e63ae88850ea148de01b8076a46b00bc03952338e3200bc018814ca463007439c804103561d14004872f0fca0d22917c3f507f2352a916c7ef0e77020c39d87668e731e743d2872f0e721d143f691fc8e6f1cdc915c76101052f4e8f082010e1a32846858d0f185a0fe43408bd3023248a6041875d0ec21cbc39b87450fd247f68fe8040a44f020c1a48761244b21d43f452238f4a20c43f64bff84021c34385922307de1a045ff8bd3038a08ac3d7872f0eba1e74041921f0232327a911c70d19f6353490f83f90f4a1ce43f68349069a0bdc22e8d5307fa152a910c18903b1487e0c781aaa43b346c90dc5b924330bdc1a7521785ee11a41a752158b720d22909c01303b1484610c81d8a41733040a981551946470464351d187f2346a62bc61b05ee13541ce4733a3a2)) (q (ReplayFast.packedGroup 6 0x31a60a8808d01161c3438581d9002e06241db8d5507ea4a3c2dc8d4e931b4c1c910816d02a21c3438b83fb18d20bb490a924101061d8443a87e92662337465d8cf319f22634677525185ae2bca66ed2510e2e05b4176808b0e1a1c2c0c4818b2526076466e8cbd1a1a263616b898ca4a30fec0a880830ec221d43d0871702da0bb494781a90b72099469a931124a2332c26a9308a623494416b9311261149461fd870d15e64944988c4d51a39490638b922102da0bb41fd8c6502a2022c3858c9f194e326c6518ca105ae07640c49250a42b1c5c910816d18d20bb41fd8c6502a2485464f8ca71936328c0c782d724a131a61fd930718ca0544046870d0e1631a43e78c9f248249f404183b70ec2490c65582f105f621d465487e926394906632815101161c2c0ec818924824a3a634c3fb260e48840a8808b0e16020c3b0876310ea217c3f487a1105e48549988c691976332c65e84d503b214c4009931108ba09940794c6987f64c1c0a880830ec221d43f4921526621d8c42f882f0eba22143a8808b0e164ce426a8d0d03aa4b9c0ed8c6918b94ce60a8852d0aaa343c632808b0e321c34973814b02f624d299bc70d1a1a13545ea5331811a022c386870b076e005c17882fb03b2342467692e51a1548569839214a5cb16e498e5215811a1c34385922102da0fec0a8808325ca0edc178876110ea1fa49988cbb199e33241af9214a6634884385870d011a05b41fd815101064b941d983b90eba221440282a726614cd62dc8cfaa66334e469a855506be1042972c70d0e160a9c9728d36a4431db46328c7d0ca23254046870d0e16022c9108c8503b2005c1db8c9109aa1c6438b8c7f19264c962b593058aaa278a947d1c3035548863b68651192a4c14641876f02a20234045870b04064a3c64c86770b5206ac3d288310eca4882947c76d1906080c3288c95260a319463e870d0e164a3c64892e589aa186c5ec528f82a20234386870b076e323c17882fb0b7232341ac83490fd221d43b092218106027463f479d811a022c38592e48ca31db40b78c8302e2322c63f86ad011a022c35a870b0ca20b5c643879d19321f2633b93310ce51e763b78209013a05443ce87a510621d9492a80828f3b082416081a88ca31db40b78c830ede05c46458209011a022c3858651035616a433b8c990b72323a3b7c08b0e1606240c781d9190919463b6816f02e2322c6328c7d190631fc04e876f04121ae4356829302a2023404587170e161e943ce8831110a1d943d787c925fa0bb4117924b0cf219443398c988f9305bc3b68c6518fa05c464587a510621d643e48cdb854e32123e4cc6502de31f463f809d01161c2c0ea92e703b631a4624476f84120544046808b0e1a1c2c91087a510621d9404182a7190a076400b83b719220fa4649476da64a1dbc3b68267251e099c104808b0e160a9c3e481a90312062c0ec8cda8f9305443e4530b87f23322980d30b035d4a3e1048c6502a2022c94787c98f4221d43e482c48edb1db49805333811a1c2c04586730cee1ad435693318d1e174a4c6c4d513194946105809f01061d743b0888510ea1ebc3d0822f03561934928530f83fa0234045870b0cee19cc2d4867903564c2e8a7822e8edb022c07f932b19a61dbc9928c65011a1c2c64d876d261607f4101820b198232f466b91cb047219ca985c151011a022c3858cc305be330404f930b19ae19dc33985a90cf208bc3d988750f4206ac90f930ea65f076465e530b99820fec92d91f519791dbe07f8c6526164cac3b78c9aa65705c4663476f8116038407f930b19a60b4c992808d0e321c3435c86ad0e161db4149876f265607f410192fd1a0e0764973801718b20edc69c83e11a6e0f0426a89b4a6574a4c0a8808d01161c2c69c80a107da020c3b088750f4206ac2d486771a8216e469a532981b61162437c88d10de1aaa3b7d293016a054499481a90f4a20c43b780e708d234d2994c08d01161c64386870b03fa080c68c8d0703b24b9c00b8c59076e34e41f08d370f470f044b8476d816a4c9407f808b0e321c3416482650eda332c26a87a303fa080c6608cbd25ce313466783e1078226d23d1c0b50eda332c1f9815126511db60a8808d01161c3438583b71992005c23481d901ce32f43b682030f4646e2985d32501c21ae435682bf04ce4c2a994cccf0142020c3b088750f424c42984c2c126114c5e3868af2a57b0a9c676529381161c2c0c4818f252547f622e854d0a8131a600e8c68997316a433b4c698262015a632cc6523fa4c9499492ff257e47f498b91fd02d247040a8870d260e4af407f8cc7265631a4102801d0172020c094875d025a22143a8805703ce32e2996c20503f63462995cc4d250631a2994d1fd02d64c9e07f8cd2a64b03fc65d5323841a3452990c2d7045d4c7e07f8ccaa62f03fc65e51fd98ca1f3c0b58169238205446418c7f1916325495f809d260a321410280830eba1d8444288750e8a1fa498b8265263e324430d91fd19314c7e046808b0e1a1c2c1db8c8f002e0bc417d81c1191a16a498ec35906914c5e8e0816b192a4c140b48c8b18ca320c95f8c85040a31fc04e815101061d9441888610ec6217c3e5876110ea1fa43ae88850e8a1f3c046808b0e1a1c2c8fe8c990c360b1464882d7076e321c00b9317263716a40dd51fd811a) (q (ReplayFast.packedGroup 6 0x221c3be811d016a4c446454c8998ae498c9898cdd0ca24afc0a88c8901063234995c1711987341c1038d40991b194495f8c6502e634c410392609913498c644852102e24cbc9954c8998ae1e743288c6502e6473466180ff18ae4c4c328808d01161c343858c9509aa32441db933b05f6323262bd2632626337432892bf02a203840b68cff1a0e350410380830ebe221c3fa8c8918ae34da644c651257e4c4c0a8926319ba3504683820701060234045870d0e160edc99d82fb1a65044e0898c88a6a3081c6428d11241f11a45d34c89a41e05b43ce8651239a330c07f8c88a41f04b4931931319ba194495f81511a0e35046638207025e04c40418c7318b21d7c935888719be076c39887ab241d498e9898cdd0ca24afc0a893230106498c9a1d31319ba1944632808d01161c343859343076e4cec17d8ca8a4c7194495f931302a2337499180830ec6217c41782a71a1e32f49a892631a2215542965353889e132a9a8c651257e4c4c0a88cdd2646020c3ae8885100a0234386870b1a1e32f41af92631a2213542aa8d0d08224d3e1dc83b2a6970a9c9a5534d806e01ca9a5ccbd025e31b29a4c3b908214d1e17d83b6a68b119c88a53438ca24afc63293418f9e49f465b533f8c360e72931c651257e498a99ec70d09aa24d2991c20526454cee3b088750fd20bc400b835926374c6c1a4531399ba4a561fc83eb1abd337632892bf18ca33741fb83eb1ab6343c6578171054e34e266ec08d0e16022c33986790cee16a43289313257e0544386929519ba344c6ae820506be020c99d8761082621d41dc87e907660d2417b8d5699bb4a54046870b011619dc2d48651257e1c341b28cdd267a0d2417882f7076e332a99ec1510fd221d43b08083040a32f266ec08d02a2194495f808b0e1619dc2d4929506ca4cec3398679267e4cf420b854d19ba1fa443a876101060814688926382de498a66ec70d069a0d2422e82f70a82337299ec365252a0234385808b0cee16a432892bf02a24cf299fc08d02a2194495f808b0e1619dc2d4929506ca4cec339867926324cf6687820524514cee386870b1012203443a87cd0fd21d9c1a4808305e20bdc10283b71a194ce66508caf040a4b8e2aa92e2a52b1e74046870b011619cc32893130c96088c94a8d3f02da335407f8c96a52b4a54663879d0ca247346615331a656334a94ad2950a4205c4997c0ff19fd4a563ce8651252a34f498ed1cd1a5d4a561b2808d0e16022c33986790cee16a494a816d01fe4c7294ac08d0e1a1c2c69c8555082e202443a87e906920bc417b9294a63b1e743288c6502e64c468e68c888f3b1e7498e8d1902da4c44660531d98ca1e746518651257e0a9c681531181fe321a674c01703711e76328808d01161c5c3858ce90f3a19ca97ac36524514af61538cbc99d331943288ce90e664afc6638cbd054e326a66ec08d0e1a1c2c6aa83b71a9e0bc417d8cdca4e70c742d2525588d24812907c651257e341c046870d0e1600840c6800b03920bc430d929499d3194495f808d01161c3438b870b19d219cc39982ed241e490492a82d71a82341c6929273002e0edc0f88d370c362592939c651011606e413b80ff191549566748651011a1c2c04586730e661c5c176920f24824afc3b68c6524e64bd40a89254a4e705446a09255a3661c2c3278b04a483089c4cc520f8e2e1944046870b011633a4339873305da490458392bf0e160b5c9078d06a483194495f808d0e16022c67486730e661db438b82ed160e0b5c6a0925502a246c2674c71719d21a6a910d22f1aa20fc46ac4cff9a7a05bc6454ce98ca21c5c3ce498d8eba020a3ced3130d391db699681ff1a0d19466328151011a022c3858651244205b44c686730cf21db46748c9f197633cc67e9273013a1e7467782d723fe076c0ea92bc8f3b33a465d809d0eda05443288cfd24e6020c3ae8885100a0234385808b131a19cc33c879d19fe33ec2aa8377082d33a6045870b131a19449208ce919a602749998d2105ae4c3c0c4818f03b23442981c1d903124a3a97fcca1031e4a3a674c76d011a022c385898d0cee16a40a88ce925fe4c0c94783f719914bfe045870b0312063c9974ce9811a022c385898d0cee1ad43568ce90bb2174a674c09d24821db4046808b0e16263433b85a902a233a40c5928f07da4c443ce8d5c99d30274920876d011a1c2c045898d0ce619e40a88ce926224bfc8d7c08305ae46bc117531181161c2c1fb8d1b05ae4c3c0c4818f03b2342a97fc98d0c960234385808b0ce633543b681510e764bfa66accd519814bfe046870b01162634339867919d2346c68f855506be105a674c79d19d149063b6808d01161c2c4c686770b5248840b6865102a2331c9498d3d013a4bfc947476d811648840b686510eda319438c8717262208240fe8203253a331c69e8d071a324b9c0a58c590ad6490469c5311811648840b6865118ca1c6438b8c9f197633cc67e820503fe33b467792e7029631442b58cfb248304c48d4c555114d2636910816d131a31a6634820b041a33ca634cd01041235024c6d307244205b4328815101161c2c4c68d411aca46a4041875d110a1e546348d1503b207540c481db19d64856010819c98d331941538cb6931b4c1c910816d0ca231944c68cfd1a7a32cc6348d47854e344266ed31d1a8d) (ReplayFast.packedGroup 6 0x1fa468b821322564c9c2dc872e9a2f071c1528d3519e64b946994737a60e01740e38737261a057c68b912b261a057c152820701061d8443a87a123ea16e490f51f599e61cbe3978cf0a25734d467b91f51a35345e0e3930d02be017439b82a5040e020c3b088750f42345c0af82070106133c269811705520a84895876aa34b34d41668d2785be349a68bcd171a9944ae3ae88850f1a044c8958c17982e1554664476b822633cc3b582cca2571d9441888610ec221d43d087e9040e044c0c785b91a5206c460d8d4184ca0b4268bc207022633ec69c818f0b720b4413281b0982f34d416682d3030e332239bc2a700b90a7e17d80ab07c90176089805d053e4afc683821d05a20a0c930429f838e017415285b3261a057c386870b053e1cdc04781f90432083c1db8d3519e6346417d85b9013e46946994737853e071c02e82a50b66044c60e873718d2080410582cd19de1dae16f8cf08e6f1c3438581d9002e0ed41dc81d503b61ab435a85d7261a057c041875d110a1d449ab922907ae4b9c89542a59a62350214fc05d038e4c340af8d1519da341c105829f183a1cdc152429f838e3454676820b1a1616cc386870b011e0ecc1db83b905e20a7a152c76b02260b441328d17190a49c4682405d8b661c34385805d011e07e41d983b707720bc460b92bf0549305e2d9870d0e16017404783b7002e07e460b820f03ae4c7c995c09f0142347a98fc1c70d5a1c2c38685b30d6a175c1db82fb07664c340af80830eba22143a28d4922571c6438b83e50d3601c408b870b268935266a88d4900460d640204c178b661c34385805d011e0edc17883b3077207e4152cd0b053f4cac687405d8b66071c60e805d257e342c95f9323099e134c26a870d0e16343c14f8089263d0a7e95f8d0f06be4c340af932301061d9441888610ec6217c3e5876110ea1fa43ae8885100a345460b87170e160a9414f8d290b5216c42da86ab10e221ac42c912b0d36340c3408c09082618ec311512b8e1a1c2c0df81bb04ca005c16283b505a60ee41238679082534a632e865b0c6e34a260ec09f012a02846878d1f25ce317a02ec1c7057e31a4385870d0b664c340af80830eba22143a88c1d225607540ec8017076a045c02e5357803a016a02ec3b903b6020c3ae88850ea21ab435a85d70e2e1c2c02e922925ce01c434d9345929a252c3268948a453317c6288c5b06be16e4914512b838e4c340af82bf18d2020c3b2883110c21d8443a87e90d5a1c2c35a85d7099e134c6858c1719da16e4600865b054a0a7c31b8d0f1a530d7c933834d05f24d1260ec1130e1a1c2c68a81d503b2076c00b83b519d60ee4895802100b6318a2dbc45d01e916ce0e384d5099e134c986815f1aa6028469485b31a1a0a9c69b821d042633e48fa8d1c8b674c340af8d53014207e40418765106221846ac8c1d04324afc1078d3719f2347434086590cb646c4152829f0b6e16cc31e91149a5313546a980a1038e3564986815f02264d5c686820701061d8443a87a126b20a9c69b82d1050634a29acc207022633e41538d37248b491416853578e164afc0ec8cf90312082c924928ea6ab0fac050870b0ce619dc33c85a90826449c93352f5813e0fc497a51b9845e453c8dc535187d20bdc933c35f0691339e95f8cfd0412499c673532787ee1cdc3f487a106920d6490f8cf4a63f0ecc1db83b905e24caa632cc6501054c4e4028412a34b0d649144ce587da02841af84170a460d3247ec34708ba03c20e3c8fd038e4c9c64a41c7a6261c3438591a507fe0ecc1db83b905e2071c0fc82211a724cac69a41c78e16469438683ff07661c641db82fb07ca0bc41dc934311fa044c38b86730cee024403480ab00ce1a742fd9261263e071c67292751a3d4c7e6708d1b24eb07744b551a589aa23f4694d31f198523f608d811911fa34a469e822124e234ba694c70b054e344495f821b2686076467e8d550312082467380211ab602841f480830ebe221c39892751a9d23f698988fd1a6a088408982cd24e213543858d2907fe0244339823d234923f626a931326a21c343858d2907fe0ecc1db83b905e223f40fc8221265634e247ec70b09aa34a438683ff07661c641db82fb07ca0bc41dc81130e2e19cc04886770156019c34e85fb038e34e493891a4838f045c1af932b038e23f2694cd37044234a29a8c1130e321c34385935107fe0ecc9a183b71a0e0bec110927107ca024405591a4a6a3343469b82191a5349c4694531389aa0a9c9898d0b1a964d0e385821b03b2005c38683ff076d4c4e153811926254cee10d8d0ea6270fdc26a81130e321c34385931107fe0ecc1db83b9002e0bc417d83e526264cac687932f84360762995c0a106be4792989c70b03f207fc04881d90156340a988cccb1a1a354c04e92bf06be33e41048ce324cf020c0108c658ec21d2402046519aca11a464c4113a60e319408986511955498e8e68d0499bb1d9c0414cc3992a13546484c8d9aa20fbc6a64c8987d2357a3ced32319851946328879c98af499c665479d8226332407f8c8e8ca3194408992bf1a1605b41538d348227319432892bf02a233749898113196e32849a182070105044e0898c5724c64c4c66e8c650ca24afc0a88c890f3a020c995870d0d5a1adc241817326a234c23cecc5724c61e7432881510ebe)))) (q (q (ReplayFast.packedGroup 6 0x174089854b08ba0bdc1a387e910ea1d841c8c119010607e4105876a822b16dc02e871708020a9408a8d4d072216c668d869b0d0228521c8c113011e16dc8d281158b6e017420082a50d6a1ab408a8d3907221ccc67d85d724bd0e46089808f0b6e045469c82cd05be34aa08ac5b700ba100415283fd0e2e1c2c08a83910d3616c43998d371a32186c3408c088b630174200871707221a6c2db82a5022a081c1af83fd07ce044435a86ad0bae16c426885b58232020a2d8c1131a3a49245ff44d18ec221d43f4875d110a20141af870d05ee4d441a385b908ba33bc2a08681189d0e461c8805d07fa023c2db811309a234dc168828318ad13461f385b700ba10041528115040e0464041876110ea1fa43ae8885100a0a84154839106be1c3426b84d105ee4d441a385b10b6a11742a0854d0cf6105a1c8c5b700ba10041528115040e0ff41f3808f02260464041876110ea1fa43d0876b031e16e49a881b11a8234da08ac05d080216dc08a8391257e1ccc683439180ba100438b81150d360d7c2db82a507fa0f9c04781110d6a1ab438585d70ea607540ed81190f2a0e4468e868123611e56100820b19dd1d4e01e8d0319da16e45e941158b6e045495f92631a0d04562db805d07ce023c0898119022e1e543a981151a8e341c16682df1a0904562db805d08020a941fe83e718a6045462847958b6e017420082a507fa0f9c6868cf9022b082c08a4753803a0bdc1e080590eaa1d4c43a88870fd2201c3ca45b78b6e0254050809f1a3e0a9c62f4cf58422024262fcc5f1a8e343a673cd151a8e318a670c36306b2351265cc70d0e160edc17d83b304220244055912e8b6705742d94c8d86be354a627c54d082d307610f86730cee171434e45b7854e16da3e5c4011abd1e56386835f068e47f420845b782ba01742db87950f964d0c94a8c8c8f97342c1f58d0e8f2b1c3408983fd0a96117438583b705f60bc400b82bf0f964afc9a181d918d2083c041875d0ec2221443a87450fd2352460e879519ed30761a3834f06b216e467a47cb8e1a044c1fe85470a9a1c2c1db82fb05e20ecc1dc8d0b1a1232e41ac87e5110a20142088d0e8b6f30749178c1d041a057402e80830eba1d843b1888510ea217c40287e90f9616dc95f8d0d1a164afc38682f71972313c6878d030d020d7c66cc41723fa0d1a65cc1130e1a152c22e834706be343a627c21105ee4afc106870d0112343c1af9351068e16a422e85410a9a06fc20b8265262916de60e820d02ba017465c81150b6e057467b820d01061e563b088750f421d7444287af041a044c3858d1b0f2a076c0eb8013031206a4132826701de323a3cac20d04561a046a645b7841a0574041876110ea1e843f48113072233e492481ab035e00241328267069e16dc648439181061d8443a87e902261c3417b83910f2a023c2a5845d068e0d7c67d47958eba22143ca870b03aa07640ed8189242a33621c8c2f701061d8443a87e902261c3438585b9069e11742a5808f26050456041870b041e351c0ea81d903b6062408a8d4b0ebe221c398875d110a1d446708c5b00420e4208ac0830ebe221c398875d110a1d44627802119ce33e462882f70229313e3af88870e621d74442875119c6313c17b801d022b045402b4cb9841a0574041876110ea1fa46868ced1a1616e49a88d0e983b017460e8d591912345495f82bf18d20574041875d110a1d146a88cb906be357a65cc041004233aa60ec15d02261c3438584010a8e153465c92bf043e19cc33b8d0b23ea19e42e28c1d1a261f941b28885100a105c6874cb98f9234a465c91f5a3ea352c1f48d4ca3eb0fc41f58d529a5307fc1048cee997310040ae870b01061d8443a87e90f4230746858d29043632e2694c70b19ee342c10d81d9031206aa60ec70d022610042a5845d0e164c4417b834f068e16a41af933b0ced1f26200872f8d6a1ab438582150f9116ce05a81c784ce481202ec1c700ba353c3978c1d054e34f42d98d651a52081c1fc818f19cf16e49474c1d8142356a397c1c700ba35946a783f91a2230743978d3d02ba339a60ec05d1a22027c60e820f1a41339e6a78ce706be356a6a3c20f25cd34a667e931d0e651cbe089870b257e086467e81d905a2082c0c4826503521e944188765010616ce0a98cd2899f4afc6a34391a6ae015c1c88115822a002a02ed30700ba071c2d9872f054e0a94103930d02be020c3ae87610eca221443a8831100a1fa443084cf0e66346469a8d391a2f1a0460a8658899f071c986805d0b661cbc15384cf05493056386870b06be134c3268d1689a70d7c386870b23e9133e0af8207099e134c08b82a90542305460bcd39239a34aa60ac21101061d74442878d0226305c041875d110a20143b088750fd20844386870b06be30542da85b10cf6345e20b84130a460ee41a382f1076919ee35687170e16193433d8b35222a1b0c3638c1b18162e7c8e684bf0e0930561af80830eba22143c6876110ea1fa43b2883110c2345c694834d05a6148c0c38c14a3eb499c1a682f10a464d241da512b8042010268bc0830ec221d43f4875d110a2014386870b24ce33941788679076e1cde04482468e5f017439b82a70e5e027c0508d390426347a397c1c70b66017439b82a7054a1c34385808f076e0bec17881f9261a057c041876110ea) (q (ReplayFast.packedGroup 6 0x483e241920e87230e4495f805d08024c0c1f39307042a044c38692b7238204ac00980b9037616a49738205262331b464252b787224afc1af805d08024c0c1f3930719420814041875d110a1d1495b804087230174200930307fe0f9c98381130e1a0e4467c8cad1aaa0824988439180ba100498183e7042a044c386870b266a4704095801303b20e44102933b841233b21c8c2f706be4c1c10a870b25ce020c2d487610cde21d434787e907220d1a99ac05d08024c0c1f39307042a1c2c64f820925ce16a42d7866f0d1e32d262fcc5f263b017498ad29d194e1c340898c73825602e407d8c7298bf4c1c10a805d02261c64386931d18be4c066578ce5a3ba04ac05c93150121317e983931d00ba044c38c870d18be339465591dd025633d405c931499cb4c1c98e872e98bf1c2c10a9307263a19cc33c86770b52317c102805d0e1a0fac1af872f09a24c0c04193010eba1d844428875100a1fa46728413269e355298ec05d08024c0c1ff83e718be081410a81130e1a4c9c98e8caf238204ac64980b918f303ec63c532780ba044c386931f995647040958c8f017231d607d8c74a63b0174089870d260232b48e0812b192202e463bc0fb18ed4c5e02e840126060ffc1f381130e1a4c046568d5519f24c468e0812b192202c4133925498bf317c95f9310a62b02ac0a7531180ba32848e08c850e1a044c09580b918db03ec6365213868e33de8f3874498bf1cbc62f821500ba0ffc200931524264c44981820919ed317e04a80a118bd33de1f3821500ba020c3b088750fd24c046578d6319ee470490b8c92a4270174089870d0e1632ac9098d0aa62b0174089870d0e16327c9098ceca6230174089870d0e1632b46869213a42604aa980c7cf07264c02981c16102ca32548e08cb2a6030d7c38592e7010616a43ae866f110a19e498952e7a45a4d425e8ccf3054a1c3435a86ad0e16175c69a85b917a14b969849316a52b0b5c98b51d1a3a2348a93dd34323e949e622e854aa4bb4974680526583b646c2931c681236d48be6908469190d48a69748346a36f1c345ed479598d21e548db51f1811e1c2c0ec81d50312076c8f85215a4f2080c6775203838a49928d2c08319721d7a6b1c4011ab535261538d0e89a30d7c089870d0a96151c22e854d09a1351615385551979350e17b933e9a8305740af8d3c9a0b186c6824d2ba406020a33dc2a50cf633ca693c131267933de38585a90b5e19bc3478d5c8cf71c3435a86ad0cf5333e3f38cb9910e1fd264bc20f01211cce1af8732991b020c3ae88850e8a0104001928e98af1c2c0ea8c1d847602423f7c03700e9017602e87678e1a27ba3a9cced1a8e3142399c347069a0bc417b8bd32492356233dc5d70b6f16e45ea45b198b2351c6834391872216bc67e846919050e466b18469192d0d2e078811582ba023c3858013016202dc0ec934b02390176983805d0696353202ec34b022a16dc2d8867b00ba1ccc1c8405d8b6e045402e870d0226152c1a585b10cf60a941f792bf08ba08441c882d104ca0a0c62b8d0b191e081c93d467b82261c5c385821f0ce619dc69a85c5059a349c34e45b18696017408981150b6e19ec15283910ea61c5c2d847538e1a151c2a587190d721ab438b8213059a0b442b782df08e60a3a33dc34b022a1cbc33d8d1b03fa33da33dc1150e5e0d2c1c883ad82261c2c11082cd05a219cc33b82d304ca19e42d48d1b260233da1c8c34b0b6e34d21a5c1150b6e0e441d6834b0b6a1ccc69c45b58e2e1c2c60e434b875a0e4408a85b700ba0d2c15283f90cf61e543f488750ec216d21a5c3ad07221c3408a870b199e32e41f8834b06b232341db82fb1a850d2e08a8391075a017438681130a9611742db8753199e044c38586730cee19e42d48d391a3e1d9c166834b05a61fba667ccfb03fa347a65cc3ad072201743868113022a152c22e85b70e1634e411082cd0ce619dc16986790b521d9c68f834f0fdf1fbc11787cd0f6d1d9e17882f717a6354a3a9c2211a710eb61c8870d00ba044c08a85470a9a152c22e85b707d60d7c1d692bf09a20a943998d071a32081c3408417101a1f343b385b489a3087c3a943ad86be0fac1c8870d00ba044c08a85470a9a152c22e85b7182e0a943ca8119010613441d64c1786be0fac3a981f90442086c6838cf3031e2ffc1a382f105ee2f4c69b4bff8e161f943f68885106220143d28417035619e42d4866c872316dc1c88bff182d315e0888153249a331c627c28305a12ffe1c8821102261c3402e81150a8e32e495f854d0a9611742db83eb06be1d4c1528bff1a6e3434168820719960994141815324f632425ffc5b7022a017438681130a9611742a3854d072208441af8753054a0fac17b83470fca1fa44428875100a1d8420883c10b6a4afc1038c530ed702ac67a475387d61c2c33986770cf216a43a94391822a16dc02e872f054a0fe41c8876b0cf61fa443a87610106054c667467b87f21c34089854b08ba19ec17882f717a64924646834c97a71c3438583b68ed7082c67d467b87f21c34089854b08ba4cd41a74391822a017438681130a9611742a3854d0b6e1cbc152835f0cf60eb41fc83908ea70d348938416875b0fe4386870b0eba1d844428875100a1fa42088347069a0ee417883ad249119ee1af85b7022a1cbc15283f90e1a) (ReplayFast.packedGroup 6 0x44c98f829d035e34a414f870b0e1a044c35c86ad0d6e19448e0812b052600541db81c707fa324c67d8d5b09060e42609c46915551946694829f00ba32dc6518c9f24860fe404f92ff0ca22f4c17d8ca906b23232328c05d196e0fe49218c6b193d0a7e02e811307fe2f4c00a82fb059632a46518cab00460d6404f80410e8a22143ae808307d632ba0d7c29f035e4afc918870d022604ac05c91c118ee0a7c0d792bf24621c34089812b017247043e792bf182506be6368d63238206bc0b08c8e835f31b46b1870d022604ac05c91c118ee0a7c634829d18da358c32881af13430fd464441afa50a1c34089812b01724cac8e08c150e662684041876110ea1e843ae88850f5e076c3e7822b0c9a4a3c0d7818b04ce3202399cc8701f631ba328c7330ca131b614f8c73257e47ec9184c1398ea31b430d8c1298eb31ec64c4c73853e186435686b50bae017465b925f193d31ae02e870b011e07640c4928f03564c0c39c835f24b90a7e9938619053d2ffe0b0815718fd268664180fb18d50e46234826712e90a7e14f829d00ba32b42da82f707e20a7402e8ca303fe027c089870d0d721ab438b8c9f0722086c650818f1342152c2a38bff196211cc25a8c7d052632bc1768c9b04ce0d7c16b8a7897ff1c3408985470a9a152c22e805d06c60d1c5ff8cae9343017464f8391043632840c783f103fe027c3e7870b2606020c947875d0b52221433687af0cf20714115439185ee01743e7870d0d6a1ab438586770ce6174c2fd8caf06be4d541c989a0853f0a74089870d053e470409580b918ea0a74047870b0e1a044c14f812b002607643b680b9238201742009303072206ec2d485c518e51db6996876d1a0531ce67e8d5d1aa64bd468f43918e1a044c14e829f025602e48e08531072231da298cc7919250e4617b83e7053a34a402e840126064c1c047870b0e1a044c14f812b002607648e080b92622020c3b088750fd21ae435682930f9e0d7c67e9317068e16a49849203245d0a7e02e840126064c1c1f3808f0e16328c6568caf196632ac0ff92e706be020c2d4875d0cde221433c88052632326a14ec05d02261c3414e8ca718e64a7214ec39102261c64386870b053a14c495f821119ca48c41d983b7053e33d2298c29d00ba044c386870b0a62483c1db8cab002a04aa907c53107220a740898d6319ca083c8fdc70d022604ac05c91c10ca231dc399c70d022604ac05c91c10f9e186c98846518e1a044c09580b92382305230ac64d142914c61c88c69053a0174089870d0e1614c42a5845d0c2a0edc00b801505e20b2c65b8c9f24860fe41a787ed10621e94960805d243e328230ac29d0e1a044c298854b08ba0e4463492812442017465b8c9f195a16e417b834f193a1fb40c588310f4a06aa298c39118d20a7402e81130e1a1c2c9818531076e005417882fb059632a465b924306b20fe41a487e910ea1d8498380828a631ab41c886b50bae31a414e87cf02261ae435b92210c2a49f48e08ce50526120c10785310ca2186c9248d55241e3242328c70d022604ac05891c100ba4c0c64c86511a02099c902809d19ad18561c8922100ba4c0c634829d0f9e044c38686b90d5a028492a91c10256339414980b9041e14c430a80830ec221d43f48733182a11a48fd52558142488402e8cb7193e32b42dc92e699cb1c643868ce4a46301749a0429d8722017414e925d260648c495f93231a9a49f48e0870d022604ac00980b124ba0f9c9598265260e356c92a8c92a4fb01746575231853a49749188d4ca4bb023c02e87cf02261c3438587cb07fa32bc6a9812b0c36004c0ec8d0ea4631ab41c886b50bae0a7402e86b71abe32bc67d8d5b0b7247046498483241f11a45dc45318d5a1ad42eb854f0a610a7614e932698eb31d46474d6380ba32aa67ec0a107ce4b9c63bcc7719210a761c8829d0c33044c94041c7811e1c2c38681130256004c0ec80b923821f3c35c86ad0526071c1fe861902c232646488c7b8c36321230cd3230f9e18642a7925d0b72305664c8c1381f631ea30cc6ad0d6a175c05083e725ce33e4268c4d11921071e8e086b90d5a0a4c35a85d7011e1c2c38681130256004c0ec9323016200541af80a107ce01743e7930308060ed41dc8615038e020c3ae8885100a104c20885550c32193466b46198e1a2f5230ac6ad0d6a175c6b28cfd192a16e426841c7a6460d7c05087cf01061d743b0888510ea20143f48411182a148c64c81c71a01153e68a85b919d914c66768c8509a3099c55e429d81420f9c02e87cf182632dc10684d1257e328493e86190c2a0ff49818cb301061d743b08763110a21d442f88050fd220bc60a852d0a620a74151854f09a7119c232911489a3017465b820d06be02841f387cf0e1a1ad435685d7193e16e4269927d07fa13445ea44d380ba351c9188c4a89a3017465b8c9f0b72083405083e72606100c65980830eba1d844428875100a1fa42694391a63a085402e81130e321c341c8930107221344397870b042a19cc02e811319ea45c4655823b2591317e10492fe89a31c2c10a8673260e0fac1af872f09a2017498192bf0cf24c1c0898cf522e208ec9648cb32672326a1c8cc5f00ba1c3435686b708024c9c1c88caf1ac647049078c928723017420083ff18be1c3435686b7072232b46aa91c11922))) (q (ReplayFast.packedGroup 6 0x1fc03d870b041e07540ed8d4702ba2ffc02e87a518712ffe03d870b041e23f647e81d88f4b017462183f50f492ae638c83e104ce324c6248c8f078216e45b44aad8e1a1c2c55c8aac8f4716e46a687a318b52ae655c8393152923f605687c88b6f1ab435a85d700ba1c346158c43186e15142db407f80f623f4044870b041e076402e807f0f9230ca47ec70b041e315c339407f80fe1c2c03d820f03aa076c6a391f511fa1cbc044870b041e1f240ec48fd80ba1e9461c47c9801e01123d2c05d185630ec6148c1f0412009c1e0867b8136153e91c805a80f701ec03f934102ba34dc68382a50c3604645e8407f80fe329c3e4930280ff1f246a0407b80f601fc9a086ad00ba1ad438585d70a9e30cc69b8cf31a6a0a94056867a8a9f01fc03d82a7268101ee03f86b90d5a01ec1498d0719da321413381af8d6a1ab468585d70a9e2af203fc6b90d5a01ec149807f194e327c63e82670d5a1adc3e48cab0906304c659407f80f601fc356870d0d6e1f2424182a71a6e34d469e8c8b08d213544ea407f8d721ab41498d071a1a33b46428267190a1c3435686b70f92342c2418d1108d2135454f407b835e01ec03f93408e6734f466387190e1a1c5c385856b1a7215545e2407f8d5a1ad42eb807f015a1c2c1538d3719e634d4152867b8cf616e430d8117128a48cc022407f80ba0a9c619407b842a01fc02e8733184a32bc64d80ad014a01ec04847338e661cba3bec0ad01211cce0d7807f00f60a9c20a46519aa6029466544159a720294663429f80ba309c0528c3a835f06bc02e8c2d1a1a34541fa807f082a020c14f8d0e8c331ad43568d0b0bae153c99b441580ba30b468a83f5015a1d8443a87e91a160bdc2a78349069e0d4422e8047001a03c21d6d1c718a50e460528d0e86970d441a98d09009f00cc02741af80ba30b405682150122343468783e900ba30b403f8401035e020c14fc09b18a60a760179258835f343468582f71942344426a83e900ba30b43af88870fea0e5c1dd83c11a12314c019925880ff01fc102820319e501fe99d8d0680f710041f380830eba1d7c3b08885110e21d4402877d0f4201fc03d411389aa34ba03fc4010112017403f8265022606bc6124113811201740898c33035f011408ac00d01dd044e044805d01de003408a80450a8901fe20083e70112044c1538c9f195e32cc03f8caa822710041f3808919e634e469e8d3500ff0854325822300ba1c2c0c781b10b5216bc33786790d1e335498c8c4100fb0d44026407b8ec6217c417875f110e1df41f38d071a1a32846878d11197a13542aa852b08ba0d2a02ec1af00ba044c10e82d104e649fc0d7865100bb044c386870b072201740958015076e0ff420a405d87220a7414f807b00fa06bc02e81130e1a1c2c64f8ca300fe328410c82cd05a207641698265002e47c41db407f853a01746518c9f072232ac14f807f00f601f40d783ad1a62490c90f873906be32ba1d6c29f00f601f40d781130e1608841ff82cd05a219cc16982650cf246e21c8c1af02261c3438583910256004c9088391238206bc1d68d31053e1f3c906861b249d0eb60d78113053a0a7c03d807d057e1c343858221059a0b441698265241a482c20a84010a8e152c33983ad0a9a117433c8c17237233ea20ad1c1053e105407f816319a5105663f815919290e4614e829f00f601f40d7805d02261c2c64f8ca30722472c10c81d903b60b34168818923d10e4602e8cad053e01ec03e81af02261c2c9188ca104420b3416882d304ca46e48dd86790f4a19bc41885a90fda32bc9a88caa853f186408981af260e105430c8391053a06bc02e8c9f1956328c0fe829f1a620fe42dc925b25fd0e460d783910e6649b40d78113043a0b441398c71035e044c10e82d104e6017494d4733835e0e44328c113082b0874168827300ba32921c8c1af0d721ab41c8841523824cac298d2d1250e0b7c1474415813a017464d4391835e044c38686b90d5a1c2c1c881f9059a0b4420a91c102560a3c00982df03b248549304415835e044c0fc82cd00ba327c0fe928d19450e4630c829d00ba328c6568c9f07220fa4657439180ba06bc089808324b61d849188ca110ea08843d09244853b06bc02e81130d721ab410982cd05a20b7c94c828e835f01740d79314838f0fc469a41af853a0174089870d0e1606bc0e392bf0eda0e4420a807b00fe4c0c1fe854b17a60ecc5ff845d05e20bec1dc91c108e6328c6558cb719c20d1c65787e5224a31aa20ac70b0e1a017408986ad0e2e1adc2988d511a3632ac04f91c1025600541db83b507ce0ff41dc80831a9a1a6c6a784830eba1a049318885177e201429184148a631c2c386811311fa1944095932b002a02e41db83b507ce0ee43998c1501061d7444288050a6231ae1af87658d02104a328c05d02261c346518c7d196e027c1fc80830eba1d843b2888510ea20c440287e910c219445e982f105f632a41ac834708ba11a42a58cb291fb017408991c1194632dc04f83f901061d743b08765110a21d441888050fd221843288bd3002a0bc417d8ca906b223f2328c05d196e0fe4651809f0e2e0ff4657869b1966345c931439187fe16d20e3c70d035e017408981c700f601fc98183fd0a962f4c5ff845d05e20bec8e08473195232ac6708023242601020e3c70d00ba) (q (ReplayFast.packedGroup 6 0x1f3c38c870d0e2e32bc2b5855515e20e4c56a829d07c1011e023807b1a6e331c0a98061251213642688d248b6319fc2d68c0489a3346466380a319e607f4152871705da1c2c34d8d390d0216c4268926503a91346045808f09a116c63858d070c36283226ccd371a7a135469e82a5198e346438c870d0e2e1a6c69c856b0aaa1a045e340619a4a01840d744d7843619da030c4011a32331c05181530e2e0bb467981fd00ba30cc3858d390f4a1d74442875109a2022c04286770ce61a745e88ab918b2006c09883c100c230544f444d18e321c3435c86ad0e2e151c2a5856f096e11cc149829a85ab117490c41af998e34f426a87170e321c349928d388303003c92c40e18c9a2f52023c0e100f634a435c86ad0e2e0bb4023818119f2347466582d7014624b46aa816f052606bc6484181808e022c38b807b05da038435c86ad0e160604290816f052616c40ea8c1505aa32ec2688c7e85ab076c35c86ad05264b94694815d05aa0b5c051924b072a46ca16ac6b90d5a0a4c97284d719de306497e8a8105aa4a4426c92e5022e237c0388a968b631ae435682930e2e0bb496e92bd05ae492c63a92ef0c3633b40d7c2671501060638b807b05da038447e85b1198247440c08d20808f1c5c03d82ed01c234a40ae805d0e321c343e58c391a3a332c16b80a3155a24b46aa81af005e02a402383e7189506be665871918ba052c0d7492d99960574386930d01062bcc3ae8117110a1e340c385551aa51f2e38b807b05da038460989450b6224b43e5805d053a309a3e5cd2905ae1f2c68087170d361d4c67d47cb81460b5c0ae87190e1a1c5c3e583f5182e00bc054804718971c2c04781d503b646ca60bc15d01460fd4041876110ea1fa416b805d0e1a305c2a5845d243630da60bc05d0e16023c0ea81db24011f2e16b815d00ba1c643868717188600bc05480470e16023c3e581d503b646b2496cd2902ba1c64386814b182a023c2a3854b0a9a11744968cbb19ae4c2c626809901061d8443a87e924363322496c15d05ae028c60b8c51026224b260bc15d125a04c463183f501061d8462d887505ee16e43f4834e925b1c34385892c8b631c5c03d82ed01c216c414e805d0e1a309c2a292508b631c5c1768719029630540438c170e32052c2d88cd3267a47e46334c1785ae305c1fa8181035e318260bc70d1aca318c26a813111cd16c602e8c270b6230fa4a2c71705da34a46778cc123a2348c0c08d21128a05743868c55012e020c3b088750fd23054047854b08ba487260ac70b03ee07520c0cd2902ba1c3426a8af3030606042968083255220ba609c71700f60bb407092dd0d360a9c5ffcd15197a343c16b87538d022c1a0d7c13111e90386070821b0e1607540ed807b1a5205740d78d1d19960b5c051927b236506be38b807b0e16038410d81d90312003c0d78085011a19dc3398bff0ea601746158c2723c20b5c9874bff801e017438b8c2f0ea72ae434e41af8e16086c0ea81d903ee003c0ed8d2902ba017493d81af080202440548753185d06be694815d035e49643a9c05d184e478416b91b2835f1c6438687171982348426a856b260a347a070caad0ea6038415381ae97a300bc55c40e18d721ab43a988fd02de038255cc5fb00911d4e3a98aad854e34324a2c05d053a30ba496c18711de239c3c88395259924363b1808291fb1c5c03d82ed00fe0a7438c814b054e1c346818c53197a344409882d709aa239a3a9c07b00fe1c64386871705da1d4c054802f0f461004023c5470a9615bc25a80468f470a9c3d147a587d2020c05380a519811e8e38b87190ad61c346818cbd1a22343c16b84d50aaa2bc23a9c71700f60bb438c870d0d721ab41f087530802151c2a5856f08e6038614980e08ea70a9c38b87190ad6340c6298cbd1a22343c1e082d70aaa2b5203fc05d054e30b203dc70b00f6022c0a8807f194e32b464f82090ea64d0465b8d4703aa0fd464e8c4b03b6009c3d1854f013632ba3d1c3c1195d1d4e64f8209195a0544046808b0e1619dc65785a907d21e8c6a381d9189606243a947a3995a32bc1f4808b011a1c2c33b85a9193e0174612815118be026c2db8c4a8ea7026c94746199a7234dc38c870b18b20f840a583c1026224322dbc02f22ad16c66938c1e89a3099c4c141af810a01748e38c2c81c31c641f0814b054e343c65e8ced18a632141e0813104ce234a03fc07b02a20234397922118d201fc69b8cf3054a34d494982f70b72038464580b5035e186c2d88cdf004e002c39888870ebe1f9c0419217012e4cc20d7c6ad19e6023439782a51a6a16e402e8c330d6a175c38c870b17a2045c4a292a702910386679808d0e5e0a9469a85b90d5a1ad42eb87190e1a038467f8cc709aa2f4430d8d070b62351c098814b125901fe356807b011a1cbc35a85d70d7201fc67c8d59249206bc14984d0835f354c38c871702de332c2b58d550aaa2f8a03fc07b011a1cbc63486ad0d7216dc149807f00a2351c0d78619054e1d4a30cc26719b506be15381ae80ff1ab435a85d724421c641f0814b00fe186467d8c5119760f0409889128c331c641f08ab90f462ab203fc2a700fd16de03d808d0e5e022c385816f0b6e0a9c47e86191a2101fe6af8ce719d6335c1e0809b004e48ea03dc07b00ba2ffc612407b80f601745ff8c3280f7) (ReplayFast.packedGroup 6 0x2a3b0c6d9233d1d7e38f91748c631c2c31844ed8e1a13b231ac70b0c6913be38684ee89e31c3427844eb8e1a13aa319c70b0c6518be385862e89e71c342794061871e01823aec6d722ed1d4e02e8c428e67017461f465180ba30f230cc05d1875185e02e8c388b6f017461b453180ba30d226cc05d185d134e02e8c2c899f017461543c980ba30a21e3c05d184d0ef602e8c228723017460f434b80ba309216ac05d18650aa602e8c4083e7017460741c78b0e0062089c7250d390386394910a8107151c2a4842909e1018602386b90d5a01848e0853080c31f3c023806104260b44046870b0592044c8e582390ce6071c698870d01c2011c109806105a205c49518082838f1ad435685d682271f3c02380612546044c023821326660b42089cd051a61020e0898ca480c3020c03080ad0d7247e412e41af8f9a1fe2070c0e1236d020e1ca806184ca011c10982df25f20b34926808502e206bc0e3804704260b7c166808500c2471c023821305be0b3404292ba80c30994030804704260b7c1668171010a4be4926805d185630fc61683f30406063c11f81db03921eac443875f053e020a030c1af008e084c16f82cd02e2021497c924d00c2071e6a391cb077a076c007804500ba309461385451852307c05a80270262025c02b811d0ea201ee442877a80c3011c10982df059a021497c924d00f6018411f407b80ba30ac61682030c3601ec62141af808e084c16f82cd02e2023497c924d0e1a1c2c6418c7d18fe1dbc64a8cc307e606bc0e38bd8835f011c97c821305be0b340b88c7d1986304463f8223057e1c643868d470296312409881af11ce241415983c9078e447a0e3c70b190a31d41018677192616a405291c3036106be38c83e0830302640f5802700ad011e023805d055206040d792bf0e2e0bb402381c7238201746178c23184e0b5c0f980f9184107ce02e8c2d185e4a0c60f81f303c228a20d7c04700ba06bc154c1c7186506be02391c10d721ab4149871703020bb40d781c7838e0e4438c804524b202141a541c781724a9c16541afa38201746158c2f1846309c13382d712d9060602382a9035e4afc02391c10d721ab438b81c705d60a3496487cf256607d40c082d4838f06bc02381c70f9e4acc00780130596021402282d5835e4afc023805d187230b416a861b1885071e26780ad038e011a268c0150679133e0d7804700ba30e416a8c4300ba4afc616861b07ea08146138157053e020c3af88870f560a5496481db0392063461442d580ba309c0ab8211257e1c34385807f05aa16a433b81bb011a1056009812a877b1c2c960439580ba30c20d7c047035e0aa602e82a918650e4601887190e1a4ab21a5c14f23b906be02391c10d721ab414981af055302b40e3c7190e1a01148e3800d00624aaa0d7c7cf238201743868c2b1872309c611820902ae099c03d8c4307ea186c61692851a8e076c6148c1f012e009c2a78393155d01ee02e870b042a30ec14f83e901061d8443a87a100f606c40c4818f03b230b203dc21500ba1c2c2d4866f0d1e31042d78c36808f011c03d81af194e326c65182d70e2e0bb465192bf194232740f881dd12a506be03d8cad008e4afc9a08cab05ee0fc410f8ca71942081403f8caf196a0d7464d870b02ae0294041875d0ec2221443a88050fd20d242d4866f0cee19e42009319196501fe108870b0b8a4bea03dc07f1a6e011c95f8d0700f606bc152861b198e0174619829d0c3106be0e38cc702a6346405192bf0eda34d4041876310be20bc3af88870fea0bdc6838c1b1a7216d42008d3d09aa155439983970a56185c30e83bd05420aa4269407f808e4afc556804700f61c5c17692bf00fe0a9c38b869b17fe340a03fc04700f61c5c17692bf0b6a10043d1407b80fe34dc02392bf1a0e0e54152861b00ba30cc0568cc70e321c5c385807b1a72186434a802f00920e0c1c08d3b0ade0f74699855707762d7203fc07f008e4afc556407f808e01fc15392bf072232f203fc047035e0e5403f815d054e4afc3ce8d151a1e0fd468580ad0e1a0bdc041875d0ec2221443a88050fd201ec33c8cd9257e0d2a03fd2bf00fd0e560d780470422017438584010ce619dc33c868f0b520e546198d37198e071c69c84151a6a34fc05682f706ba0d243f28885100a105c2098557077634ec2678d32872b011c108870b035e100433b85a90ce61a3c33c92bf0e1a05741ca8d0d1aa619446a58d57040a0fac1ae80830eba1d844428875100a1fa420b91fd0699133e0199132872b011c95f870b042206bc20086730d1e19dc2d4815d05aa19e41538394875b1f249594395815a4afc65e8d0f23ea344c68580a506ba0bdc1a487e5110a201420983c107590b5602e8c2d053e30ec61b8c41040a0fa417b835d244d06be16a81af1a6d0b5616a8047257e3434665805d18721c642db8c5d029607d4671813103ce233a16ac047257e352438b87190ad64afc38684cf09aa35144f1407b815a084495f824300c3471c0fa4047808e32b403d8ca71a52328c38b82ed19360b5c03082d5196e328c38b869b0ea632ba16acca70f9e0b541ca929485ab028c0ab80830ec221d43f482d50146055c8d742d588021c3438586790ce619b404585a90a960b54655406180f6011c653871705da328c64d82d71966326c02e8c25195a))))) (q (q (q (ReplayFast.packedGroup 6 0x40dc0f58e5ea24b196c3e5929ea23f3a940988e0c98f331e43b65081a102079c0ee8e64a103394c0f08fdc9eb715d42cd4f2785a20bb2776c49f1d37107421d4e498daa45ea71fc41b091a10ea71cc5bf0d81372e3b7873f0d0d371e3b787f50b3131ae1f88c6a85570ad41554d598d7a09826abcd591aae3aac09a8e489ab335647a247438e86220a6b2c42909e1358e3a0843a9abf1b643824d5d827204bc71f4c9999321db26adccd70871356674d81391c71355e09781311c2d355609a8e509aa7085c0c881ba9aa30dc42ca89a4939327244d88d4f86162672155c63d038a1dec92b82aa9a9b1c5c6a5c19703321b026a4d0f70922148c6a3c825106a156a6a2c3f105ee0d3c667839c8e5b062c3964d418b720d3269fc3f3106134f61048165245534ee13f80ee9a7300d405581ed00ed34de840836b21292cbe2f585e7165d2ca62f085e50bba2ca269ad10f0dd134ce28b84af0842462a698c3c107763862697c6890e7e21fa694c3eb06be318c1a64d2789aa0e5a691c77f0eae0162690c213047d347e41787a09a3b08740dc4d1b8b06346636f86c09a2f02240438672839307ec0c681dd039134561fc85ab0691344e340822e8493059c05f80f68483092404382409a231474038814e9a1f084c1684d0d88021202685c5730b35342620d84870875341e391871c9a0b144c38e4d038a2631d2680c51308a533fe38f870299fb10a42764cfb8172048a67cc32108b533de356871c99e7114c677c6bb0b3d33b621187ba99d7108c2294ce7880219d2672c83d10ad0cfe38f871c866b0cd4008833e99c71dbc39f868a99c300dc1eb82fb066d337e38086af0b41336e2ff8c8299b31af42d24cd7902e1e8266ac7210e39334e27b855a99971434211845499930ea46244cc79022210c2cc86a70871330e183915e9983108c22c4cbd8c02167a65dc6e1090532de370828c996b0c9c659c42108ad32c6392856e995f1dbc4068622995b108422a4cab865a1692654c7250e39329e40987c0994b15ec3174ca38e520baa650c50f075213aa3c4c7890f41327e193859e993b15fc00c4c9b902e22048bf4c99902610ea64ac2190599324e3d1880699231c9c38e4c8f8306157a645c0d908b132262bf857d0031321e21184ea983b08cc60e4c7389f231ca3e9c7d305b5321606d8260990715ec2d04c81a55e1b9a63fc4bf0ebd31f643d885698f74b544138c7990f645fa63bc5750c4531d6394871c98e7107426f47638a1e13c22dec5bd10021d8a638c3b3076e0bec8974c6f98e2056c6374c7198e23bac0b18f5a98e305840ae81651dd931be0af815d1e4d31b692387e698d70bdc1b28c678692318e67b804098bf317c6e3820d1b95213e234884f2292039a630c5810c5d317e10081ff1bcd317628b814e98b700bc03a4c598a7a10a42754c5782ce02fc0914c558112021c44885810ce515b633e85ab0cad159e2b6871b0acd314e062812298a302b4626c0332259312e0b380ee989310a4285853309d5310e04d80290796016a620c123024e031c2754c3f82e215220e3c589038d30f628d871c987714541ee4c3990d60cda61bc2e50e3928368e981a8835b28340d64c35849e096a619c24318631c9c1754c2f87da20c2616c16d012130ae349871c985305bc0774245842a0914613c6910e3930960068044984715ec2cf4c21842a08fa60fc2150d1e090a60dc5190e3930660b88ab8982f037c05d825a982b12c421087ba9827155c2084c1185e60d1a607c661012130163e687a697ff02dc07b4bd190d60cea5e3c1ab00120d225aec40111212ae6110913a955b15ec31a4a0da4460d324f4c5810ba5278e1e58058931b0e0402549458a321152496c087010a0b3247ec0170671225e4188cdd0e8a4ba40208005068d22560fe85ad0cfe45440d5489390624c4a448c2210ce9223e22e8542911b0214168488b8b5e22261798348910f05b48eb488583f6481c0e4487d8c7e1e7243ac221059921ce402841090e31eb40e4486d8e2a1f6416d486b85fe0bf4360486382be20c2430c221059d1f1e0fe8099004e07ac9044291852203c2162c7c705890a46370828a85130a24359829090bf488c1a4485b812e48ea42cc3f125cd214e1f6931890a307fc99045b3841216ca427c3f3242d21362ec915490970fac933454580ba1512423c375229521163869142887b1b1c21e44418d8e110221fc6c7087d10ee363843a8dd31b0c37446ed8d861bb221cc6c70871166636285988b371b142cd481f90fa207a3bac87d0ee920f643e88448f3b22343ce47fd911a1ff23c2c88d0f09002e43a800a907721d4427479990ea1e62418c88513191cb6442872c8fe7221442d47db910a1fca3ecc7db0fb11f163ed87c48f171f6c3c547798fb61de2417c83d1075208641e8820902f20f440b4803907a200a3c4c83d0f1120364358858900321ac42647f990d620023f8c86b0fe11fd643588468e6b225c39a47e9912e214a3f2c89710951f363e688628fc71f3440647df8f9a1f8a3e5c83110c11eae41888508f3720c43cd47a590be20ba3c8c85f0f211cc644387308f47221c3ef4797910e1e5a38ac8950e291e8644987148f3b222c38a477b91121c523b7c8910e291db644787148d5721cc355476390e21aaa39ac86d0d55002e39a800a8e631cc4005472d8e5a) (q (ReplayFast.packedGroup 6 0x48862ee9220a627028c9954d13814e344a694c0a11a51213e0b1884e8adb0fe42b648598142216209ec2b702794c0e0139312a5cf0d949734379a6060de2776c4f91dd9483e31c920ea407143c9014d4187f23502597c5dd165d278e04d89e290a702944294851814621426a1c3f11a85450e2899142a71b064c9c6536d87d24db295ec16b25794e6e0b59338a64b009499252bb8a3a4aea954c7272551313e0b68c4ea3d318dc8f4486182e22182684c4ff1a11312e05f8c4a908b017442253998e1a04a400a870b024e02341db8169008d4476361911ca6fb05ac9be53618b824d828bdc72122f5444610b9110a72f16e4001539588024e4e10d8090a20b1d0488253918962114a9c7c211037d4e3613781bca71718fc2cc52d7812a016496b8040a7131af42e94739813e000a338c3ff043618ac338400380061ce29c3c40102e2151a924c18f24914e1615982b711c53d3615b8926920b13e44824e419c823d34320863f16c13d367208bf30c8a2daa720c6370c7618e45b14b9d948a190c5ce49058a0e14144824d559c8235547a653838a261152598c5e916612fbe2f485e30bda2fba9c0c35f06e14c06599864d16694be64d685e1134d213697c884c908f4be46ff88471c054be698092f8a6ff2694598c5ed14012cae187830d13352ca62ed85e90bce2cc2593cb2b16522c9a9bec0c709c92ae60548ab898b702a462d5131806244c29bdc50b26f3108c276537782d633ea9bac09b07de153a09ec4fd02794dce360886b26e3161400c536f8e4e1a6a9b6c2f507760e5a8b3c19122cd4dae06384e902554da601683690b2a0c4a95ec3fd25794d9e2c383a70c5d4d9628b8ca8a6c70a1c140919d0d820c0c00c466f82da0b3a336c66d011e19ba9b0c6af0d6a1aec8ce935f842206ea9aec18b03524d6e0d093598f2e1e7a649c367079600a404d83eb05e6324c93187e7244a1e8c4048311093e1042649c367079600a404d848d09260c446498410a6af123424984991721038e17983eb079600a4621854f0eaa038c9128346a6ab02b4940534f8c8a1662910c6cb0ae6488437452438b72490a995c13926554d2e3aa8799033d4d2614d9345849e09829a0c51908b14cfe27c841d08714cd643c84f9083a4cd299ec18b24f94cee39e86ec9a3f347c2af533989ce049299bc2df059d4cd64088438a66710cc3604e41827204bc72053318fe6196a3ebc82f0fad4cb635886bf05254cae0f58056a19f089c15c82dc86e3433c1b5837121bd433e8658377219d4ca628d8336a64f143c1f053258272025c02c53238dc20a4a990c6bb08b14c7e31e8c78a63b368c6d383531b494c661b48df2a62f0d4c6c852e786ba4b9a98ad1190a3a1162989c1eb00b54c462bc859ea61f113c130530d831606a2985c1c521f14c263a086eca60f1b348bf530586c20db46f44379a60a43341bc90cea60b0dbc1b890e2a6070d641b2836321a94c061b1835f06ca43aa90fc203243d1ec63cb87b0a5ff37dc1aa8deea4eb49d426952fd80c2185a74dc4f91d354bee7cc835f1f293ea67d4835f1f554be697c837506ee438a97cd0db06f2437a97ac6e70e6b1cd443b52ef8e821b9a973c3571bd54b962ba86390b354b7635d86af08fd4b46308860f0af216922eac35921a517462ea86af0ba14b360aa8e069e9305547a14e4d86b241fa71ece3d1e9204d47264e3d827204bc71e52c9875218ba95ec4e70a8d4aee03883e4a56f146c99452af85ee0e5a956c50d0e3935e62a387329ad735a46bd8d67026235e26b4cd691ad604d46cb4d69827204bc6b452aba53a3742633c4ff0ab5000e004800318cd4aa611c82eea53b0d7c1b5907aa537106c21c4eff9dfe36d407f8f6ca53337540808d88a52b03e46c45293a52603fc0828e8ca5273aa407d8ef0a117422c2dc909e9d2303fc0828e90a523144438e528d81b6098a944ccd904b54a1e2bc85d2a5030e0c026527f8c5618b42e6527d83fa4a3a39cc739035546268c482daa4f71aec35f819aa4cf031405d8148a4cb14440a7526385e60d541a352618316490e10581aa805f00bc92151bd806646f292fc39706221f843fb525d8cd216042e64c4f843a313a92dc089010e19da92cc2fb075d1396272812aa4ab46740dc525182b602d4073524f86061b02925c2fb00720062924c203036149160a18cfa98b3143c1d08c58a48702a4024523b8666169291cc1830fa61bb2919c14b18ba48c605c812aa45f0ffc31383030761488e3b7880d0c3d488643c88430b31474e02a82bd23a5487636586e6a437108490cc6e10d8148263229208a42f00c40255215897e1eea907c30d241b15d42cc520b8a2e15aa904c30b0bd61662903c63f09fe126c2f4830d198d47f615e91fca4070ea41f151af8af246ba900c3cd100621228fec64900aa47ee3b787f907a547d63708478a3e3094c06a8260a3d319342bb861ea3bb0c641958018a3a70504414843e89a3003426851d1806e01e28e3cdb920120d6480551bb8dae46e63918702a36f1b0c253850318f146ce40d846c9c7f141c0678e3ea35f17dc2cf5177a2ee16828d6c4090d0d357e25c8d5ea33f1afc12e518b9a3e156a8bdc4b71abd45de35e825a8d571aac8bac8170871455628e83e0a2a3197c34b514b8af216828a1c4bb08a544ee36e847ea267144c2578caca25b) (ReplayFast.packedGroup 6 0x52fe2598caca97b147419f54bb861a2d32a15c71f0db60a5ca154d4789ee124c6a390f6a73b101c590475f8db212e43af470789721c1a0f4c5750d12077c0f4939d0c41299653286370c7a18e453354b997b64b545df54b7908e26ba310c5750c4152d68a2920ca7931f5416c4f0f81ca3c3a903d207279152ce06d814e904f209c23654b187fe493c1db542187260f325b0d42116c152be1879442a95b10241e654ab843e4952589c4a909262c4a58dc4a3091a2c6aa54c0890a911f5639f87d498f71b3463d54a7818603caa52c42b0609528e1fe83b2a94310ac360549fa1fe2ad2978c81125e210eaa4ec2972321526e06b8260a9331c0c38486d90985460e18484070936460c99f5497883e148c8b54a55880e2952a4ac2270d11219619585a28fcb1f9443254938c9a2f8aa48c95f291f089c4c7548d87fa0ec2a45c57928114f76088814897031b349ee4b5583060b725a3cb551701291620e839309360c242038439079a1fe440a4a319462192431d8a4494632d1c31e8a30a913003c00b833697032e0428084f7167d2e065a084fb170134662bc8d18a90f2c2c2808b14973b272c2f2899c948f2e7431b863d148d4bbe35486a525dd1cd636186cb0aee1cd49f253a18a3a01b49d054859726129c58c548189562e4a984d30908794ece9d98adea78b18f4a1d53b3894e2b12591c3a107b92c761fe85488913122458e93c52901125627f93b2891312545918488892b2dd45c8849516292c8e24584a11635122659184891761520e78c8dd501fe3e6aa40cb7d091e2c5aa3fc6cf0d962af2a3ec5770c9a1882a3dc6c318f1137627b855910661372a3cc4c908a551de06d851b28eb1164a39c6bf04c151c62498a4ea17312642568b1a9f433e8485c85571f493e862a985511f4151be7d190b70aaa42fa9fbc3b327ee120aa36c6cd0d9e2a82a35c77b104644225ebcbd70c7650ce31e8a3e97af29cc3248b6c94e329c431e863714e928e651c863b0c7a18dc51d4a55895250ca529ca5317ae18f452a4a538c6e190c5294b6b8f3a1f4416e4a719812190c5394a6da44229b251cca3916d619245384bf385f60ed251cc6410c8628e2413c81f104d29965f986430c7e2992a34c6cf157d2fce5f9864714e1519e3658c80a8cb03bc24154638a0613dc49754618c8e4882a2fc6df0b0a1b025e4c035015601ca499c933179213f449f493389ee140c49954558d761ac4a2a545d8a3201b419783e4a8b7516c27b850116b5516e5af84fb179551662038558a8af239c27b88e8a8ab06d42eb4c818d863202a29d10f0dcd51463658b68a89f1b74360544d81464cf2a25d44b15aa1424474544b8a02140c4705449a8922d7c2848940a89314042818912a88f2e1c27d8b4c9233511c27b84fd1231511e5c08503122d1cf639e86e89a6b18e469a920ca88b191c3ce5443a41a45d68ba88489253141c49451978a3a465aa00d4010dcd5106a0e83b2a87f15fc2d2492989f213fc494543d89f214145ad543b883a356aa1cc30f198d2d5627c850509fe2d52a1bc71f0c0a1c22a01d2e128050eb605683aca86b070c63b47ab8f561fb240bc817109120061a085e5092a45fc43f88010b7546de31e91b6993b169c2d0833119394b86970869ca5ef4bdc34e54338306347aa18c6df051d50be21491f49ab71b1c6ad542d80a20502a15c5f90e0550a62f5920ea84f17ec34a54258c961a52a06c6cb2819493e180924ea8471c7c2ff8694a84318e4a10541d811e0224a0e4b6196c2191c3228a3896c329943248b60a84318f431d8a36a83f106421d541d847e503aa0dc3ff0bad506602a87a110060f42a0bc5a50b42180419b4907920e505c48085011231505e28185091681241e28284ff0a0e241a5a5c9210a122d2aa0ac22303e1205e40b8440a8270afc16c54118af217cc2d0540f87fe1a6aa06c5dd0dd1502e322922099af335c22054098dba1732a03d0b721620d4c8535405870a00cc1c5540387fe19da9ecc41d27b1166e2ba8639228a166a911c5750c72488aa00c879104a43da9ffc6d70bad4ff62f289fca7f705ec47542cf811a0b3a645c519065e322a42bc857107a48329fcc2c1274d1f0e3e182aea7ef023407753f5802600540ec808f076d4fce0b482cc8faf1f5c16e53d78c7e4f5a9f8c32325754fbe2158018a5b74b6c8bf4c778c7231da9f6c6dd08f14f662bb86cb10de4f629f5c81710914f9e1ff821b27cd4fa60cc85a0a7cf076400b83b6a7cb178490e53e38d761abc23c53e1864646ba9efc167017e04929eec48b18f14f6e417855ea7b321e437453d78bce4f563ce93d390f21bb29e8c5f50af24f1a9e7c5730bb618fc6e353cd881a347a9e5c8552793219c34353c78dae17329e2c491094e2c4a426c42d0d81211e4268846a7872f746038b3b17820d0429190e0a78310b40758cbaa77f331c43c53bd814e224a69bcd371ba94eee31c8af4a7731574419c82310654ede06786eaa76b1c942b553b3893a11028add15b0dd94ec63268b9aa75f13042b253ad86823b62977d2ef08714eae19185a4a7530c941f253a78fa643fa9d2c3310b494e8e11c936ea7430cc41f2539f82fe347a9cecce50b353b8e43c86e6963b126c24e848716393b7e7598edf0aaa3b8a995c21b0ce5474e28391d2a467145c91951fd8a1247f291cc4ab2471))) (q (ReplayFast.packedGroup 6 0x4372a2cc25700314f0e33b8698a693087c0dd51a3a346011a977cc0b167653445d244d7806e135c67082fb21e130ae61585a089af135c933c31f006e43c606d9030a1cb101c2af44d7a78600dc03884d7005e0cdc00b857d0b424d2487881f121ca07649b28219008d43c6119869303764bf438e50e5a692176401b8071066e005c0f8869b1aa6076438b808b011e07e4265803700e20cdc17e9159060e00bc872848901e2152470094832a460a6c5a393352a6a032c364848924ce43a6361917f25de21e44088441170e148c5bf50e589964cd40a1808323ea03bc23d50e1823e13c257ed39d15f940c68f8826104a20062700d0f120ca439487090311c0243a41fa85b928b153e61598c80a9a318ec36382b3080e47eaa42c4ff0a022d32a2cc09f29f14bbe5f28b9317c62f2c5f592ef27b1291631d8a44a78700dc03884d70af632943188ce105f6073c9d3d1f100311be616082b3274d135e37c84d703e21a3c34885a10d6a15f4994d3290e39135e10d84d703b202341ff801727d2325402383370d1a30f29d9c6e1085a095c36046f98df2336c2bd85a10df21c2c346868f0e3a4d240fb539d9ce64d762529484a6474e1c2a3854102de4c8a9a4c145266b4d241315267a7862faa8cacb3b06122e928c1cacd15b60c245744afd95fa1bb459d8bdd174a2dcc8c18bea95fb21e44408811105e2bf499f8b19169a51645c94afd97962d6c9ce8558959746545658ae709362bf28cad3b3094212745644e7396762e9424d8bea98df2c245818acd15d22bcc99a919497ff499c79246f9aa2a18ac0e781cd0af61c2c2d285a1212631bc2fa86030cea0224200824703ee01ac37c801917fe0bf4a9146f9a2b2146c21380d30e3a1be422a4bff8c0600bc046952900320bf418f8e73028a1c7437d86ef0df211e4a9a8bff26ba271c58d9482a6bb2c4ca414e73863e0bf4046860326ba03bc13082630d661bfc2418b4713f639cca90535d8db654ca933c0fb1bc139ce58994d11dbd2c4e24f8b1298df54543158c6f0a2254e43858c6f0a221c743959515039a073ca8e81b90c5615ec2d090930b4a54b4a9885f70b86036c01c8c490a220b242c6833705fa21ac2789523028609242b182591e5e39cc83990111fca3c64013820904ce4d72637d51d2a2a0734315857b0b42424c2d2870b18de499c2fb837d0cea1004a9780b7017611ec371552faa3a54ba933c60f22b2170c28d842724ce1b02a8ed5150c56547428895372a73047c21884f0aa6f5454315857b0b42424c2d281cf0e1654b4a9885f70b86036ca9ac0392a660cdaa8ecc6f01a2544612b8260a12701c48aa4c6f8af61694a9880390b4254540e681cf2a5a170c2fb85c50cd216a4315870b00320bf418f886b2a2207dc6288247010a3254a8e812b0a8e093c12c80ef099631bc241848920e6424c84a9089202237541048858aa2354540e681cf0af616942d0952d0cd217dc2e195310072006418e870b10d60c7c06585d9060e070c032802f028a024438e824f04b21caca1e95110ace1214a9a88790dda285aa9ac7bf1022110454e90f915d154462b1816f0a765442a98d515039e15ec2d285a12a5a54c4a97870b0b8601ac00c9533849e21aa65dc0ed197554c60e681f7048e02140a781470a2204aaa97c29b04c554b68ee860eaa571b6ca9355298a2e335205dc0bb017a1b02a93c25705150f8e28e83e2aa4b04ac0a352f9a5f226aaa91c51109d554865778acd15b62bcc5748523230554562bd85a103e21a3ca8a551f818211fa86ec34121b95476048923380ca48caa8dc6cd13c154663208c80aa2f1b343658bb8aa2b07d40f880652a27085412355119e5e520aa87c07103e9543617d85a4a88f1c2c56ec51718e92b1e56e84a3158d2b7656e8497158950f6a1e9446958f1234563550b894a274a1cfc39f226d54265d0848d1779541e1f0839f98e20e7c8a04a2b894a12b45155505894a292aa81c4ad094a2c62520c4a509322902a7dcced29f52c5ea818b169e5f3cbca81c4a3091a2c7a797cb19092e2dfa58bcb7d092e2c5a796ca49091a293a6c6cf2f1b1a0d7c796550188fe30a423c54ff8716501402254fd8aea4822a7dc51706421eec21283dd2282159aa7bc1c329ed53e61af8002a9ef0e3c31154f58aea187a601c5df180553ce2f585e713554f5e36293d6a9e30c1c91054ef8a0a2702a76c4b50add53ae25a8cb0a9d3145c2b754e78536096aa72c29905d5466e36b87210982466aa71c721098215baa70c0890a9507962ed864d03c9537e28d8454a9bb12645d453f7a9464fdaa6dc72722e20bbaa6cc685236151ae27d946aa6e31b7436091b38b064dc2887c32107b93d6ea2f8018995b0c6c22c4c7ba36621da433c639221d209e2488c7a8fb712c4656477b883e209a39ed2b90821166e2f382270e7907a63ed875083cb191c36281e50f3a1dec2cd88670fd21a240ee862083cb07a4433884310aa3d6c0f2862090af215c31054d7814e1a0410091b0a9ab17744f9510f8dce443c7ad54d3903621daa68c1831b5203ec77a48278daa039441354cf85360972413c523104d533636b85f92371532e25f8b20a9930c3ca644827904e136aa64c30d161d531e48687a50a55510e31c85e9061a128ca2154c5852e096aa61cbcb09f22e4aa49d49317d1530627f84f7170d) (q (ReplayFast.packedGroup 6 0x2c141d852758d261c743868bd307660c741f252198bca282a8cac42924313a4e38e92c702953606047919498f3083c10a863098df1e4c615c57b0e1630aa5d2c20f03a11e4e28d8517273a31bc2a285170a3a146c28884f50e364f643c99151174931be38d93d918f2151438d84f50a22146c28e8d8127b21b0c34e85d918dd360628e851b0a221c6c2a292750af63a4c6c085a49a4300cc0254c798be61a72637cc6f17ae34825d2cc6f18f22e92aa6c29b20e5552e0b380f0aa4b414473581eb1fc545462f99150a81f094ca9251db8116476a9ecc71b0a2e146c2a285110a3a49d4a088bff0d2a17649ce94110a22145c28e851b09ea31bc5eb87930d86348615993d4984324b46904bffa4b630825d2ca7716e62e945ff8bdca4eb15ec2d285a10d1e329431882fb041e0ebc8cac089047d151604187270a8a145c8ca454581061514393851b2329472e8e5896b03c2134a4f1c02913c547d68df84d8a3b305a409545458e4e020c2a291958e3a1ad42d290dd8296053caa480b924da00e40238edf85f600626c0c2fb281e0eba2a2c51d0a2213d4041848928221c9c76f854504b630d417582ef22ee1afc35982350bb20b440b8816d090647d45eb879321ba51fc15a8c808a8b122476f94110e4e0a546c085110a3a13d424494110e4e1a549ce85d90f261b0c2a24ef5876a15f4a864edf8a3a14442bd8e930b4a0bec8ac9417075e035c76f4e939d2632923c9cba50f262faa6c0cd810d1e0bb4aa0822124a53606a08851d0a221c9c2d085a70d3a15f48ac8235066e360433b4edf811a5492749c57b2a46364e0078017282d360604680392a4929165228eb31b0203fc7494489847207da041c0830e4e364c24493652416448c263853b0a7245c4a6d82ed26de0a5411082d09b27146c06d92a10e391226041802f091214440a28261273a1afc3598253049e132ca80854101e627ec5228ede98f346545b94a458f2a364c0828ef48f2b03e407d8da88f27302c59d8b73148a2f723c7c727047207c490882ec8a8b2f5ca3f93d9056a31e2244d4110e4e0b4c0178679025a1c7435a839507921694670804705be13641e391e123b205241a592ed02a60ef405a84890a9a061c3c7879323da1ed408e8545237e076c03281f1045a30646a98794a37f1c2c8df927489131ab435b93530ca211fc24451d999c2011c38591d92a92456403881d724e9552600b80130e1a04ac8ec808d2a8f2f4c023554586020eba145c28f051605b407854e1810a538258ecb1d09e1550ea468478aa83088433b553f9f8e380ca9ec0ff1e7954ee1608ac2a3eb121423d84888107020c2d2857f0d7a47d4739d49b1ce554ce36193d4a98715ec2d253c5849e486298fc3a507b90a461488288a30718f45084c6fa30631ba97dd2fb1b3d4bbe1ab8df4a4cf1444218811f24ce523427852678a2213b408f8018a3eb020c874c57d0b49380632489c097ff0ae4324943a960b15f42d04083a822020a10ccbff1d9d075636f94590d81020e01b8f570432076c01b802f2a66499c67080830a2e1c94a8e869a810700dc8788ce103aa2ab49ce821901062ba45848b0315fe2c1436384ff0d960ad498f4083806e43c49ce802f043233840ea8aad1c0219447f2859d0bb20c1c041831d2652098406580d100320a6c0cd8279233a106450b8afda612274a041d39d1fca33840ed8037060e014491b8337010a022492d82fd0d361c6c0418beb16e65214977408385724e74017865105364cd4065814309e2020ca6090e915f9380601b90f10995075601b90f1273a33842ce85d90432076c183802f1aa654dc00b8251066e096c130851d26a6032c0a1951d0ca20a6c65281d50116023c0fc808309de3804a608c6f057243a45d28c0b278a2f72874d4c12986106435191f521d154e64c182c1133129562808a54aa6f075ca918ca4a17312ac85c5047a0b63fb40ee9046a9871b0c376953710f15306a6094c2aa6f204421c879d0c7a2e7a829c28f207f030c3604fe5a0a63f940ee903e843300dc10c8f5689af0d741bb8dd0843300bc26b8037043254ce055807707ae08fc10892fd2a631a4c88b552f8dc2213210cc219006e3d5a9ecca7714e6292c52c8a6f1442093436193d8aa4718d433181d09eaf168435e857d0afe39ce1308a2b81a2006210cc037043243c46704219843239cc2ce85d909ae00dc8788f570a3a0c74a8e869b0e2e1c9451594e7265309441298018945700dc183824f186a4cd451580cb01a200640cd8279233a10649944f57806e48dc04380850112496c166869b0e361c94a9795311ead43c618f90f09eaf0cdc8ac82fd2a4604ac14d84cb14563d5aa98d237010e02141668047266a050c06d84ef2a6a1b8486ed48321b954be023808302864cd2a96ca6314ee28a45eb82b3290a5486361947f18f1516612a9458aa3b1a348d1871caa2b09c436054d188ea11c43604f579eae40fc1539072843339cc2ce84d7006e0754043821b00ee32ac34d8725006e075404380770a3a0864023808f043607e404581d7032e459c2ec8307005e096c13080cb02864d4c04184ef053628ac7009329083247d4a41532994ee4c245254e738b3a135c3858ca50c6a1a343319117265128ae5158e72a653074400b80372651520e5318a590a46294286eca63145e294451f8a6f080e) (ReplayFast.packedGroup 6 0x34ae755d5849a0ab2ae9c16b024557460b780f4ab9f005419c55cd81f238528f5c1fb23d5572e1e5932526d257263ef875aab8f3afc75d8ec91d963b4c2ca85af13f95716ae285af1fd2165485149399272060c47655c59fa6165480c546f8e4215ba7d0cfa128dd570e2fa85a0ab83064410b81b8ab7f02dc95380eeaa9702fcaa555bd81ea03cc042800d00914a3e916834900124a3aaddd5bb15fe05ec47a55bb830605e44a04481842a1cdc2404c1386b6304aadcc2fb291915661fd83ef0ab156de1fd865cab6b0ea43b155b3816e03caad8c21f037d56be0b680f4ab5b14d42b255ab894a141ca3d4cd38a46334a3a0c741260d56a61f48412a9c71c84a7147078db21c1a67fc29719fd569e2c185d2ab4b312c24155a38e1a144419f55a187fa0eba524ca49093e2982796c4ab094a290a520ca411e59567e3858d06ab3b14641f2559b8b02173aaccc42d08fd565e14a9190ab2b13f4ac9c2b70f39564614a8c34ab1f08e4ac6c72705d945f6386917cab171b0c28482bb27a94f2e9e5861eab13450423c55878e42130438049a9934e26a432689aaab0b16e42d6908c8e7307f439c4765814e1d92348d3430d22086c31583ff2486076400b917d0761560e053822b08261f8c3db558187ee498aabfc3eb08c6498aabec217012155ee1f882f7068d4e6e05f939a886f0bcc1aa8437062155e6315932aa6f315ec31852078a1a4de23f2c40d0c7e481a2ddc7e50b7555de04f8040aaeb3c44234906caae714043ce5571a0f216e4836556f87f2062c42f556d871e18baab5c62b07614b5608b92d4aad30c9c65e5145a28a4d3aab3c0fb2acb03e46d6428f8d7a1abc1474dd19b7216e46e84d639ac61b9a134c24d058209a2ab1c72704721a5aab0c6c1088a09828d7c327235d557e34881f6aab3086ca7acd4b03b14ebe28a93aea62700949894d4989ee3522689c2011a25538e36c9558829b14440a643e380e20f8a9f3c51529c54c0e31c94f48c4318e4310510f8a32443a494c729241524664948918a48718ac9f3520d8c72483255cc1711571026604c930299fb142c67e4ceb8a1a33aa42fc5b910be490aa22c6c5288908c611b82310121557627d876caab700e48ac80deaab312dc380555780720cdaa8cc25304b91f4e3e986e8a5ef1784a8c482989fa1074067843b105204f2763d2f70d2937567638dd501f63c62aaac1f703ea08c40ec55538116023433955078c6244442eb52ef86f237b49778e02a94303ac23f548781d60a3aa1dd4592a5d49d616082d89fb31994a044d938d621acc0644c698afa0c7c2cf4c2b8b4e16842be8336961f13e4a1d428d8d7a1abc1464b058b961b0233dc17105991516a4384ff0a0a2c3a24ac6df0ba5020e0418545092a50440fa81f71aa608ec6c994a1066201240fb851d18560ee411981f503b63f949f4915500262c14349868f011a0f9c1d083fd222e04ac64a8733079231a41c886190696057c013867a9b27020c24a94a11b2643c4a834d9381061254a5081f70a8a146c93a868f0b3a364c7f28ca51fb24cd2aa8c04b0729553e64a8169029554ee2bf85a0a7d34fa40ec552d8cbe199c0ec551daa762c22a86c3b3008d541e0fa94a12a0e16849f4857b1fc9541e0fb859d0d26364c962871ca9f315fc6c954a183ea07dc2d282330afe15ec0ec54718dc252829ecd25b0d353f960fa81f70466076224ad4110929346e515814e8f27093c68d4495a7b21254242879301063f94a38872526ca1c2c38695070ac93f963c9854528e21c949b2870b1fc951c69ce8494a88312ac5a0541d8cc631e434d4cfd8a6633f294ad47114c11256a088494a5274a4c6cf92951af9125624a87250a8a020ca20912f226e0c74a0e8bd3222d5106a7c84950e4a1e4c2a293651fcb1c34a208fe4a39713648e583909fcb4d9435a85a10e4a54747f2869aa9f31254a42c70b26c9125624a93d98f26036c87884590d761692878c33321e14e8618f842508b140e632f86309fcb1a4c61080470e39125624a8a16909b1b744264415882a07427ecc5a500723f6224ac49518dd39ce92d869898df1684354c6bd0afa15fc73944958d521e4c04183e10a8a17cc81c8c6f0f26020c24a8251049e075ca96814f04b2132c7f24495a0722f5c2a286a90bb21bb443c881118de526c130825b01a2485c14d91bf092a419664485a4892b032c7fc83072a6a125436494f8a06f420481b8e5f03d63f5a7fcd485172614145af46a98f26020c35486bd04a2094c2d28edf06623fe2354c5450bb21bb443c88110f7e40e43c980832936132c130825b0196034490b829b0ca241941f283070b3a3b7c24a82b315fa106435486c104f2066c0e182af0222052a24acaff092a2ba2832cfd90afa15fc1da814d003140e62bd85a10f261c2c38e80830bb21a343768ca510f220442bd85a5060e0bec7fc93a107524ca4a608261019611044e94ff985f60cdc01c814e9fb35434a0b4e6789fe274a730c70d27b1395672a90391cce079c7ef4e559caa07740f58e609cab39540f08fd89d0f3fe474381eb20c94f66a2c9194a37f136402391bf07914b1e27f855e98df1e4c2a2808318de30846c08b05008e1c7434983e124eb49d40088f56a4eb16842d386bd29360cda582d275160a4b1c2be831d0b3d4b1e1db8c9d029b034408f814c960b)))) (q (q (ReplayFast.packedGroup 6 0x110e2a28b19165a2c4436386450f390dc63858edb0e3e0dc42a092ad09850dc61b88c23090a0d8429086d909662dac221870b164a2c6459094bd11fe033c8cc91811dd9110e58c844316220c3c59644438e3e110c3814b6b86c212cc1b8915f0a7e1c7c34e86950cc2088c60e917116d51f5e0c187d70ab52daead18acd164a2c645178b1111fe1b1c3248b6a86e31c2c76d871f060e12141b0852106e244fc2a087030966110e5928b191642530499f8811106a156c0c1829915990dc6385833f089658f21b0c71f0d3a37c46dd871f0d3a0dc41b08df10e16110c225833e88871c7c1b88d9108860d741b2869d06c233fc37b8dd299ff1c7c34a865f06e235140b88d9108860d941ae8ddf25c237c4b1d8dbd0b5e099c67f8abc9a8b1c7c34a865f06e23644221835d06ca1a741b08df10cc24b8430996412c7636f42d78d9b08ba538c2a384cd1906351419a83a91bf1366e38f86950cc21a741b883610e1658fa6c8cd9b06e237041b2835d1b2137066cd83712c860d7c6ca4d9b8e3e1a7434a837106c21984385816f08e658fa221c71f0d2a198434e837106c237c4b21835f1b5a110c6f28c1902e202acb20932688871c7c34a865f06e2590c1af8df10d3a0d849708d9b04ce37042218dd69b370dc4b21835f1bae1c7c34e86950cbe0dc41b0866125c237c4b21835f1b5a055405283eb08863704b228d9b02d6590404880ab264f4c9c01c80f91b05591610485b3068234aab21c71f1bfe3f04b21913d02de3cee07f8f3aac871c7c34e869506e20d843308df11f8202140559641264e00e4770c1051dc158fe2a48edb8ac20cfa6f8c3711be24b9c27090d306b237fa270c35f06a637ba1b0c847015a012401984e106c20d5c1ae90d089c31384869835521d513861a9835b21a90dc6270871f0d2a1984970869d1be2211c6fb83712c7e590404880ab264e003401c92f31db6559c79b5641897a12cc2a4532799060cd419d82fb226e4c9c2a3563f89c237c46fb816f1e6e03fc7dc44438e1658ec22182789be31c7c6cc869c89c31c7c34e8d9909c136ee056804e9b3302b402644e18e3e1a5433092e10cbe1c2c423963f1be636941b48de9067e0294225856109c258ec6f88dbb07d258f42a38541270e05bc0b5845d1bba363c2d98d98ac7f1c7c34a86610e160dc41bb8fb30e3a112c2b0963d0a8e05bc07f8f32ac7b143c641833489c30f5427095dcac771c2c641963b0382003c00b833aac771b6c38181bb271a003c5e84b458a0e14245a256398842513ab1bc40b0abd58d620d848b087558ce20e9631819e10ea8bcd0ff22f243e2751c7251a0935566aa8ea2ac5f12ec6584cef864e33bc8a1562d864e435aa62c4bb27053ae60f381e11d71488e3629222a23f1acc35e85cc9eb33e4407f8f109ea703ec7624ea59eb216bc7a94e9f8bb20d941b84e97849e5312722d11f1d2d38f67218f41026a3a925b5c503056e05fc5b54db18db633fa6b8c1351c8935be71e8e9e9adb35bc6d88d6d03ba35c26d8c1e103ce36c29cfc503273d4e263599388ac5738342ca8e18ac53152428584f0ac4f1084257847eac4b113c19d4dc3a44a0d226d7d2e91d6535be6b78daf03d6370ab11c42909e533e625f8cf8ac431acc12d560b8af2582a990c519065a4c8465555d38c7614243ce5457802a10bc3b195d309d5238e56f850311c550a62f59428927f248427f893e979724d42818bca95e3515c28184fd15e1587e0fa961d815601d2a31d463127613f45e2561b857a140c3ce51cfa39e1662b0cc1fd0355585e00481aaa96b01a40fb47dda3ce1f725c5c63929691f4e36787d2886f12ac5c5402b805610dab0ac6df0525584e2c08630a82b0acc16090f905b2070ca0a5611aa3e5402b07c0392669583610e81b90326096ab05d5c10bad582610e9254ac0f0c0427183b6ac0b02ec00c53778ec64ddc2754cc7998e3b8ab01c6c10bae4674b0148fd801e23f2b01c21d04fa06e2b00c03500f157fe15c82d8abfb4acc128825aabf7032c99a55f98a320cb4229543ba8760062afac09f2be957de0f891beabeb028c0538da68f63027c0fd818d0042077411487b1033957ce2aa8186abe3028404e8f86abdf108cada52ad8e1a4ab28aec6cd0a464572a29d54705f6011aa14d4290942514aaf6d1330a2612bcaf5c03908a540e62c09038abd31a3c33853978f3e1e5c0ce5391817202f427650e78a36116286bc421272140b632f8c609c6f04e40978e36a05741b42d7900697332edc2468b98a04f07f42d7928e9e8f0fe49cb4095812a0102759c157014a3372757c51908b53ab6185934e9d4f1b1c283879c9c97392c81590d70b72439a725ce4b204e16ac8164e4b8b5e16b486c4e3b9c7604d40978e4a9c7738ec09c8f469d3f3a7c70d4e999d32383a4f4c67313d219d2751ce211d4604c47594e9d9d3a04c47564e9f9d5e04c474f4e999d3204c4753485f9c32383c70d83f903160bcc1aa885eabcf579c5008a130bb62822af3d5e713fe17844fe55e78bba179c50355e5804e07ac9a58098a53308843394f19a532042c07f8f189e1b144c2b74d879b0e042c07f8f0c9b0f361c0808dc884f306fc0dd82792339578e00e80271b6d57866a581d0abbf3b841af8edaabbb0ff492c55db832217140dd55d98dca1842775c1571dd5575e9cc834aab9f) (q (ReplayFast.packedGroup 6 0x22c41d81b8ac9f09940dc564d86ee387ab25c0a118c9581e3189606ac93064470882071c4e592460c8e2308d2386ab24c1fb2b52384a07bc16d01ed1f2605682110376011436f8e071c1658f47128011003600ccb158e1504e6385c70c8e251c3e0da470580a5015a386c1f582f30f921f9c3f592250f461e948ff83131c220ee46dd927f291a0ed471184cd0aaa11a42954193a6c20fac10880a106be064c272d647004238320c9cc470e8a1d248f383490b52354c0dd81bf1c22004c0c98283050e1b0470b91ff02a205940ae8e2309ca3822b23c35f0f9959160dc801301e5590e1f482f50731217e70580a506a20e0c1c08e211c32217cb218d450d02384cb2281011c0d59160ef83acac8700b417980a507d620243f192252afe498c1a48e0708ba117c2d48e231aa605bc708818d040e002c66e80b12c7a03dab20c5a91c3e0844709821f1c4e07e405383ef0d024492003c16104ce48ac902923f000e06c2b1fc1b123aa4942b1ec15502ae1ede70382498506385a115ce1b0b8a38940498089010a021c1248d670efa387c7058e1307d61a140fd81dd236208ac0ac87b71c461f8c3fb8d451c41092670d85c51c4a024c0108365008209243a24d298d0a387a124ce1f04920fac70d42499c16387c0498085004216a46238e1b1a5211741248205040e385c71385c90b9658a4b1dc0ff1c0d58a614180f7207f030481f424981fe20c4703815302ae382470b82830491576e07f8d66ab5302b4ad1cd672b3703fc70554c181fe03bc70353df88ba11a442e539f82b2382a971c3ed25c54e6e1f78e1ea6db05c431596290a954cc630981d8a64f31749cd52b982ae07fc41851ff840a48aa796ce1504ee383a68ace1504ee381a3e4c3491a2a16a42d78e271c1e1f249a4404f9eba013a3fbc15102aa054c7038e0908e602fc078404f814a0bdc1f48f2d1c263f5402787f7101248ac0ab815902aa054c70b8e231c0e382405f91ff1a8a49d69798e20a3ff0fa433c86811c4e306468b8613073a13349ef8c5d270d460620086729e5b3cb47118c511a62386405680a507d24d540228e21001a304c40492252af655fc22e8e07227f05bc0784f2d98a234c405283e90aaa104440492252af6117c9aa8e20809f0fa417b9225069216a40528fd5009e388c0ac8555106220144298f2d0cf21a0489f488f8cea389a027d2252af61174027815502a6381caa58e08809f3f541f480a523be32e4418880505ee48941a485a9111e02941f48e211826351469886790d020e04027913f9c4e434604380890ce9223e1c18e1b21a215348de804d1c320214044835326da55ec266888ea1a30fa440291bd1c3234c41a984109fab07e40fd81fd0402384470795db1c4d3d761a98e1900660d440254f47831607f41f580a7011210041ff8e231c3a382c0ac855524fa20c42d788051c4a3cb41a98c4d1c313cb61f58411189a34c2646ce13014e08043408d530456077470840098012105a602c2df1c29217607b8e069077064c13047f399ea217a3f6c2f31c311f3605080408bdf17bc1a447ab814e1a1420b452983ba08aa0efc2771c2900261af83f910964d441a681df1c3a14a40048e228bdf1eac2f7465b84e6385232cc0a70416195e1af8f468be30fac70f45ad814e387a17cc5ad191900261f585f110ba1fcc912880506921d94178800905e60ee417c8e188be305441008681014e0fac32b86130be20d2491288090eca105c1dc854d291a4af400a8e0902ba056c70b8e07050603ba2f8c2f12282139c70481531c150be6100868107d65774a4684e70c2638240ae815b1c2e381c17c8e0f0b72195c60281aa85f30a0c77d41df84021a0405383eb19ba224c3f187cd082e196428082f705e60be405383eb188a18ec1e887fb0ff21fa43b7862303be0acc8ff41779e5a344c2d5835d04021a041f581770be20d220bbc681040216ac1ae83eb02ee0d342f8c7ed0adb1f2c32d41778d0208042d583eb02ee217432d417780121a0410080a71e5a08ac15c81db0b560d741f58c45247e20ec0d585ef0be2383c3238e0d03ba38448b386130ada1f343f98cdd100a1d9420b850102ee14a4248918a9e5b16ac100868107d64cc43d74efb9c16054c6258e089c73170c71c4ef19de237b41af90d09de30d4c1ac8dfc9ddb191c3228a3e971312942558b889dbb2c0c1608abc9db72adc1608b009d4b28a41608a209d173e6c6cf81031de138b687f8ab69c53040c084810b1d1537e61ea8c369be337c40f381dd1c5937c671481e11df529267968a48996f516465b4dc181da36f6370847c9b7736ec76e83c51c3d36ee1e583bb1c39366e6cd8fd503fe3f5a6cdc1fb040a3f726c8c5d70c1935161f5855706b6105a67fc413100e32e41cc4ccd877656a2646c20b19192dae95c8412922b081444948ff9aa607d247dc2bb199a4e7a430c65f2b351c263848915094623ea384c497091a23e22a2ca9d05822ba2221caab05822bba1b8cc790cc61a5a1b0c70b0e3e0dc438083610e3a4ab4289913e86c31c7c1b8870905321c7c385871d25c21a5432f83710e121c0435882790db21b6c1b0866110c2110c28595290a9605ac5668b33151223fc59082c1022e3a947ae44438e3e1c2c38e83710e021b6c1b0869d044644fc2878c8308860acc566444388861f4454492751599) (ReplayFast.packedGroup 6 0x386c1fc865b1c1e325c703815b0f96313e9988e128f97325c703865b1c1e06c470a82671c2e1f2c68647eda6a238720d8ce1b07f2325c703815b01024a7c8e4865b1c1e16e40d847cb9c360fe432d8e0f0b72325c703815b010209941418d2a8cb7196c10b821d0cbb1fb4708465b989e004c32e821d0cb606e232ec283192e381c2d48e171b2638942e28e271c360fe40ad8081253e1f2c1538e110cba4ad26c9ce1b0be2325c08885d91b26087c14185c91c0e056c70d8081016200540068013000e311c486914726f647dc9288e2308ba10042a5843103aa06e26c9cd93223e173435d80c8a3ab4754924552f8efa568a9bdc0132c9d4cf6902826503794cc62d685b922934cf4706465d8c261972313c6270ee1325e0608260840b0f9c009840107fe386c7118e1d09aa0bdc1024771876e0ec428784ec850b17c470d4283832a387a0d8c1b103163832102d331073902060fc8013050a06e41418e271c36081414280810162001c623826504ae325c2d485c50b9219a45828e252a5e030c2188e070a96388c8fb877125d2594c1ae8e1e992f0a140fc8c4f802606ea141c28503f2004c0dc820d1c2e196c1424205850a07e400981b9050a0814713820d26f508ae62780e6840b0a140fc80b1002608ac20083ff1c3e386c7118e1d040a0704132884f0506381c23491f7189f4524abd428380260a140fc82050382311c06182870506385caac8c96909f0d7c7ae8d66840b08ac2d483ff1c3a10047118e1b050a07e40588013000e076470882051c2e0b446278265109e381a115c28503f2004c003809103b238440dd822b1c1951560dd8b058b922c129b6d36d0862152a142ce0f040638440fe8e130412385c1058e2703f2004c0038c4705a20b340ec82571c160b7c3149053050a5734703526f83f2001c937539b800e03c29b1c0f11c0d4b8e0ac92e29d670954a2a945e992f081470847a587de083491541938aaa056470d83eb0f4a16ac0c947a58aaa056470d82f307d60d441a492251012214c33e81939c4a0e0c3d28e208077386470d82f307d60d440ca800707fa4e6c7138e0b007602b43be8cf5192e084c7078e111c2e16e40ab8dc323fd00ee1fe939b1c4e382c70d8e1906a2001c6238d6707120e1c0c985a90b72383c1088cf526c200ec6a9938f0376004cad4960726c6381a0c9c2f307d60d2407f92e91c2a381c23981932ba2383c13a820b1d66385a9cdc3fd1c3638641a88007042a1df41c483871c161a3c00383fd042a1df46b38c47273603fc703847325e657440068015018616fc0ea539b80460fac0ca867116ba384470b8157040a31928f5c2150ef936ee0ca8e0b0b5216bc71283830dfe46f43078e190cf21fac1a992e31c4535061108d0d800e4cda41dd39f06be06541fc820710621d1441d488f8fee0ff470e935125d21d3c272488b832a20ee8958e0c8fef16a43fb8e0f042223fc12147f78b5216e46868e268fd7382c0278e1d07fa001c3f58e13015a33d43478e0f0b72389a3f5ce0b0fee38347ea86790b52382c0278e1d07d606543f582c51c2220ec71385b91aa6383a41dc62b24b51fae1fe83eb032a001c04887eb1c1e16e47138c190436385c70882d723d51fae003957d043e384471381dd29ad0b160ee91b083bf001c0fc82010efa384a0cac0a51c15001e70d81951c1e001c703816d1c2e082470f8e0b014a077c6b3835f07d6000c2dc8e271c3e001c7038e0b014a05440ca8e0f02da385c104816f1c46077c6b3835f25c619e4046808b0b5219d20efc2c503bd17be1a98c10858b387c1f580071c0e05440ca8e0f1c1602940b68e17041248ac912816f1c460234045835125c619e403e8e2108be0d346a085a9111d001e70f83eb032a383c0a882c51c42382c052800708d2388c0b88e17041248ac91280ff1ace077c03ec35107060dfc712888b1c31001e70f8e0b014a0fac0a8808501fe359c2f780072456489403e834c800f17bc70f8e0b000e385c0b88e230aaa0fac05280ff1ace0b1471081951c1e0234105820303fa389c7088e130fd60d441bf834d1c3248944048411082e36ec33c95788fd7382c07f8d991acd17be70580ff1ace0b1471081951c1e02142f740079c3e382c1f580a501fe359c1628e21032a383c0428209000e17be2d792811c490b160808e0a83bf02140264195832a077cb284195832a381c0428e0b0fd63894b2885ef1c4e20ec3e48e130cfe385471382011c1609940a882731c2e0b5c42882c50f5d4dee32d8e16832b17bc71381951acd17be703808501164dec0dd81b90b52171470d95a31c4a01143e4804d0066384c1a88e192c560bcc70f868507d617ba9bdc085001e011470595db1c0d1fb61538e168fd7040402683831c411e9622f95810a5e1e943f54195832a38840858e0a832b382c0ca8e250116311c07f8e071c2a1fb47078277037e59140dc85c708e246723f6d39b032a389407f8e071c2a1bfc70d809d02a205b470b820d02ce24343d2929f0f9648ac91f922502de388c17c95b70c26585c22e937b06a20df43f68348ac2f585c1a7537b9c4638240a8808d0992131c2a6937b0a5a135470e83b707660bec212934085f316e470d41959c2a4e6c2ec864b01160be4707959b1c0e09dc0dc81bf2c8a0654a0442f982a2382c04e964d05f1594e234834caca3))) (q (ReplayFast.packedGroup 6 0x359c1b2802107ce01f40038c6b008238743a283fd23ce388c1a696531a2a4f7a001c04f1c4e00ec6b3820b0506386c1fc83650005013e01d8d67000e085470f809107fe387470d935125d21d3c1bb888a8077064c2d4822f0076077c709403b9c3e08bc0c985a91c3600ec713804f1c4a001c1f5835d0d0a150c10f809107fe0a8c70e880905ee370a117c1930076389c2338e0f0b9617240278e25015a384c70f86851c360d741f585a91c16001c623822f1c0e16f43d58809101648943da834d10a21174b148e16845f119c707804f1c4a02b47098e1f0d0a386c1ae83eb0126064c2d48e0b00fa055411787ab1012202c40292250f6a0d24232834d10a20bdc70c8e171062387401996491dbd08be0c9803b1c4e119c70785c91c3e02b470980930112386c0278e251c16001c623854d0aaa388c11781fb03fe384470b95c1270e09f48ca8548845f05541f588310d0a1ebc0c1822e88cf386c0278e251c3e0d741f580ad1c26024c0c985a91c1607f42d582c48327386c0278e251c16064c70785af08ce024c0568e131c3e0b140fe83eb06ba16ae2de92cd251d119e70d804f1c4a064c70785af0076389c705800708ce150c70982150fd6387c0488e1d07d60d7420082f71c460d2489388528a87383c00385430122092470f4543809e389470d85af0076389c705821b0442384470b921f229e2142233ce1b009e38940c98e0f0b5e077c6948e1283bf386c01d8e27009e38947058007042a1fac70f80911c3a06541f5835d08020bdc71183490aaa489440484111a6200cc02241938076389c70595b11aa64d24b1e8e11001e38340228e1b009e389404980ad1c26387c0fd81dd07d6536201dc04f1c4a00ec2d58e1a8077387c70d804f1c4a05dc7098d9903be388470d804f1c4a05dc709835d0cfa0654705837f1c3211940c992251c46202401d846683bf386c0278e2506ba19f40ca83f91c16351440487e3244a0d241a682f708ba117c2318e1d1c46381c2a183fd03be3372233cccd1c390b160fe83eb06ba16bc3d58809244a48fc5e3404f9c36013c7098fd51c3e065470584671c0e05541f581011c420e0cae68d211c3248ac91282c508ca36ec707404f8fe6013c71347f39c3e382c00387eb10bd013e6cc8c511c32387c7058e1b0326013c711803b1c39119e70f8e0b00fa001c233815902a6388c7048e1b009e3874273812a88cf1eb400384671c26314405688890fd6213c7138e2308e60ff471087f31c192226705885f9c3a013c70d484f88ce384c00387eb1c4e119c7098c511c3202b4705819300991fae1ff91ea8f5b01f49cd45439c16001c0ac81531c4638241fe932709ce150a233ce1b08ce386430ec033131916f6705807d0aaa155c93a8e2288cf0bcc1a983eb1faa065403e800701e21174916834688cb0fac1a98888858b0fac02691bd0096021c70c800f06a60bcc98d42a39c160fac1ff84011c3a388c0278f5d0aaa1eac71242499c3602247078e0d0492389c32c81771ace389442f804c849307f42008e23109e06541f38f471ace00849cf8c64834b389c1ff8e1d0802388c42782f7032a0f9c03e8007188a06940c88e0d1c2207ec9cf82c5253e48ac34287ad244a07241a383490c3a4f7c233846508d216f470382a304911ede0b181650f6d1f2e9c787c99c1617c670a847584ee58ea102c021012601020d8c0f101de11c423a9514835f11742349362818f056469f408184de385203ece1b0be2382c14180c71c1e386c64b8e07010200340aa80ff2456359c080922500f9031e06381af192e381c10e8e1702c259020d7c2051c46031c10b8e11043e389c04082111c2616b464b8e07043a385c0b08cdd035e06c404780b10026001c93c933c836306c47048e1b099a139c6a18e1c8cbb055470540c79c3e325c70380c71c4e1974ad140c78362382406380c50026311ca2a465d836238240638e1b192e00540068013188e06e40dd81d50b8238943e481771c25081670d80b1192e381c102816308d2020432e4205840a383c1328c971c0e058c00981bd2c8206e2102cc971c0e1f2c13382051c2d1f2e70d8c971c0e058c2348081016219761419204840b08147098e1b0cba389c2dc87cb000e099499b8e148f97386c64b8e070162083c1098e111c2e099c8ea91f68cbb382c1028e130506325c70381631c3611a404080b1240a573413282671a82385a102cc971c0e058c70d8081001a16b41028d671c16337408092e900fb388403e804a8cb718ac9974205992e566c70341b19c3617c432d8e0f192e381c0ad81b11c2616b410285a9229106c60d88e27192e381c0038215050654bc0d88e27192e381c0ad8e1b01020f9c1ff840119ba38747118e1f25d20bdc234884f068d081664b8e070cb6383c10282671c2e099432e800705a1081670d85f11c26081470b85ad0362389c32d8e0f192e381c0ad81111c3602040588007253e48148e4845d08d2118c7118e21080230645ae925b0a924db470f80af0ac6384434e87eb2491081632e85ad0362389c32d8e0f192e381c0ad8e1b0102004c003828523be16cc1538cb908ba11a47088e23040a076404886130c56387417b839d099a538232ec1b11c4e088410d865c8363196c7078c971c0e056c70d83f9189e1f2c32d8e0f192e381c1098e1704ce0a0c0d847cb8506) (q (ReplayFast.packedGroup 6 0x17942cf857916d1014e286844d09ea121409b840700a604ec1418bce826f18ec28984f50e3604dc2048be905062f842ba85eb06163ab442088490fd2200c30f83d10c96015434d8a630472562c57f41378c7604da09dc63b10a104de28984f5026e0f34185828317c104de36187ff0ff221ec3b782bb15fe565ca4f4053889613d424284071066176402985eb0ae2167c5014053880e20cc2f285ed0c761b0c02983cf0ff61fe43f488390c3e188c2af8559040e05d40be912480a718ec02981371a3e1dbc65781750262203426e861f0a4a217209bc13b026e157c26e88350a4e149442a861f0c4621761039124906718ec361885d079e20cc35186e71902220409d93da906718ec4198d1f026251aa419c13b026e157c419910890bb18ec36187ff0ff61fe443d882310721dbc373855f02661a8c88448518bd60c2c2ba92011d590a0e141884f99b2098241dc7250e9914be205852f16a520c641885db0bc62692418c9a70bd227f2405c5df13fd00ee01d8bef101617ac2f28bec90172fbc5fc858d17de300a3fbc01703a2075c10d93668fe716240fc47ed8052025c0988d2302391f3615b947a8f973db42ca8fac8f9332242d147b786060ed23d7c519067d1eb6392910a8f530b040bc87d28f3740b493f90388e9b1c2c38e46898e4e08e434e46638cc6303a32ed32904c1195e6ac85a28c9f0c3c9a7432f865e4d0230ac5790bee21922f8c71b07c9172e3518507193116f6376810d0eee22022d6c5830b9916ae9e486888a87141c2a1456d844e57fa2a1c0cf193114a69ab8529094a12ac5ba4437894a10da297c5231a8d05de0bb8e691cae07747314529a6ae2ec49ab849f16f913962918bbe88eb375423a8e8d0212362223ac10301fa35f2233cef106d637d217cc5810af6181a151cf191d150a1621095f885070c7c1998451206109f612980d104c1099e15e86492831092631b947c845f0c84757422b864e115c35d8cbc840b122c10242178a3651e2102c41b061e141421c4203857251120fcc3a90c6906be06e8260834b24fc2838503172106561eb8bf282ef05dc81d81e71fc105de0f581e11fb5020638d814e80fb0294617403b964e2cbc5948b36800f0e8c63040038006381c01d95a28007000c049803b1ace01f40038e0b01020a14a6085f11c2a383c13a8e1702ae082441840af8aaa14ba040c0af0f5a00ec6b38c470102383c3e586dd02ee3884238919d256602047964177800600ec6b387451c3e0dd40bb40819c16387c3d6845d0076359c0858e2108e6386c71183eb02b202041048e1524de385a057c03b015e000a0bbc2051c19020600180930076359c70f835f112d000e0018e1a809f008c1b58c648013008c1b587cc8007387c00180091c1e00ec6b380070cb20924713804f27263842027c0091c1e00ec6b380030cb2389c124804f1c2e0884040865d185a381a040c0091c1e063c1f5803b1ace0d7c00181fd0b5a01f4003922b112e48fc22e81a901ca4d8a027c0091c1e063c1f5803b1ace0d7c00181fd0b5a01f400380812456225c91f845d009e06a2040c3eb0076359c1af80030012383c0fe807d000e0584703808103521e9c8f787452aee0014078845d245102060b080808013000c2d6803b1ace00240fc821f042e08747138e111c2e387c70d835f1c1a00840ee80410e8a1d343d487b50392065411482c30c9e20c2004ce1f000600ec6b38007001238941bb8091035e386c0bb8e27034a10041ff81c11c46387413287b71a2a11a4115957b00024ba43a79646835f389470d85a90076359c1bb80030d0a05dc713840107fe388c70e9351244a20244298e0a8013000c70d81af0b5217147138009007613946b340098d020fac01d8d6706be16b43a2874f23ce1f8c00441af9c36000c111803b1ace001c70680212c8e1d343da8c8d03760694048419583f614a2001c0031c2502061328efb1c0d000e0018e1e809f0994133885c8007000c0038cf51c1e386c0ca8e27042a0242001ce1b0006389462381af009e080c7138e1f032a383c9b088ff04fa171ca3980810d81013e1f3804f0076359c1178e0f1c16027470f81951c4e10041418e23244a34f46028e16832b082c01d8d67032a195a141c03b1ace0ffc3f68e1e845f06bc11c80031c4a23fc2e28e27045e387a13ed5c103e908be01d8d67111e388c41d8e110f9257020d7c003009e023c7128c1f0486389c01d8d671c3e19e46c0807d000e06bc7078e151c1611d4a6041af8076359c1af83e70416385416f8e0b1c2e055c42c8e1d07fa388c429856d1015013e0018e25035e080c713804f05f2383a101c68f2a2506be0278e0f000638940d7868f040506be0278e0f000638940d78c1f04070be471341af9c3608bc1a88003009e383c70f819503b616a4712803b1ace01f400385b907d61fdc7138e2304063844af48e1d1c1a0084020874523ce06bcabd42039c460654101818f180a385c0b2866d253e184c438422f8006013c7078e1f03b616a4712803b1ace182c2c68e1b06be38340cfc18b00421f340cf879b0e99064e30a8a10809f16a400382110122013c47f8d80809f56449c740038076359c00185a9045e000c2d78e1a8007013c2ec80030ba2001c0c98cf4800700ec6b38003045f1f2c70741939c1a0a0c0c98e1a83bf46740dd41938076) (ReplayFast.packedGroup 6 0x3bc6160886c9d6b03248d94eaf85825752746c9230a062e4a745c2c111bd126e75388350d8e0c24203849b101a157c09c91fa9d073ad4ab38ef68cff3a0c7c3867f1f853a0e342867d1f1d39a683890510d0241e2471c8e30a0e13fc4744e63894a5102724c63f137938ae31c8b6c9c4f4eec57c4c09981218e45fd4e259d8a3e4407c8f109a5f34bc57c8179127509b613682c88ad314cc2b44e238d661ae435f94f481ef030407b44eb89d613c2062c0c5025111ae366841f0a461b9ca69846a9c431b3c5554ac38daa2b0a70fc6432929318e3228c629c3b13e4b19480b8bc6202a029c51b00a5386e2fd8fd89c330fdcb294d45814a3512270c35d09c10e961d294569c2f142cad6476587de1d926bec0131af9385625d94fa87e30fc49574e138776590a708c727255917be1f585ee8b5b1b742d64cad8a3232b2707c1f7239533e628c8cf89c1b1c2ca94409f813e57c2705c23903e1025600e80949c131b74ad34e0787fe55e265ac4b1196937ce39093ae990f14346434df1884257b26f5c1672369375636592f697031b1c5c046ab8d8e1aaa071c35301c5370e12b90529b7710049914d938c7252ba6c4c3ef29ad200636688009afb0034933479581fa1e526b9c50f263d35a63869194962f540c58b4d678a2a53b242bc63910ad358e2878b229ab30954a2f4d498bd64ff26a3c55120e1350e39392e09a8300dc17d83d706710b8e171871c88cf119c778836306b60d546f5446788ce35041b783671be5350686583751bd1119e23390cc9a7f4aac8434d3d81b2034c8d94b5d8e462d72698c3812575311e2b985dd0916311a697c17b030623ba663c501061e12746634d2b8956456c8cc483d8d861db4640883d0d424822694d3bf0dd9349e28096369a4748543588c7e8b7b03942de4d1f8b1a182268ac727047a180434e4d0d8d9617743238c8099eb4a949834cdd8a36435a623cc472535335e2fe91ba999b12fc6764caf849621ba64cc24d1c91323639494e898f731ec3734c6b9a5e1ba2632c611108d318e28294388a871b1c2a14c558dba108423c4c4f85761db2623d3eb0b31311628380cf220a58d2617c7250a2a15aa616c30f0836033c8e9446788ce436a607cbdb022e2532602cc07181a19346054c039eb237325fcc18b03d6009c9cb4bef87524ddc21880df007200d49014b75894a2dfa58dc6350c5e2c5610d867496272c4c58d8b15092e2dd25f6c0392c4920e641c8df11c552f1e2bc944e977f11fc05b950096fb17fc2d04b738426090c0428d0e843b3dcc78180ff1b71070610e81c096bb0a6459bc25b0d661c12597c5730c9d2cae126886e96531c8c14c8d5e88270fac2094b2780520c44ae4805893fb07e435d95b493931244983416f82de15224dccb3b164a124458f498da2e2563249fc1c70c69225e239954a911308840b882d11112052c44b814f24da100449f8c75187d24fe444814b112e053c9be8c1924da324462a93c491ff1c9c3a648fb88361b346b14897844219ea447c0ff020235ca445c1b5033522262888517270d21c623995d090cb1af412b825523ba167a42fc72329c921762e295b090a30c8c2d34849856a0acc45b484187fa4d1a406c6c719ad13ae091812902d613aa3f4c7e9101a26e241cc0511be23be40f58f069067003c00980de903f004c00b9489193a0cea406c9c90fd20c244d247ff81ae03448d947fb80722f423f4cb2b13911e268cd92168edf180464146238c02168230fc2c115991576104964a8ab30fcc693452fac8e0fac90944dd98c655ea1e8c0bd27dd0f3e127817d8f263d6a0bac2b70f1204f2092c0b9024904ee7dd8f5f02623a0a09bc03500e9014e286851900a604dc09d817502fa0e4c5ee84b3174d05f628c8053027605d4459844b089a1434289817d17822fac2588b3b080e2fac0bd8b3b07a20f3c1d943d197d605ec7dd43cf811a02241da801500223ac47d58fb3024a01d402483591ad105f609b851900a604ec0ba863b1166113428984bf09662ecc58f8407090a05f414c826282fb2ecc0bd88fb15dd05d65b984b316a504ee02988b3089a14642868513090a04ec5ad8b7316be107c291817b293a2a5c8b5881f106e334a09dc5130a1a04dc02988b3027605d41c983cf02fa2faa1e7c4bf164a05f6291817b1a8d05d6a658bdc827704dc459850d0a2612144fd840702f627bc1c98523277243da09bc053116614642868513090a2f945b68bd9181612fc2598b351776101c0bd85230aba20d441292d480a722cc286844d0a32144c27a86c300a62f945b68bd902f604dc41a95950c8a0a0c5fb4137890a43946698b3509622eea029c8b30896113428c84f500a605d40be86cd16a612c4588813705062d9c31c813a82fb12148bf850d0a3205d42268b5b0d8621e41418b670c72565209bc5eb026e2d9a0bac3930a1a27ba029c5130a1a1464459805302ea18ec27a8485079e2c94258817d17650f3e45980530a26143428c81750c7613d438d848502f60f3c1e889af09623d34361876f1a3e51ec9ea880d0a5e1a842ec861f284a2efa1e8cb2109622e9a1e7c63b09ea05f636687cc82eb2d6c5af8b1109622d4c0bd8d4880a7113428c805302ea18e41418b6682eb146422684f5090a0a0c5b385eb02760adc640413b890a1b3c54b95330576565c56d41378bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d41c58385280a4dec30384d1008a005c704842b0b5a021c056905324d20a049b854418d76160c22a93bb81ba4eeaa1dc54902d613c2a1cc2bb109150be4d785eb1405018e03181f4a7b70aec9ed54258d76120aa0cd5eb08a94ff638d8696a7df12b458f4b7589322dd29f5cb97188a250a9f2c6650ba14f7e24c84ab17654f6e06785caa7ab02e40944cf589ee33d29e9ca03279f179c50a4baf895612645d753c98a6650ba9dfc31507b94eee06a8018a77346cc24a45438836150a9d7c50b0add4e7e12785d901ae1ffc9c9939b836a12529cbc42f079d370e6e1828aa7270f44a2752a588564dc247cd2a511f22c2a9c1c30728ed4dfe289937ea7030c1c77bc4af1ded4dfe257856496571c342858c748b231644595537b8e4a4db628a856ea6cf0ad4a22536381b64ac49c1535780e214740a54c8b991632b4818534fa56211529a6c72b222d4d1eae085d0a66f1ca4176466b8cd219ac048461fa66e187c53c533da186429c80f8fed23de42c299bc2c115114cc67928de101fe3e8a26fc1c509bd4c9e6a581d6a1231b146e347c389561f3226fc393083e045c3e184dea0ff140c7ed4cf5892233d2413c117104d41f6323947a8ef7045c3bd4e7188424dc2737c51b029d39b67388e6f07820eec7364e6fa0fa0f2c7374e719ce242441e2907ea64712148e9c51b23a5361e6c38f88a3130b040c191891931457627b915ca63f05b4241531b83e207d497bc0ab048d4ac606d92b0a59b1aec2eb52b18d7e533a957c83304c1334e0bf8cd299eb148c67a52ab856a51ea952c5070a0a23da94fc2752b5d49fe62084eea2eb15d45954ee39ab61a8ca3d4cc78a0a0c3c66386a10d4645d49a74c6398c63b8a916c4a5245949e6367947aa4eb0e3c816526f8b02541a933c4a50a85499628e959e994f045c70e8ca72ba9495e3678fdaa49317744d34ce587263392916cc6327a53e761598f9ca4530ad47ed5227856e375290fc60f0b41484e0e386c0a4130c3c56247d5a19e1f5470f4a2b81ae28aa900c7250d2947ee05b80f0a07f40fc07851f7856e150a8f9c2f3062147be179956ea13b144c26345bd893216f2844d089202216e484e51eb8c8a55728eac72905dd3d7e0658f5ea3a7036c64286bf08a904f615b813ca3970b8438e51ada35a0982327c4a5019e193a8e4c0df04c146ee1ac8fb2a36b123494d51ad8d7e4e0a8cfc50b107533062868cc0a2c7458c25e86b1270546568f787452aed453e05a914ea2d70fac1a3514f899a04728a4cd8501fa35ea88ac6372229439603881f6998f1914663474189161d0428390e4a28b19142b991449d5f0acc757512581b6467c8734c6b8d9e31aa884c7250d35441631b864d0d0d4396245929aa1bf15cc2ed8598a1b7144cb174f9d8d8a4f3a78dc2b5056e23322eac9ad1402177c50444e189c237fc2ea90de9d631af435986b90d7e174ca55911e9c9f18bc31a821b2bc137de04782d089c34e042708df699e7180c19384bf0e021c6c67945a38e021abc2d14e458a36116a64fc6af193d38f632091ac99cb483467293029c6b3e7478d80ff1bad2cc65988e44826b38d409a81311d6138d6001812f1c9d2cc671e8139025e38d24ffcb3129e64dfc4ff4b3194262cc44d650d9a2960cea866c3cb00520d4c17984650fba0c4a439c87308c9138e27183fd2a89031e2aa80c6a19753842b3507987f20d32829c6e108fe4b7435b903b8d7e3d225cac6c50d8e2e52710c6cd1c413f8637285289ddf0bcc7774f49a8e250ea777c3f9244d3ad622f8f1497031c34360842f886210bc00c4793893a273a180c3010f25244635d8eb4920711ec2148546920324044888903120a2e02775c3eb07de0fa486c4ee9942625a411389969dcf0fbc340841697cf02dc95380f0977b112489c4b8f87b61fba243cb8f17ce2ef42438ba082b73b9c0a9815b1ddd3b9e7a48ee882c316240e7863082bb05740ad815502c23d120aecee702a605747794ee79dd63b9a7a9cf531b993f6e36192b09fb30ffcab54c6d8bde21ce6368c42818f0fa405280c710e505a60b48c5298fb148c58f4249a7ca31f41244fd5806258127e1c7e9210523e6284850511f1181e019833c88fb10a423e403b8076181c84d4b4b9696141c28289109c6701547194eb99d72000a29ac50b0a6a13ba619c08b010a05b461991da9f573eac0a34fbb828e053c28891d89ae70c546b94faba4ca37aa7c7c1fb24553e1e4bb8981199f12744b94c4f87e2333cabd4b8b8e4a145434e83e10156208a534c601147b169ca9d91dc8c9f141418788170c9d245622f84611e410b2e0b583fd059600545e948298d661af42e7482387c24d341ee47e58fca2d943248a688fcb191c3228a3c8f7b0ffc92c4787839e16240cd449f82f6127c41447838d8a18fcac947758d8a2e2a341c5e90fc9149e31f8c4e877f0b043de8eae855b197ca13413d82f612ac3618117027a05d43c387830f1621ec3ba882324ae20fc8bf86ed021e46642af86a30d4a1a0c1bb80a10a4e149426f82ad055e0efc48a4f5f893a3a6a41ec5eb0c8a20f27aec5f722953d6e4a0849d12453d661ff83ae9e8f35fc0818e8e9aef04046bb4f2d8c8218fc5b34f19839a18ca783c0eb01913bee0e19038996f516465b4ef989aa0fcca634e8b9d1623d265bc6e123e632da77bc4211a01) (q (ReplayFast.packedGroup 6 0x4b860218e090bb2014c90081130e4a4b84ac8823f1906496a934c8b313a64edc4f751fd8a6e15aa5a2c00d24d123e647c85e5168930ae3ce95d328650a062d385a118561af414050e78bb2452a739c72524021a7428a94111ce60ffc41d8ec69ce708e48d187ac98471b0c2f28963115647f44dd40d381a6439a5a7c70b0af64eca432c49d09162d3a029c5d90086386c43295690afe0c9c35d8c6927761164611805308ad219602185d91906219243ac8b305762662432c0430bb2386c2d3832b1eae4e24a7c8e0910ca39cc7f248658086386c704959110ca545c2ec85a706563d5c9c493c31ff221245eb947a90cb010c70d8e092b2217642d3832b1eae4e249f294f901d639cc2ec85a10d5e219443a808b011a4fa40fa939e8cc3198492c487590ea023c0dd82cd052521d62ec88750d3230749af4875a69221d414953e58bb2169ca7c91dca7871294a40535f98424d7c1494e738fde02ac739539f8116476c9e153898bb22142965c6e1294124e60bc893882e71b842108172a4d317642d385a10666322270dce091c35497672a8898a49334842d352198bb232762d3831d1939481e2bf93baa36317643444d639ac615228b7c21104f1447e2f289f29c3748644d74e09a822010a5bbc499094a2dda5bcc4a509322de2485c50512153526392920128062e2a449d16f27650596255917f11061f64440882f0306140c15d91990abe4b6c16d83ed014e05940ff91b1112619243e64cbb8c8a55ca62ac42f09e5212615b8848968714245a1404380862e265708a02968f108424143fda40e0ff43334ae18bba282a48bc4ab13f5244621b85dd17111e6e6a492491a922692021d59100851df639385d924021a7433291708ccf108c28684eb89d602e4278460789f6245a2e6c085295105be32f86948087010ca1793d302de11c42ec824f01ba03548d986df0b5a199c30385cd09620e12333c607096258e470d94530709181e86d854082df4f4ca17804302de11c42e680dd0bb2181c313c0450711181e496816e8b9b1b7c12780dd01aa46cc2d685d9062e0c8422493bb0f362fcc36081b50e2e24b434e804525f905ce360871908a905be1278043285e1b7c9e985d902de05cc2d68471088a113c22686c10e164b2c023846f0765172628c85b5864251d20b9c0430b0616149dd847082df1b7c9e985d90f3650bc0218c5502e6093c36f93d30bb211c406e816f089243f41c681b517ce0a4a0b7c5ad0f761b040b7950c88e31b9499a4173849e010ca1786df27a61b942ec85810b0a05cca2082930e3611c434e45ad8e1a108c360446f87120a741f24403a1fa07521c5c2bb2ba505be332816f0f6e17320b7c6650805010ea1786df27a61b942ec85ad008605bc33292cb27ca0ff492e86991d66173488f858302e6131429e80891b024f4c2ec8063003201141c484d12126246413080cb0c4d05be02185ad285e1b942ec816f098a152404294fe82df093ca17816f036a010c2d686df27a617641c585cd0cbe35a49c38547010a11bc8ed80631e920114a29838888df1b7c2ec85cd036a16d49f58f4908de50121c5c5d927a650bc0b785c90d32010c1c585810d6a06dc2d686070a7e05ac8ed80631222032c9cf89190c4f27bc459813d13f5181e2c086e50bb2172434c822302e61214361877d0ed630742a38389060e583c8d9814d04c2032c4cc95bb28720b7496d87d10d46204421e89cd1496248c5cb8b930c72586a0b7c0430b5a181c61f824f0dbe05bc14946078bb24f4ca1785d1092a4e24333838b0cf658521c5c5d901d611cca0291b2808716b4a1786df27a61b942ec8043098a0e2c33293e502e617321c5c5ad0dca010c26293d3285e1b7c2ec824f0c0e06d40b9862707160e14a028045170224b4056945327d621ac430d1392669189e36f85d90b99018e00780628c0f4f4c2d686e500862184a1784c5049e181c2ec84948c0f199c2ec86bb0b060e2c1c29405053a181c02280ad0d3a1c6c1f086272a964fccb0a48618bb24f4c36f8861049e010ca8d85ad0dca1314294942f0b9e1a6435d85850b06088c2389615057e24b410993f318421dc42798063008a24441c680cb0ffe0c1c48c86c322fe21e444188110fb211044e6938505b21e7431c8ae088e31614127847123b603a403191b288e303c405b9334850300e413041738b920e2ca0291570d3104a6106820120b5018e13080351fc9010e9e9942f0dbe176493486df00860a0412d85d9285e010c9e986df050238242e481b50b5a06dc32f93ed0d6e3d246b494b128aa32ec238842b08321214a9693c104e6515c09481730122018c3618b61168e21e48bf899913a64f6c4595457a73e0982a2ac32507be0a741c44b4790222d1c5b0879d04c2032c515843b2709509615a896aa7db0a04241827704b5382636f85d91c125022140c6bf0502120a9f5c5b5160932ee2ec93ed0d6e50147a44043a7a650bc9e086e50bb2174424a86670d7646cc65d80910086583c1c452699c364f94704d42504ee30d22d6d3d3285e49a42d686650cce4fac2b085d90cbe1c9433d94548b5b4f4ca1785ad0e4a482c2b384851c11515638e944f8e1a514c0238389053a31c2704cc2f1c114fae2d685d90716501402294e10a1632c2934d3d30bb24802704c9e127d64c1c43c89d31382204410245ad8bb2) (ReplayFast.packedGroup 6 0x2414303850909fa2cfa303c713120a181c4804aa389322a8a553c499154d157e0bd855e99df5694b114ccf9e22040c6e6446f8a320c842374cbd896232ca313d4e70d7e1acc92a882886db01e41b68626968b177476e49099d3658d45d348ed89162a82313c5d90d122e2402186e50bb20a6c8bb449b9166274c62289e086db01e402186e50bb23ac48d894e684cf3a6471b8d711e8508ae48488ec81a71b2c24d407984ce17641158cbd00f208ac31380d306da2f5c7fc826700864f0ca12952081a755a41938b450d76034c6444cbd8e4a48040898ec7080224a45ff4b438d7a09441298b0fa3ba32f2545c0db0fb508ae03c822b0c4e176467782671a92178439292011d8e10044598567090a2a2a48dc4a5172d23b65a1891a84572c3c03c8627045612144764c2b80862adc2ee8abc927324e44364993932217744c9422b8bb255a4634920704552c3e9e188ed84ce01e42ec8b89116627ec2818851161d231e61588c7057223b2615c2bb057a2892587c8b315172a2c021947f18562842485c89b057a2542313c2671711115600a801123910db613380790bb221445c4426780f2099c86d804300f2242c133851b0dca1764313848506da036c58784550d4a4ac25cec51b13192c3e72292371cdd286606d912504ba26ee19483172651189e02182671216146c03c80db0fb638848d7862716c250944fd947b0a0227024c6c6dd096210845df87da8c4f242c13380790642465ca2e85d90c4d23e606d8cc08ccb2a5c1608ada84cf23e4133890b00f219943bed4ef13a519963be866491f3099c40ece6713f5163e61982eb02e2120a133d4111216099c28b858f090a32c22c7c0791216099c2c7866516c2010c372829b059226ec83984b52a362632332c7250bb248049bd869d222e199425a91db0e1a152c905458f84ce242c03c89290a42145ca75951b0d86274c4f0841b11f20394126846d103a2044437929b0b1e280a3bec9290e4a176490091170efa19940b8944e93cf1afcb08472f999e2ad2155c25b04c6035c9944267a7861cbc155941116c226ec13386cf131b5094a3d491782e205b423d472fa822509402186a505562d8403c88f913ce49e2352c087010a0224168898c86e70acc15a8a1885575094397807927c226ec1338999161e27ea133c6c304ce0dcc15582b50d4a245a587c9d3093a2c3a397c5d9121601e402187271a86509c34e8665222e4b649519547002e06e439748d591aa140c2848a909217242c27a80791c022e742ec832107ca48d41c44e019216356e4598c498a0e274a5ced0db2891242628385051211242ea08890a961f1b3ca3d90ff10f24e7c1018aa58c7229ca4ddc0432a71242e45980791376436c485884900861b0c4cc89fb12d62a940bf886d0582260a552c6470c7a2fda4ddcaa5121621242ec811313752a96021890b1092088c361899912d6274c25280cf02f24b6ca34863d0b9526ee021899913f6274c0bf849d27f2260a48bc0430dca099c1b9863d1f0e51ea485c8b3151626ec03c90db0bb201e44dd890b16c223e4367891728f526ee4dd8a8b857a25aa4ddd1831375279e2ec891c93b7094495749bb91f201e42ec89bb02261b3c11e85d9123a51ea4ddc8f90d9e010c2ec947b090a3f8436e8eb104c22efc419910292fb13141c6491d890a53fa485c7270d3a509c60d85190642443c11e866517a60f94008807291f3010c4c148d591a6140446d48ab861e2b6a3c9c7931516142446a47938a0e141446945e18f26141c2f045ed8dba4a1a2f2d3eb1d190dce021895086db0c841c24267808625f203cc5ed1c0226bc2f6826700f21b949bf426780861b942ec879b22ee1a2414d4079a36e099c2f285ed0bb20dcc2898725285e2d1403c836c89371b343678aa486db1c744b188ab1376492402a839084cf17942f691b704ce23e4485891c84cf46dc24d85e50bda1b0c5ce8963115626ec1b68c23061219241338b0f1ab60e3c4f3841b1892276a24dd1b70bca17b45ce911f12c622ac4dd8c230c92126a8dbc3730bda17646a443738bca17b41b98c2392c6281615e88aa86e70dcc36785ed14090dce2f285ed28050db61b9836d184530ae361917f185621e2502c5e5223e28144b191b71155500e021897aa6ff020c3cd531986660c7c00c4b598cce332a498cb59121e13ec4984b598a1213f45ac52e7863e09449dd4e9f8a764dfa6f4ce9f25ce4c646f444d789ae374c1b29086951f142427e8a8ea7e72efc89953e5925613ec4844b5789fa2d5a2f6c9af27ca17b450a53edaaa60b428c1d18312d54fae28384ff1281137e12684de8ec710bc0908762a7cb5044a1753b7856e0ad444c539f96022fdc53581c522f1173e8d985cea71302dc89f535f8a261322970c1f503e202ac09b4e1b9aa6386a934c0bb01bd39ce03483e093ab006464494708a6b0c7c29a49b5a67e27544da850523691e4e4d8850911411786282889e886f1e4c2f084368f271e4c4fb40538afa481a021c04300a6382270dc1bb042207c2704ca0b0bc22852700ce010dca4be2700c5ed0bca281a6dece0112d5010e8738042933739b44cd45358af20ccc201405380861b942ec80530e4a386c677920125c229a43448e731c1236f4a8b827d266a168464180b9245e3b1c29a92689b7b1c9425a842d169e03ac6de85391d8d))) (q (ReplayFast.packedGroup 6 0x58848dc4b3da11e405c2d790a0966b135c71a4aed890a2d72575d289089e0a0a56fd28915af4f941314ad38e463412566cf1d1e2e1a047844ab185de2dcc1754aa78f9e31d2551c4b527912a863869290953f3224a2c921a9467450461748e7924613f45c348c189322ed245dc8bb0a1213ec46048bb917613f451948e191ce2b4c27e88e0952723d42838ae8951f0e94a2c43f598ee188417a83f524bd172e2e58c8091b32b541878ade91a712ac2528ade8d4f2a3c46984fb11b1166654e850711bd10fe374887b17dd092642188110b321a9c21f41c5838a12841244a9184c22a4435e92729523098432e86bd2749235e74d88d7267d2a1e36186e710f215d465792f0950b17dc70b4a7f86164822473c50909f6239a303c70f0c0d29f61999030926f2f0c27e893694f32d042488b3c931b021c0ec48db805e31440fb48d7860e032c4274283850623568fe826127420ccc994477584c24b4418e932887174b442d342bb84fa098435e8251050b47742d2426b84d64c2c2528b9f050a4c2c25584ad04d62f9459a8ef7060e144c60a8e452c5a2db4600940b17ed0a169858499177609ae135930b094a2a74566930b095612b424c826b090a0db41c5877511ae0a14289962d15110a1614288db150e235454882bb064e18ec6598fdb0d962aca46bc4ab095a126424288d7150a2a8415d832719d6340454f86bb09fa55a455386371f0d1dd653e8a7914fe144cb16438b959a4c2c25584ad093209ac242836d15022a8c3ba8a891dee0c1c3618c151c8a51fc3748d3510f223741c58a928eeb2ac446d898d0c720aec27a87751fb60c1c3658cb315652a8e2568499090a235c5428aa30a1213f45468ced153d2a8e15d8aa30c723e1a566d30b094a2b341358a9c931b2ac45508a870c72263486b94f115652b3698584850dca4d3a475c60110a121be1878ce484d70db4985826b10de515c985486f86da520498584ad10de512c566486fa61612b44d7836d0d9e51f4985849915d623ac374887910861b0c9c095d310de3bdc60a8307241a2b5a437caeb26161264367836d15da0934437538186da0adc475c8e5270223aa575d30b27864c2c1b6826b261612ac256849928fa1b3c1b68aeb273e2b22a25c32723f94e7e60a944b15aa18ec9cf8fdaa8fb51f41b6948184d64c2aa3ec6e5261612149a79457894a2ba29a7c51b01b64d3a135c6cf0dd221dc3dc82b3049a0b0413581010fa54e069c08d3490df1ba443c86c30aea34d4437830728ad32a6386850b19514c2e508930b13054fc69f88082944705ec51154798af258e2a39c17911e150ce973825aa61750cc4cc836d0d9e1b9c43c87bf261625aaa19c99906da50caa38c6dd2a0151ae2659500a8d3485c99a54658d66517e26589e6a8bb449418f82aaa8af10648a154558c7a586c4fd544f863e4ca2a1cc601010550ce367941f0dcd50be95d8edf2125509e372829b2519507e43c88830f7e1f64a0a53fb9c4607c237cc6f91d5d4fe62819532946b103451a53f38d66279a990c6dd084212bc9f94f3d9e7a56ccade8ee51c0604147e34cab9956014c99046f9825e1be249ece27028123c64788183127947f68f890650b4a1af40d74c6998d254ec2d38333274d2bd69fc817927f62bd2197c6bf065d462628591fc998f0acc8c4479b893a331a2eac79b0ba93b9e0538ee695871b34561446b892211aa057c3ed015d4576248915c982702946095405814a5012878d0f128ed17b62fb85eca7971c2c07050df8c7e437a64fc603193d2ef617e8bbc874b143c1d24d7d802a35f286ec71921b92e563618b9481ef09fc07b4cad884a32b25f7c6c50ed91576010855c8f53143c5f7469f85661ea22e5c69f0b954dde31b93ca81c7026c071452f86be14ba40fc00f103d4ae605192b880fb056403e40af82b202ba5ccc50f26ed2de65bc8b9898270fac609540582b257ca6c9c5051b25500ea8794f707c5389e697863927f205e49fd8e26a7f323ac0c18936a7cb00e460b53dbab66546407948c9856a0adc464539f856e23a29bfc17b0b7923be15982b711dd4d8e35892cca6b301bc01c83e4a5b70db4a9951b18dba1af42eb4cfb8d7e09648d843fd8cce0ec40468cfb07f94ac6294909a8ba34cbc2e8433d90d600e419e52afa6b206aa924c6dd084212c4a8052378d8221ac2249556a40f3b6c3238ea4a393439c8a149bba8ee26ec6424bcb979613dc27e8940a36f2104241492b89ee140c49551b1995a0cbe12893bb065e4ca28cbc4850ade14a2753cb9f1d4e252a8c1cc810d461b3c54e926711bd4606a998fdb095651b2873c329062e4eec87e94c49f0f38847ed4e0988a6382422d4cb38dba10845df8cb29c1310949dd436d86da38248738f86a2ef0ad44a8511fa92e2292881c8a1057a25624dac87910ee204440d89b5138e2714a4b89c2a20326d44e950ff856a0adc4624f8786da4f4a7a1d5532302519274cd41f0d813a3615b82b5119539be15982b711d5399e36193db2b553916289898c9c6f12aca6e4a8b8a362a2a70bc5ed2202522a700cc4b08f535c619394769a9312ec64693629a87005c8814b57ab5e0baa59fc4bb19d633b470b8b59062e0ec24bad30721fe25d254dd51f0d8124169f2850916ad240624c84a516f51d06183874091db24044768a9a920312742488a988c0f) (q (ReplayFast.packedGroup 6 0x27fc0dc8c531ff6069474490671aaa1f1a0d2d029204a0d4c81740fb80ea0694393874d0de656445a08c83098e2c5c592834527fa197c2ea80fb1d32266a1a2c1a50de62c945a08b17098e276c03a8c832b221c9c11e92b305be1a540b786630baa211c0a88e031ff6438c87590332182267c4d383450ab92c965a08b17098e2b5c4cdd2ef135d1bce4ed9591034a1c9c03a870b0de60a642638b1713360bb494f8b250cbe1b8c306857b1c6a530a592c1a526de266e03a81a513b61bcc14c82390d1e2e944cd46f38e4e4aa4177825b0d1e2e94379499ba0724de430646f38d7a18c217cc65f26dd069603a86f3098e2c5c0d28c8313fe3f1c37984c7034a2c5c03a8c8313fe380cac880fb2b6654f20d2c6f3162e131cac88d9100ea1bcc30894c3164a33844cd81f7060e0be42ec8b17098e1c2c0658b0d2ab61b249e587a9123215049db896b135e3a1c2728643190220340d2499b80ea1bcc30894c315ae2c5c26395910e1630dc1ea955b13352c9603a86f30c22530c17c860f162e131cac8870b194a170c5868a91133745645b648f78e464ffcb0192b305d11bce5a0807505322b5ca61860b04c6305c01a801116ba130c9e5825b0d7a1afc37987232b221c2c42f807904262c9433482d123120ebc59c899a917f402c1af900e81f703ec70148b5838e18c23a1c4e1135d01e614c872305dd01d603a88f7005e12244ed95910e4e329c90b804d05320984042823d098e2c5c62981d705da355472a82bf119a22d445f80790d9e1b9c3a18c9891ef23dc6e78b4185322d0269bcd37135d34769598d1d05d938d65228b0d807249a247bc8f70532131c58b95911b2223dc14c84c7162e194403a8e6d2b225044586859d007238d26dacdb51fea0d7c7f94e6d91ee0a642638b172b2239b46c88e9984b200e422a833a9cdb23dc14c8b0d961a26ba6c8c26104a62db60798a44961b131c2334b0b80720cea541c96112ca226440b895891ef564403a872705de0bac12d826315ae1a3cafe86b90d661af460b92890e3a004401a88f716ba364247bc2bf090a130c28a850b076a2ce473688f715062c2c5b68b0c9c9b119c4d74e45866a119a71ac6e324d12dce5b98f989b7f36fc814835f205d385e0698c8081f703ec7724dd3853244d246ec8c92a651e4e285854a80eb01d4508473587ca0eca03ac075005e1e4c3728b17098e329c90b804b1a42013414a826113b600340438085015a56f412581d9024635540f78e55117e22f445a88cb11721b3420d942901ca1cd446e40fb81f63cf203ac0750f261b946e7c4c7296d34fe00a801101bd315660b82629883380c86a836b21d52dee2d28b7b18e901d63c986e5162e373c14a95d9098e194403a80e10c1e15e44ed8c41147238842f086e5162e0db469f4c418b4a31d4aaa850b21962e3a03acdcf0f265764372860f00ea0a542638b170ca20db462a8dd31472241c6204dd3abb2276c0eb836d0dca1bb443c8811060e0cc43ba80df019602f405c8dd30e1e11045234dd38dda0c1c3618dd309ea246461b84f119c237de72a896a9ba721e4408887b0882374a6f4c0cb04b23a626e9d1030ed9315637292d098834edc8c140758af201d42d24b7baaaa00dc1ed8b8f2c3a30e404393fa80eb0c1c14a87930dca131c58b865118aa30dc0fb81f1006e33843728b1706da1bb443c8825102238844ed81d9010e022c04780750a922a4462084ef0196246422089c712462dec31b87cc98ab276caaa803707b62e3c67091590a3e02142e6812318a9373e3c986e504c6305c01c92d09a7f4edc6404c7d84424fb2592d60927fd2c865908c7d1649007e00f801d000534b66e28e050c3637ea270cde909c1344e1b583591e65341601c826299cb37f46e48d131c0933461bc92fe995f125c4ef4c018a261ca42b74bf793be26045fb80e51e6d2fde4ef8341141129f618f8a7c97df485c69094749763186429883530b6d2cd6289831f066631d4818844f0ca1135e26b8b34967334fc5f78e4d1ba52c7e254849717612bb690b8d2115d7098435f845693bb2bb457589dd05321c8caa9885f05de2b4eac88d0e93bb2b4c42f8299163e1b5c65383950e46564417795fd259a2774b014b1f8cda2ce49808b1f2b220a649ed8f1d10be2e1484f8b1988d2423a569c299097a34b45694aeb96ba217c14c8b1915d52cd66eb909706be4232575c2992b224f6c39182ef156208dc575804d0c162cd258ccca7072a564414c86d717864a644ee8bf689cb13945f449dd8d7a160c2c293bb04b91e4e7978c010f26285a4bfc0e513bd23767188f311e6a433479c479385322d043c98b1f0e520a643c98caf0bea329c58c841b0bb20e548858b111b262cb23c9c29916820a64ac8897f13a632bc2fa85d927b61e4c5da8817124d1e4e65383950c6e1ca420d910b13ba03943c9944323ee2372657c29915be182a40bc507019e205a4eec3350fd23c4a4bfc97f13b9205e1868817241d25fe4a68ba31c7e203c3dc885f057e56444bf4ca7a42e098a4bfcc9912fd30066008299142d06960d28921172205ec15b8cd1279930066008b3b194e30042618b13212a10345f54ca7981a30062618723166d13962728bda97ef4484b014befa53a0d4c6e74bc3811e494a5c2c1711bee30fa5bdcb7b25aa2e125b9c36b1f252db615b8ca69683) (ReplayFast.packedGroup 6 0x2bb258fc36d142d277614c89b5099623541308cc1135e0bb412991c50d6603ec4ee861113fe2c7a4eec9dd0d352c7e2068dff1e763f02206cb1f080e10344de4b1f93ee10244db4aed9bfe3a447e049dda70e2d1a4dac0fb052a23544bad3f304c1235646a8259053203ec38b872712ea4d4c968874292eb25d49ce955b25a2266a4bac42123e203749b8869491ab0a54176897511a9269e308874291ab0a6446a84cb01ba47c407d842126a60bb412c8e0f26e20e6c3a148d585da235414c939d2ab64bb407d89a725ba16924d3c7e91e6237b407f8fac91ab0bb414a88d512eb21a409b48d581ba47c407d842105da096414c8e0f26e20e6ca5b4775895a12a44fc439b8c1a1c7422891fc83bb564416840fb81f601d490b804b009a00bc00680ad038302047dd82ec828705c490540fb80ea03ec0a1829904b61ae4a94414380ea03ec14c8143251a130a07dc0750286131c06d851b11aa01d40a184c901f618444ff82a915b9050e5ae8143296d06968e983348287393403a81430382069418e82aa8383050c03a8e4d23a64564ac880f30545050e4d780751c9a03ec30891d3162e070419887750286183a0d0cdc920c60d7c82f414380ea194428e91cb186e439418e8a2b03120a54ad983b90b3a474c2c6812d05a63bfc6c385c704ba33840a195f502ba32bc5de84cd03420e6cae0885d0e0a3bac0ee87b1111f0d7c82541dd9b8a34b462f81dd23c51c166fe87b120990e6e358927b2226175a0d0c5a90b1a184c4d38dbf03fa06ac3cf8cb90f2e06840028021073637ea2e3c02703d64d2c0c0425d9c62223c72841c1935e01d414a80fb0c22474c726915901e62c5c2c6860f05a607041728a450ca216a406b82591872171c2e18db51b7e062c64c41c180ea0a548e98e4d22b203cc58b8a4500ea03ec30891d3162e1944726871d0a220a548ac8add2912183c2ce85d9060e035c12c8bbd028a3b7c71c862f2aaa144427a8a39142e25d48c089b522ed069630880fb80ea1c9c0d2825d053203ec2ff945d23725264356952881f703ec03a81a504ba0a6468294cd0e0a130c19a833b23aa328ca5e801705f64bf4ac881c08e0b0a64946425d80ea131c2648c850d723a8a0d2c0fb00ea09740d2455d8a36147419a425d8e4e0a6489a87050bfe1ab435994bd04ba036c19a41a580ea06948e98727162e194438e41a581f601d428d851d01060cd207dce4d01f601d40d28299224a130c6519591276a05c45e194da834b01d4a3b84c681f701d428d85170986393203ac075034a0a6407d8aed26be2fba07dcb2501f615740d28299052a01d48f88b350a262774242844f04c2235467d89af1d62175439385130e9a03cc58f4b35834a0a6426489dc963f2fdc0698b1e964b26bc07d84e093bb03eca5b457d8cbe4d1c81c40fb935e069414c834501f601d40d282950aba1c9c14c857d0992113c2258b3504c21d3467d85d913ba285a2bec0fb0aba1c9c0d2829500ea194460d8b250afa08e424487ef1a0321a41764b258e4e003c00b9031143f114438e457d81f601d48f893190aba194464881a5053218342ae80750e4e194460d80fb23a20a5422882610d661af45928a1f03ae15f2672c65f24dd2c96959885d26dd15f62eb868f1bed03ee07d848508cd03ee5d8855d01f6005c03a81a5001e40c4233844d0532132467287270e9a0944a1f860d0b0a0a548f880f30bb2558436486f3163e25fa07dc1a5053201d452b857d090a340407d457d834a0a642be84c908cd15f60d2829900ea15742be91f1052a339459280f30de625fe4bf898299cb2ec43d64b258e4e144c3a685d913bb388458f457d8b4a1af42be89dc8abb26bc6728075164a005c00790310aba113c4234ce580ea06945928017001e40c42ae844f08a2112414c86110c1e163460080fb195f16a412881890026003c16986511b6a4dcc71c8c370b8e36fc64ccc990f3e48fc3cb87b3034200846724c99a4c206ac0fe906898cb03944f04b25964a26ba620ceb104c12c966208075034a2c946328846988301d40d28b2518ca0a6462089ff05523262620c07518822c9264cc1a5053201d4264844b18e9319614c861118830ccc18f93a69673195c06e87c8964b15744d7417782ee25aa58fc6e710f2210c5018a1129fa270252bc6bf149f10944eed3bb04c1157627081a505324b42174c0ff1f510696653855d0e1601d4ac8825b04c61afc35986bd13ba1c9c3a68ea305d211342288b5d2986287c30681a4943f197c2eb49dd80ea098c12d95910aba27745a08c83135e287c2278eb1068a00ea50fc55d0e862776131807513ba1844a1994c293bb01d4131870b13ba2d724d3d5c110ba4de22aec0750aba096c28986b918e90ba6afe960905d122fe45f8db88de7363468986f28abb01d412d82630d7215744d384511921269e4d3807504c6096c35c84c913bb1134683455d80ea096c131855d089e4b9c5ae89b998ca26ba499c93314ae287c5308a4f0ef623322aec55d134f2d7407d8d368de74c5c6c740fb81f626e234ac60f296d157626489dd00e90d162568cae834b374c2ea8ceb034a26e4590854121dd069662080fba1722c7a03ac0fb00ea1c9c0269591010e021411e8f2680eb03ec017807505a6329c90b8d21009a56444ed829904c2530c0438085015a131c58b89af0c22)))) (q (q (ReplayFast.packedGroup 6 0x4184831906920be055c0948858807f16a40d0803f133a4c244d6403f9b6a36fc01f81fd26b606aa0d0cfdf20c2417c0d0802109b90d3e6e48de11b5237d46fd8dfd03fe0fac17b8daf069d097628e812d0296312c6c38eff0b8e0972133d353108d06c60bb829903621dd414c8177003e147464889b883630a640bb801f0a3a324407d805d099618440624177803e2b7400f817721e20a6426580fb0532007c0bb80830362099c14a897484cf034406d80d704b24d4caab939d254a183c64188470cda26a497c90f283630a6400f81770106213c06880d725a21f220d2c61108a905de0d8801f02ee157419a80fb034a12bc06d8149052a312c14c8611003e036c2df41b1803e05dc2ae8c9082ef007c726829901f6017456e84ca80bb108495b401f85320a5407d817705ca0b7c00f86b70e161ab43868719008e068c0d8805d04ce2104196856b0995099e35a85a480bb011c385870d078e4e6402e8719135e2ec442082fb1a821ccc2b58bed0c3235ac8d441b1aa020054ac441a3a7ee00541da401f82ee0a6414a80fb003e0fcc1338df90346459407084cb0361068e0d1817707e6099c00f82e505320a5407d87750a2a1eb4257856b13fe3a64438839a8eeb4d4c2658cfb04c10fce13381a308960fcc00f856184c21af42d0444b889e556a1f9c1770346099c19a844b186d0e6e3ba878e84cf007c3a141b187e616820d1c01f296d03161bc89ae803f0a6414a80fb102e0e6c1308283003e0384a32401f902e0e6c130817719b230dc00f80ab171d007e14c80fb052a05dc16f881707360a0c13086b304a20b9468e88d5099630dc2b0850b018a266c30785a90b1a176411181b103b607d4b05864b134e226c00f8b3104ce355c0c581a304124aba4d3cd6b113722bc44f88b11136190463541b18c1e094c35e86b30d7e46c460f80850362120a4cdc4850bb250444d348d5852a0e6c13086b313ce03ea1cdc8170bb205dc1728299052a03ec06582590736266c070917d09964e7446a83f3060e2c3436489b513da2744458849f13f126d648c86e710f2204422089c7138a04f4450499b81f60a640bb82e5102e09641cd955b25a205dc07d829905ca205c12c839b1336132c14a94110e3a142c24285d9134f285ca3f86e710f222cc4e989ef102238724cdc81701f60a640bb82e504b20e6caad829511ab0fcc2d2439ba8f20e6a40bc17705320a5407d860d0c221b7411a868f102e098435f86bd24aa175a40bc17705321844347860d01f61b74172829504b2266c40b87ad1836132c46a499ba5664d84b1c8832902f05dc14c86110472324427a868f0c1a03ec36e85d9052a266c242844d135e175c2c0829916c24edc96d8a0113a222c440b8a0e93371b7446ad2cd0dba2efa434c9d1019e22c2426cfc106be3ee23bac7751d051e3e6ca95651b051dd608280ff1d291bce938848286f34bbc1bc930519a11a567b0904f054e4302206c70b0b0210322dfc9ff15da26ba22ac3351335103642692a500310cee92c8b1a85f318343a142e98e161604b1c417781f60cec39482e902ee4f2c0708cab22fa1adc35686b50d72276c2d282610662037c05b91b7008e4844afb417785d20cec14c80fb05f2320c206913304c2195c4ed86b90d661af45bd81d723a22c7c0bb440d85f20cec20680fb095e556c3a1440d81f60cec17482f90e520bb497692dd0b410be6174833b081a1ca407d845504c21afc35c86b304a60be222ac4af0e52556c2d286bb0d6a1abc38e856105da4bb4241440d85d20cec3948299052a03ec206860f0dba11544f3826088ab0cec07d82950e520ba42068c010532183c2bc955b0b4910361f985a5081a556c4ba440d9d3e0a0c75191d70d5a589a174c33b05320ba430889ff0552038407d833b081a12bc19a829905d2269a206c29905d227fc308833b01f610348998454881b0a6417489ff0c22103422ac335135e4bbc22a836f06ce37fa22acdef06ea434a206c25905320ba430889ff05520cec07d91f11be239c434a42e98676103417487ad0d7226bc1308e9917610ba619d877505d2098435f86b90d66094c39480fb05f30bb48e28c750ac2120a174c40d066a1d0c19d87750532183417c829501f610344ed8259090a1ca417692ed17861e3c908845507621a6c8df860d0bb216fc9c98035066a26bc37987e915060ba46b64775881a0cd4726440d867603ec257937b06761ca4289874d01f63bdc14a8299264223f430685d50d1247440eb817686770a6407d840d067632ac265939d13b6194443487270ee921a61c5831d06624ca400c8261016e4b74426921e8eeb45f414c8cab09960a5407d83f30b4a0c74198932900321a6c13080b708f64e1c17643f38d761af43578bbf04c10cee14a80fb067609843598299081a33eca2f433b85320cec39383f326a626e21f9c33b05321c9c4d3433b90d200e41f980df002a0cea1f9c40d10d200e414c935305da4bb41f9861113fe26bc3ba953e90d30a6443484cb1c9921a620680dd05320bb497689a707e70bb428c829518361d348be92df10d213647078bc300e6478445681f10f1e08849c386772b824d0c0c487330b52133c30b83f324f9103614c88d5136a132c14189af13ba1c9c30889ff081a37fc7708fc093bb235413086b9136a0a6426589dd164b112c38e4aed881a) (q (ReplayFast.packedGroup 6 0x166c3534a278d9e318a4fec5dd0f35166e160859a93cf05e4461488f911e51ea4eec6c3094a107497a49c5856e23d24dcc65f0b0250224dac1c3022227f249cc6c31fb6177449c8b02934f3b7475287f71a1926765b3864914d5266eaef8d8292eb12ec786436ba63a3ea41b591ba922f0c84ace48f7849a2a02375cbcf0dd62e5a46ac6e910f23f6ca22863f14e910de8bf84370dd1174695a85d08207040c08581011b15040e6d081031de5105627c893480cf1474042806722da0f841d484149137547424c8442911f2ebc71b85e723012176480950890b3113c3d848179da63ca407c8fa68fef3a2c27e8af305822aba1f9cfad1f7a0dac6d44355856a0fca1a7cb2106a9048600b834e8193048406447b19a7e2c2a3c7c6470c7e297a3bad391291a13aa1aaced11f4a04146f143318eea0d541984775a146376c1b190a686df0ccca27435586de0d546ee4367a80e0d9c852835b21450d9e1aa8367215d1dae8208fe703ce39d2167c08f059d1156a5c8be887e70acc513436988aa0fcc8518369215d115685a845521751d8673f90bb079642aa39acaff05822ad21a7c587069d1c160088017249e2e0438583b28de718ac0eb46dd97464ec45cf414382862f8a356c3ab06091a966f290bb06be42d234ad61f03e1172e2f3879a8b8f530c76f8e4e8b7f430482d901f216e0b1485845b3999e41ca29cd51d0a8a12944248e8b1d4a3b6ca8e85390a8a191c28380cf0b95163e2ca8af48a97152c2b3453b82023c4229ccedb168a547226ec595219911561a990aa87e70d741ab90a4873f42dc6f0835f2161079699487f703c90e2e5b98d9e869f548c31743319bc20d6485842f98756199a0f2c6bd03ca4ca2177ca49057a3d6a12ec3a5003108c69698bce83cb0e9c31a41dd963a13b20e0c30f174106c638d923506fe0f920d2c1a50c86190431f8a36834b0694533864916c5069632286471475050e5ea8523177104a65f58bdd0a462f0207dc8cf14ea1e0c535403f9d1a43fc46481e51845007e00f803f0e52329c0268295010e02140568f26818b1ae403cd21704c100fe00f803f052a013405680790e4e340203cc03f003e013401780ad03ee348414c838b052a0a6400f861113fe013404280ad0096003c04381d11e4e007c0268085242e098401780ad009600340e08c5305321c6c1708bef273a132c34a403f994e007eac880c5007e007c6518729028647545698ca2807f007c96c80c5003e03ec01f92a900f2517413e912104c6096c359823128d501e606280fb034a00fc00f825d0db20aac00b8015002210ac30591b311ee1b6403c885f025208dc60c931e834b26bc308801f09ad00fe062801f01f600fc0d280830bfe097201fc1b1007e007c12d82530d661afc00f80fb03ba0bbc12e946a85df06c403c861084bb1b648dc423d9ea63c420eec0c5003e4a320d8c01f01f6096c35f86b3034a1c9c0d88bc305d5069600f80c504b6098c068928d01f606940ee423190be221c24181710251077635986bf28d5031600f92d9018a1ca400f82ef01f6007c062823104721ca4175823504b6077435f86b30b1d08c606287292216007c07d917b04622b7c00f861113fe0cd47e14231895e3c32062c01f072a03120d0c7190e1a1c2c02394530e6905de30881a0825304a403c40c5818a05dc07d801f0e4645f43b0821593a627ec4f7849f116505deac8801f02ee03eca32825a818b564406241299a1e217a062c01f018a03ec36c91b90e461d840948ad7042a4a24305421584b61af435f87230ec2276c36c88f700f2098c3918761182e00d412d82530d7e1b6410a81a5047a3d0c118959f0a3e07d429f8e0719dd06963918ab0818b007c13181770252069430784cb2ab603120d2c0fb0dba05dc094801f09964e740d2857901764484a804177803e098c0bb86b301aa04a407d825d0c1e03542109501089e2ce417c425d8d661084a808eb1089e4b420bbc01f04b504a600f8c350252007c07d86d902ee096c35f81b1047b2f0c42f41b184721c9c2c7917082ef01e4094c727003e0bac01f8129011a08d40ee41518dba46cc2eb4129807e04a400f8c3101f608d411e80910996245a094c03f046a1c9c00f8129011a07741754129803e098c01f801f047208d411e809118660a8c2268c90807f1c9c177801f81f6117414a801f007e1c2c386812902a205dc89181ab05be011c16a85b71252186414f88710a7614e41cf82cb07d60ef43b5834b0b66133a0d5c3c703461c2c99b84d918fa22b20d1c15302aa0d2c8e083bc82ef1a9461789af0a7614e45d8917128a630649454151825200fc00f829901f605440bb84ca834327fc154417781b61adc6454151a31a4e743284129807e1c34356870b0d6e007c14c829501f6068c02382df078e13640948d3302a231f44568c8d1252055443883bc82a3020c4d78335176104a638686b70e161ab40d1804705be13641e38bc3025231f4456815102b235e2094c2df0e1a1ab435b936f04424e1c379403f82ee03840bb801f0a3a324414c81b107160c74198932904c206c40bb80fb052a0a6400f851d1922445c1c5831d065a4e74265830705ca0b842c6845d05a6032c0688a2b193a48640c4860f28e2106412e83d70c1e16a42c6834f013e00fcae0885d025226bc6da87b1111e1c12094d05b1f12) (ReplayFast.packedGroup 6 0x241c303874d0ee914e67108931276e14e207dc03f001a005403a826129ce03ec28fc61506da007c0658e210a3e505c39386011a2a1ad438e85a709ea0c1c48e86e710f2204422091031462204a30ac70b2986283c641955b0bee1b8a03ad1f1007f285c03a8261007e037c018803929ce007c30a80fb0bf60e221b8c58120720dc44fe40fb834a38842f08b750d8645fc43c80fb0f39192642481a51c42178429ccb7528f5137e42481a50c9101d650b80750a7214343868c9129cd01d601f82610a72137c03a86c929ce1f940d2944927be223c333917e8fcb1ca4956478f834a4edc45989c11306278424c850924f101d6a0887e50bee01d4164829b04821e3c774951d20a11f966419311063e0ff23c7c5d90bee01d434fc8b313321a7c4c14539942e14e471089310dab22cc4f0866509321f32333c87901f71c4c15a80fa8ccb22cc27e89ee8c9338847ed947b279e23022dece210fee226ca3d4539807e539c8d7801e83cf4de465281d1011e496201fc6e3007e1c3413080cb09be14e40f389db1a7e162c36084190b7a2d2c4ef89d1091a1e3a2dec5e1172a0db47108b750dce21e4408843b172e2e7c8ba8a9c83cf0984371803f09be1c3429c833d2c02032c0f380f301be00c42de8649233e2dba324c6092bce2c3a2dec01f1c4219948cf84c5071a176429486e710f2204448393b7136e26044ae889f02f64fe42de86488ccb388400f86092bce0e3424286e710f206942f087cd138d079e13086e3007e137c29c80d38592580407988330536034ca8e897f1e21034e14d82c901a63f8c73589592a4a079c5d2903c8a731b8c01f826109be1c34a73801f13b6283c8ee8b7b0a3e3c6c5a586d48a3f28e4710836d0bc22cd226fc70d01ba16b40e3866681a73b6c2a280d3061e1992069cedb240e3b7422185450bc2311a01fc2612c021f94069803f0a3e137c07984c50a52037c018865119222d4226fc03f01a61f941648539098a14a4aa6403f81a61f9413086e301ba539c01f872712662d8426f8e2112ad24ce3a68447121100fea73801f04c2037406987e50dc6182401f870b038e2424ab08bbd070900fe0d294492bce24cc01f918109bd24ce49989ed1671242638592128fcb098406580d329ce2dcc06f80310072007c3038389070e176424289090fca2592484c5d91c421b9c43c88111212274a5a8c6092bce2c3caf38e2116a12dcea73801f0e5225d2598c4bb0add034e37194e7003e2dcc59889db23ba034c5bdc6010b4d034e06984de96e7539c00f826116c70374193906496631c2c59844e989d2424a598c57b16612d263668c7a9577276c0dd4aa98b3a2c32543c833150e4b049704a87906607dc0f8898d931a04da529c579161a1692507c57b161a530a4c7c98f0b4127b65b19294937f1804089495992b222644ad8c4512d12646582934891634f7c4ef849313f1015645889bf00aa25a21c9cb65179a0e4c5fa498fa756183a4c0c95b2c6a25624bcc5fb0d3125c612894e68f1f26044df8a0113be2744507824d061e1e3a4b2cb95130226fc4e889ed14022644504400b819a002a4aec97112f1255e1b693df0dce21e44128a5312ca257c4ab895d0726263a529d45b255527766a4801e8c9b19341c99376939f25644d88a53139d26462b9841d0da609345544989931226424c7c95b21ee25724c4c987131e1e6c4c449bd849a2772497c41d150d228649789190dda54cc43c82b71022228446b88a4925f18dc48c86ed10f220444de891f11ae24ba4decabb10221e1438880cf1c3a26f45e2817b285a555255dcb8d170604f40658a9095530c3c8e7489f9152229c450879b113d157e20584ab0abd2a66a25860f18d1204e361876d1902204c35186cd0d9e10ec54c49fd93b60742499d295126525ee2bc836f0b591b5636a8a0f141226044ef89d1142615dc126841b0d8e44524b9c29b15bd25c64b9897712e227f44bd49e58c8a2d224ecc30f22890efe0bf83be904f279445489d9104e27c236ac6d515521b4455d46d58da61b545db4b6f93f226fc4b489df13a222c4500817b18592d4630381a5166b4edc7ed4a53856a3752523c36f298526f65298e9b148d1926323864916a1259e59a89670c9226f25b1c4ab093229325a2cf711e0203fc6db4b0f92fe26fc4b48e331161137e78d84df12d1271e4549367113126de4f889b7138e53546314a4199122c3a26fc9ed116213f44f68a0f1162277c4c084df137d24de2878c9081a7181c069836d168a290449b885c968b28e459c49378c8648a2495c92b126d2ce61b693b71c2d2cd6321864112ad2cce8f8924891e70acc15b88f28f1f1b5420d85750d551a9e3c786a6966329542d2417589fa05d20e0c1c116dd1ab635680188ccf0ff49278666963f38ec74e8002963b073c34a4af3820a3eb2576c4cb273a291256bc259246d18ce31886330b0e0eba569c62d07bd2ac6010964695070c7c9dd4a6b9f92381407f8f3e8cb33ef47da8f791f1219646d44a679d723ada52ac86b26650bf62bd82ab04b60bec17e86b31c9d28de01a80de93cf1b0c64086cb28a22c0c5998a5517c51dd605e850b0ee926d63d6899d898a4ac2356c42f0d5924c6776899c85f30be49dd48e78306279a470c401163510564738507082922ee75789b521f11a9e5ef864314b5166e47088bb1262))) (q (ReplayFast.packedGroup 6 0x1d413081ab28221b9417c857b29861dbc18382e108ea539a170d4c3007232ac58e8a82835706ac8fe89d3094a01d40d591fd298616942bc86e50d6a1af4357857f04c20bf4ac889d3251251fcaaa8035150e038421b88791022419405b85710d760be446b832b22fa0b84172831903e10cae4508bda863356444e98261019651fc21b887910224facb1a81c325820bb438d947f086e2204417887910aa0c645df89e086331b9426283dd09060e3c2908319129625248f4894c86330c64312919929250c666958be485fb386c130897305fa0a4c05b80df006a4b0a0d5c1ab003e512ca8581ab003e0cac18c865d2896032cac88f5d28fe0c8c18382f90dce21e440885e108822d345cd8923244e2e8a1dac8830fb221e43df8983282a266219dc48525962c5a0d5c6e500ea4cd401c81ab0d7a1abc2bc8c890af615fc05b826b1c360a4c17ec92d242207c40f1c213048d06ae3728075266a00e42d081ab0bee485c0f18cab15060dbc18f84490d2a073c1fe819104d62fcc68c804725fa24b409b8e0e83c74cd490b8adf12e6276c36f8a530e164b14670804704e6484497e81f08357168437293350072032c18382f9131e183c54c837d12e6276c06f80b720a6545c374887910222dd40d541c58c46020a03ac0750af216940f190f100ea071417e824f04c20344a818b7523ba06d42f642fd85fa0c1c0f181c5049e098406880cb00ea5044ac88241293643c417c858d15fa106468c870d1eba485c29c84d907923bd40ca8edf07720e440c495e485fb0c1c0f1807521e2320c2fb950303c60714127826100ea1b7ca4d80d11212106406590f105f22bf20e2c075038a530c988826b0bee007a0e2c07505fa3d7400f407583c61aa403a85a480ef12d42b4407583c643c43728075049e526c13080d100ee020c47594f9148101de0f190f12a16078c03a824f293609840689591191201dc0e2832306761c342d08bf3070214e219dc1c506460c1c0f18075049e098406590f105f21bb443c881101a2526c1da81ab1546322437688791022032c88084df2789071603b81e321e2071203bc2f900ea1b940f186ed10f2204412782610196526c18390f10af6263c1da851700ee35a40d5c9d3088210f4282841b136501de068833b0112023403b812b029501d60f190f105fa007c195832306324ca413080d11912505c0f190f12a16078c17e801f06560c64994826121e20be421c801f06320aaca3f86e710f220440658323060e0ed4394892900ea56e456e81ab2546011a26fc41915f910e60f1801f063251fc17c86e710f22044195932904c2032c191830721e21c2c56e83b59ff211044e789ca85fb078c37294e704d60a6c35c82fc83c7137c7ae81e32b220ed426f94110bca078cac884df076a093c17c870b2986346418384192a06212437688791022274c21c870f0b35137e0f195910b7a137c1da85c716f617964248a710b35171e0f1959109be0ed419188491b7a166a2dec3b50dca137c3b7857b131e259c0f195911092166e4e989991166129473344df83c656441da82f909be530c2cd44df85f20ed40f1959109be166e42489d312d622cc4d78a11141618f428384a128cd07164e9896b135e284450581c51429137e18381e3076a0be42bd8475849e274c45989af1416141c250921d10f2204499f929b13de35a44f04471ab2211c21dac1e3049e0ed413080dd01aa41921dac1e3064e348418f8cab0dca137cac8824f08ea1b7c2bc941112f609041da91bf0a3f48dc99a447583c60c9c690831f09be32acac882f908ea1b84210851f090a4b2c2cd95430a71166e199831f153d14e60238c21237d147e21081e3064e3484199831f1956137c5eb959110920be428f84af2596194454f451fa892279a256c999116626bc4e084ad2b15137e0f18cab0e1615eca61832705f25644127921b08eb1b944cc88b3135e27046de83452b15078e37282f9007e32ac0f1801f27c223ac191947f131e530c35a80e10dd221e436193b714e217943ce41e385f21b9401f8cab04d6530c1918849133225ac459898313a626bc28386cf05821284640933b03c645e21b8c4a518c50a1646f8a9d0c9e12943508c62807f00fc14293b71262280c45989c1130614243678fdb0bb22e241b685e71372285217cc5d919060db2142c03f05f20a1400f89db150a17849db89d31b7a1294a9042f9807e0a1400f91f116c632d2142c26b1906176434f403f807e285a0d2c5d90afa27fa069c65f0bf6480201fc28501a600fc0d282f884571b9c43c881108e906960d2822b16ea007c710878f13a6270439385fb18c60dc41b6422b9c4243fc1158b7728f5069600f81a516c21c9c2fd837085f324c417c447598c6244c71f8b5285f317847108b89166900fe01f828501a6007c35f8251239224c49db8e21289222c4a3d40d3850a00fc12986b304d60be4324933519ca034a17cc26b10920a14710803f04a21acc35c8475266a0be47518ce5104e3bb4a2485bd127111d61358849050a388401f8251266a0be426f859b12090a1601f84750d7a094c1288285003d11d612980f304a21af435986b90d7e09ac14d94c31906291c2e391dd155200cc2638474807f00fc50b40fb9fb62444a904075a54e47e494b80871e4d00fe03a803f001a005413094e70a3e03ec393853909ea) (q (ReplayFast.packedGroup 6 0x1f3a37cc06f064a480a375c3a9084630541908c872b6a05ac6b146c987521aec35e8b9904c1178650285ec8afb2f8c3cd8b9a863317ec2be42e9831e2212069c0751406034c01f8874827b0c64961413b849e098406e91f108421b8448440d393821b24a2480d30bc21b243228043087e04f4183803f008656ec12786c30dd61c54a99878b090a4f7c1308ceb0842032c9ea845302821c6402883cb078a486c3db813a827b191406980430d92178412786eb0df23f6ca9986cb27be098417480cb17aa04f45f146f98c8a034c021843f060e178467584852a651bae4a086e7895654ca364c6c90bc2034c3228043087e0c1c77b86e3aa363f6a2f0c0d300861784322843f061e274a36ac58103a91a86322830f087d034e06982b301a600fc4e240d393821a842f385eb007e09ac03a899913061b3c4598a1501a605944fd40d39712034c4d746a18d421b2628488b28d43191492b8982887f1b0c21f86a11b8d069e0d388848d3f129c41e466781960922330c24f27e51966006876284ab161412a464f8e1a24da303c5fb1371171e64f8cf2827b140c09e4543891a150a2afd2852bc1115e0af8ef886e3029497142858b0a5102125c1530fd908ae8b7829280ef1914724403f807e01d403b85d917120db49e9865f2ac501de00f822b137601dcac880751406274c2528607138108ae03b801f2b2201d43619449049608ac33086e910f20a145b889131e5a564a142c07500ee092c1159591003e19843748881105e0a1443c94490d86191419d84ab06e2349c0bd88b286e3564c4a6433bab262502142d44916ce250c5fd855f17c1092e03b9449003e564401f8e0b091218541158e1106e20cec0e681cf04960a1452b864508ae2a5c5af891316b61214258877b16a50dc62448e0b2b224e8c10d932f050a003c00b865c849700fc1158e112b22007c2448e0b067607340e78a5704960a1609b888d2b1d092e330845709621b52115c61500ee5124ac889c10c8a0a1491686cf17261f0c4914077938201d401f801f04965644372822b1a9201dc91689d280ef00fc00f8075049608ac28b86e52b2235243948ab716ce246c5cb86cf0c9e141406588fb0dd601dc5da424b8bb2171c9e9422b8e52007cac8803f00ea1854115824b06e2390459f86590cc351fc5998e208cb31b0c37488790cb234d41838ef70da919665ec95951295092e01f86150456564403a824b13a50ac63678a9c849717841258a9716e2244c3678f2d094a1f32125c5e10c8a0c3ca858d2884571ca400f89751c16007c9d1821b2b22171c2fd947f038632a42448239266e0b4415f808502e204dc2b38261090a12d412586e7045621e44918b87022e1efc158464f84c21ae456e4649802a034432e463d8c120e222e3c23902250dc63858d02807f56441b8803f0bb20db42e393cf0c29171e393816e807f1b9401f85c68c4b298c51088cf26fe29422e3c5c70c2a274c4fd879b1381185603a8a028c0f1e6c63186cf1569171e37285c700ea274c50189c1130612945134601861e353a2f6c9610bba258a1b8c3710dca00fe00f89bb007d17966d783468b8f277401f437180ea2e24a3f80751406274c1b889c08b7b039420d8b488a6b432c3f742f98af248ec18f85bd0e160be429a45bd8e1a108c0ea41b38366386a2cdce3d295a192cab6456986823a0218cc0350631159624c93ee89bf15ec31a866126f112b604791a088eb06d41494455981e11521fecb59199633ac17d83fc81b3146c06c814e85bf011c16f8394887b13641e48617078e133c30c81a307d2513212ac255111510e60eb91131d6510de90d84c887e73bd40234289aa4e44fc14443b58a02338a1d7c37d0ac90dbe5ed933f17450cee39382390912382c0e687ef010a3c9a195c0ad03ed0bf61d492c90a1e2c6c200808d24fd0be60e78161155a19a41d742e58886187c1a08edc857741b4838835f1b990716105937480eb018c878950b00c631bc35480752b22169400f82bb0dca3d74a3f81c506fa3234878843710f220440658323060e274c7fc844080eb018c03a90f12a1506ce6a981b3263506ae37086c108fe09d4023407580ea06ac12782610196018c35485a50dca43c417c82e5049e526c35485a5038a09f428e807121ca263ca8790dd0296083c12383cf212602149b542e5849e0c1c4e986ed10f220442209309287a141420d8d6916a506ae03186a90b4a1b9413e90f112e24774a81807505f20ed437640638dca018c12786bd0b4a0dbc0d58b43003e25ca170caab15de1be4493406380ea06ac13082fd0dca0b8465588eb0656018c13580df017a0cec03a826103560bf4172432b83560b844758cab00ea098417e870b0f5a4d7417242e180ea06ac13082fd28220b84031826b0d2a354c1f98013002e20cc2bf943f2a7629a41fe84510892113c90b8bf3196210e485c86e124363534195443984b6098490b844f08a2194491b871d04f61a4c3468a6b2b7619621f9c3191fc90b8603a81ab04c2530c3b782e12ab50bf600f84891a2a23ac09b42e580ea09840d5941103b61b942c682e500c60bf44ed80df1c363f9405e829d063223ac21c85a50d6a1eb4add84cb07e63db47de8f79033e36a221cc29d07ae2e6410a87250f5a0cae8d192fd0d350c664c6869485fb0be4655944b095a270431d8a1085cb) (ReplayFast.packedGroup 6 0x3b02300c257290d17b65c8817b12411786530817b119916f635d86bf1b8516d6362850513b10f8e1d383e28b330cd4270458788361b44355450d8c0252ea0eec50d03b907e66a5869482d7328496481f92b6a17340b5939483bb108c0ee457d90ca29e2145d431016e0a2a27fc7dd23e513ae38586d4894b1c349cb40d9885a3c1a035c06b01b11156496824686031c2c180902c887f01bc192912e87eb0344a1743a58116023433b432f8386215a0f2c1a504d6054437281e521260e9c14d82aa83cb1b940d2829b04d607940a8406d8a3a01b49d441e5a9ce098c06b81e48633073ca8742e18d76071c08f95b485b7238431742cb874e0062157c0710a3a543c688814b039e02e48aa924b07c9069600f858d034a0db4157831917110abe9e781a4855b1c9c1909314834b00fc3728151034a0bf400f82e1055e0ab429442af855e0ab6038851d1a22052c06880d718960b2c38b82ad0556005ca1742cb8a3a33dc16542af85fa007c17084c5055e34c416d42fd80e21ca488590dd225d0ba61d383150b0e5292170c51d01b616d2165d117223249b402382cb09050b6e3288d11055a56cc15142af9ac20ab484d41a582a2147400f86e5034a1ca44ee8d671252465c29089d3130616f44f041a582a2007c4dd81a510f2274c4fd896b09fe4d9a0d2c6ed0dd21b3c0d242ad8a3a30dc872423f9646024210ac57d16d1069655a872f094e12445448c15155505462c6815127a60544372821501a608fc0d2872b22f908fe10a887502a21b1425289830d9e1ba443c87bf047e18fc332879c847f303c75741a5842a09ac0d2858102a2034c0fc8cc90386388437488790f7e260c45d87bf10ea2c1c47a88f70f060abc54981112bdd06960d2821502a251fc43a823f17963f6c31f8a14847f08543728151034a1cac8be80d2834b034c10a815128fe09ac43a81a5142a18fc3328fda834b14541d482fd0d761af4275826082a30544372821504d616342ec8ae1034a160432f869918f21c2c15641518dca034c10a826b0e1605443d6823f0cbe40e40e181cd055a26bc4cc82db094e45e44c142db90ea1cd455a95bb0fa50ab62fd8626847f085443a821502a251fc37489991306085413588830fb221dc3dc88790f7e076c33c861305820b6416d80a305c10546372821504d6054411f865f207217ecae0882929cd08fe11f947f0dd221e4156821517960cbc4cc42e1a1f20ba4134423f842a034c3ba826a82a30ab410a826b01a60b8481c95c102a208fc3b18bcb0dd221e4197c20312d508fe10a8849042a2bc4514876307e9054681c85810cbe1454392941d0d36074411f800f00264ed40a894e085c3085442482ad28fe1ba443c82e1179651144b542e18b1a1b9430682ad01a608549008113171621244d782c923b61fac42386a5090a269a156c21504d6034c1d4902d28fe1ba443c87bf10220e94156833b22be0c1c21f832f13a63f849f5929b05c2110221fc0d3042a09ac8af830728fe1ba443c87bf130622ec069821504d60cec47184552442231c21f4455842a191c51443a5842a09ac06983a9205a0e94197947f0dd221e43df821504d6034c22a88bb094b08544cc4455935e2aac55e8573042a09ac06983a91002192c364862e874b085413580d312d60ea481686471416330c910433b99da12ec375432f8752143c2148c591aca32840b583e100d202443318f1885df15cc40042ad8e4a45f210ac58d042a4f4c10a836d01a64f2c00f870b0bba17642c687270c9e1a241568c1b123251fc48885ed0bc241f2150c5810a1e1be41d483a518c207e40e780190cb239cc335421581a6007c10a86a30d9e388446f8c150b322a74150872f0dda21e44089630854338843948d66842b0a8406982ef003e1b14374887910ee210c42a881b042a18e469a92e5005a115460a832f17963f6c5e5833b1e9a564c312445581a60bbc15086e910f2215410a84550c721f3c38985750c721ba443c86c5094a564c49189bd126911561d2850f0e1a184c4ed92c300de315432e842f186e2e640f8838f286908563748877103621e415080d3003e085428c8321182a51d4065845517ca252c55f937f177511560698519003e30549ef88250d8a1bac47f8bcb08aa4f5c31f8f4d06761e0c312d11f11bd085650880d305de0a8410a801f0df20e943d4865c8543034c28a8aa70c721ca488593990a2a2cac00f86e910f2215469a83070ede44bc1ee8415053a0e3c7ed834b054231da177c77b0ec60bbc00f80d30d8a1ba469a8879060e22cc3c78519182a51d406594550c491e3e31c93b70f9d1d8e367898285df1dec00f80d305de1d8c9db878f0dd628423c7cbcb11a91d8e177877b003e034c60a93df0a321c9c3278c1b11fe2f2c3b188dc85df1f0c46480d30dca1dec374887910221f0c38991030e220bbc694830722be1e3c15e88b28f871dec3e187cd0f9f3f6c9f5892320fe2e4a3e6c70f11a91f0e374887910221dec37280d30c9e24644e994450f1f29244678e1d14b11dee00f80d30e521dec31c87b70f1e1a8c36788df1216499c54e47b78a2a2cc23c7d3b70f1d129654e8aaf094a24ba3c7c6391ab63f6a3bdc0d3279628423bac51510750fd63238fda865f146421a801f06a20ee4266870d074a0fd419781c304b630dc0f8476f8e5244348a147638c72))))) (q (q (q (ReplayFast.packedGroup 6 0x1e462080dd003e0a6c03c875d0bea04d435e825104a60a0c0cf829d009a34840438085015a2bac0dc81f702464ffc58989fd0c96355472a88b9117a232c46286831185067e00f8283026a094c07980dd0e12007c6658451033d0a0e00f829b07360a0a0f1d2c303e202ac0f14283803e0a6c06e91ad0df601e42fa89af0e3a1454722413584c2037600f829b00f2096409a80dd0dfe485c06b80db0dae1ffc3608d4321b21d0a06ec13501b6485c12c801f053601e436b80dd0e021c848a58b130ff6158209ac01f053601e409a86ff0dfa0a0c42c87828507112c9884135a42e096400f829b00f21b5c06e87010e361c848a58135050a1b042d6844906f20a0a09ac079003e0a6c36b870122961c8490b82590ff60de458992172b6654fc4d295bb0f95037600f829b00f20964ad986fb026a1b5c8f880dd23661b042d682e523e203748d986c108921e4a172d217003e0b9459085410c3e0b2408190be85cb111c2b74135803e0a6c03c82590269089e0478736826b17d436b89af0ff61e4a03cc01f026a1ae403c82c905aa0b942db419f8c3e0b241a74135803e0a6c113871f026a30f40cf42c792be256c4a88cc712a5067e09a89af003e0a6c0cf9217053a01346908087010a2bac66082c7024e1bfc2c7419f803e0a6c0cf86ff026a26bc113871f164a13820dec5231281067e00f8135135e0a6c113819f037a130c4a28427092d130e575801f2b9e125e0798451821229120dec25901ba119c3d7833910d61bd442341098592042424b8442826b067c1138135003e0a6ca5e83350a2226bc23386ff0b3104d64d78227003e1f0c2d181bd053a01340258d21010e0214056800f001a0744091813508a22c4c261925c88a3013414e8d21009600340428123010e0b1c14d86a50dfe1142352c1351d160d9a0dec7c3037a130c00f876e837b26bc00f829b044e067c0de86ff0f5a16620dec7c3135e089c0cf801f0f5a0cd40de45a38f8626bc00f82270b46098412980f30de6007c14d819f0d4a0cd43c781bc8f87007c14d89af033e1ec490b878f135e067c3d88793a42e119a3c7c6ff09c11bce26187088b470a74026823b03ed086610c81099e8e042407e8d8a869f15041a744519b32044a1cdc04d010a02242b3879328dd089e1cd819f08a2007c14d82270c1634842ae88470dfa1c72113c60b003e0a6c2d1826104a603cc1138d11066a458c37942278482089a2d1c55d003e0a6c12c80db0ff61bc467b44518736067c22885110f85114628894770c16007c14d861f0592114470686a50cda26a42d144519626130c2284763ab824e3c0f745a38fd242b2288d217053a01343b18261010a1444a074227945e182c4d5896f130a267c41882271e1d0e6e0cf89af0f521e3c690860b003e1f4c1cd85a28d4b1c8488545a38592266c2d186a487371ea430591f101e60e6a3e9cd210c161f3642c88468f1f007c0cf860b0f1e1f3414e804d0096021c042800d058e048c2c7861f0f9f355c44e47cd833e26bc3e1c60b09c11ea64058831140d163e1b481351d150a0e16485411642187c1418fef2152163c862478f8c161e0e90b87428ef725dc07289d68eeb14543a6457f853a0cac026456188ce1146164861f2182429c7f68d511bc10a0e7d78f6f1b5635447e5419f803e0a6c14185ff0e3e067c9b2833f0a36130c66f419f803e0a6c141871f033e114422585ff0ac1114600f829b050617fc38f8cde8507007c14d828308a21bfc637445188a20a0c0cf8c6f23a6348400f829b0df6445ca94915916262db2228c28323a6067c00f829b00723d5c01c82590dea1bec88b8c388507067c00f829b05061bfc37e85610897113c225910b09850a0e0cf8d21003e0a6c2bf857b0b421bd437d871d08a20a0c3b7c26104a603cc384472f810a314a228c4511619168e74580cf0a8915fe00f819f0afe29f469085a305923cbc1cf8e8b1dba151422180cf2759168e164866d1352187c8618ed50212379a2bfc01f04b219b40cf8d210536168c39086fb0de2211c2d0886b135215fc9dd8b132b763f222d1c039003e0a6c50f8cdf0dea167493441bd859206f20cfc19f109d06f61988e8b1dba15142218341019e128c76c419f833e1aa42d2419f803e0a6c0cf86ff0b4d067e00f829b033e1bec2d3419f8ede530c90b858d003e0a6c2d185ff0cda119c4d4872f03b647f4a1f8b13037a43b47028ffd033e40d2397c5a30bfe1764a61801f0e5d1dbe00f829b0e42168c2ff94c3242e3c3441984670ede442c09e476f803e0a6c39087750dea1dba3bad36d2c011dbe517801f048226a4336876f0a1651ba3b7cd3f22724c9c164861f21024122397d5bb0e5d1d8e14e814e8e5f26a43974709948a2b1c714870902f24522397c9ab130a1f544aa471392da03944c546f3934625bc4c28cc7133d1bae37584070812297a375ca3514751b5612b91728b7b1ac42de46c9888a2ef41c346aba0160fdc809467f8bea1c0a2b4c67f1f823f3c3408f8c868b26b450489df00aa0d142b44135963e35bc1a981351e9604d46ae8ea08a47228c29188a48c031b8430040d984ae0362351ca130c8625a2314d1130c521bcca9b46898a3a3a4a33bd1f507910a2e36f828a8cd7093ca6883868ccb1b1465d46638a1e49fa32cc08b01e1189e38f86050e0518960018eb903d6) (q (ReplayFast.packedGroup 6 0x30c05f829b003e4a5c1d6826107063ac405680450066195cae380f9028e0a7408481152b8a3c8473b8fab027222a20a3c383053a3ca473f90bb037221c47d58139096a46a4862411585e604242d78fd31cb6572c80e410997e206942ca8e53088e04e47d5894681870a747358097018646f4838906b00520f2c0848e251d8a4c943aa875b244a1f843f18115009a012c04280ad001a5494163411586a20e0c83b906d05e611ea084d071053a39ac8de906b0796485c0188383008a41dc83680ad05e6414434281cd10121f849b48fe2818741cc08381011d8a3c449538c3523ad02fe14e8109017e096483981071d8a485c5f381d90e0d02fe08482c520e20a7405695251cd63f8c8de906b18860f2c3aa87e1017e485c1c1907720da0bcc9b440bf821246f483582c520e20a74056952505ce02140438e6b1a4a389408a86db058e004c00682572a56030c05f804b03762c140a384c10c4e39a419842c781e21174636906c858b042414e8e6b1fc60114019803120d63b140839073250241c483b906d05e6572a12cc53b20e5076630e90731cd641c48358c9320d9042614b81d904b204242ec8c4083df3c7c07c8ec883b30b1408a810904b217648de86fd0dae16a414e8789242e47e494b84b9010e0de42e985810b0a07640f780e306360bb416343798f1216a414e95c103de038c22882c7063742043b590452086137472f42c584b2176408486d7053a1d7438087170e361c8439195bb0102052c8fc9297254e02e404381f706360a5c625925526fa04ac23e8fa105890c6e12c85d902121b5c380829d0eba1c8439195bb010247e404480870e36052c05c803113d2173a162c9f70ef60b1ca478f0a84b304242d4829d058a17f437f8379242e01341a780ad04ee0da42018107063639ec12c8fec8807000c76182591d750da680f81071d7d0b1608485a9053a39fc7f882c520ba07ac12c9023067a0da485a433da1820cf408082771e510da614e8e7f237a42ec43990aa858b4a5c40b8ed3020e430414b811484b3062c5fc961882130da408486ff0dfa1bdc8de8297022a100c28883510972124401891f9252e03443e48087037e173434e90d1092e096485e90c70aaa0b1212cc2591fba401482a91ef20ad09662d88f0504b21dea24bd0231fe242ac85a91ef2191124642f8261102e195c9c682c50306266223dc4650626176c0e64403853a3174ac39216858b27ccae289f084b340842aa901c82130a5c08442199fd63fa47298fe719263fb2084c369053a112cadf91f9252e021c0df821929d2042436c86f50b9a0cf47d085bf02023c8c7828f0b058a3c82084c369053a112c10c94e901b647e404481a12b7e1c0423d810884330a741b4844b252e09641bc91f9010e022420181a1037e56fc88d809700621c6c39086fb0de2434419e847b0b9a3e841c285bf10d6040410c8d1b1e0a3c2c79581eb0312225223dc47f08f610a48a644518e460bb2225c34f1896051a1b4c44b053a114437f86f7237a130425b9217009a012c0438085001e00341b481bb01e201e41498c530f9d1146225872108a21c04a7186db03720d3c8fc92a70ade0224285854a88a3112c390856f0a26448c37a8451069e00c4934829725ba0422228c7210ade144c2b39131231e1142238cfed020e3aea228cc971851112e42f95ba888f3aec07c8efc81c73fac7eb8fe91ca63bf47f38d9b2102038a1b3c2191fd9002e3f090a706ce42c48f982f30015104e86081071da504560dc84b9009a012c042811488071c7c302869c8737041c0858d7e86f301340259217010a0034077834f869e03e40808ece869f3a3c0838f24867b430408581070202379476995bf1e510cc6478817b28e62bea18dc6ff20b6041c7c042d581b60b542388304861b1a3438e4305834a09aa180c31b06090b96a5885d685ab0b5418086df0cbe33942c0870b02c201ac20142d5834a509a0f3c62903cd09b62dc8738846308c45da424789225002117c4bb045d087e1e5912908c90866080810702163bf475d95bf1b6507361a98412837303cc07a800d010a011209ac08b0269067e5228e29033e1e540838d84833f38a46bb8d7a82130424ad982590dfe1bec37a80790c0a17f414c8351033e47e41c0808721a206fca7485cd059254e499e8fa113e6275c48a90b2833f180c0cf410382064cc20cfd117067a0e1a09ac085048d04264198d3f2b66096437f86fb0dea01e430286030bfa0a641648109252e47e414e8fd5010e0224868858b03ee074409a85cd033e110c39a8ea5092639520cfc8491f421a9c0cf9047107242040808f7e833f230c5268543148504d69b693af0c65042616488331a7e0e1c19e8b0d0b161d3428a9539020656ec7d140dd839a07d203cc01f053601e436b80dd0d6a0b2402381090dfe4f1c2e983ff043e33a45e94109803e037435c8261059256cc90b83bd05aa16dc32884630885037600f829b00f2037409a810921e217d40dc4109803e0a6c09a80790212067c7588c84833f1bfc8e9410981ba01e41308eb1026a007c14d86fb0212157438e4109803e0a6c37f80dd026a098412980f30a22086413683311db61514084830d1bda2bcc76b4135803e0a6c03c819f0dfe3ac409a41b98dae195c943881f0372087c9e842839bba0d6c6ef42198592187c10c419f81ba) (ReplayFast.packedGroup 6 0x43940f790e5041e4d5c68880b901ae1c5c0f484e929e9035e68893570172327437780d683df04d409541e983d215ec9d28319003107a618e83e283b3147419f93f083ab31bc06b8603003d035e03893f1152209f463781f72a1e1aa42d280d706460c7400f860f00320abc113897103224cac86e936303a90736594801e8383427c58c8f1c837354740f28eda836341d4836845f20e504261a8801f049e0b24a8e839f02120a0a0d6c4e72b4106a617a83c50ab207a402c41158c4a299a04bc115012d06060c081a91b4e0d6c6d441a986be0d8c7de41819f6636941ba8fb4822b04541b2835d1b4d04567d983771b4904261ba8363215d03a655c888881c719541cc40cd98220d3484285b92011032636b867e81870a5c03c40bf8dae50ac2fc871f00f21c0a051c6bf0d6211d204bc84d1b59020635786bd04560a3202ac0f11cc203ba00dc0e90191002e1038eee80070a74061805504ca002c05180cd010204241c1804b001a000c07c801b1ca638bc13b92f31cb639f473b81fd028e05641fb91c28037000c066829d01860154005808102120e0c025801b001a4a0404280970146099405f8139022a09dc078845d03023fac7f38fe90796038c4f1418183d64c4c3aa923f028e407480d8c6d2031051e0fe930c822b030c00580cd01020a7402a81090706012c00180f90036025c05180bf03de111c7908f2326260f2c0714003819a0a7406180550016020408483830096006c04b80a3017e000c75d8ec91d9a07ac1e58c431d96038e1a980e2821309941a7847104ee0da40fe930d0f3e48fc92387b3021239ec08380028103033404b829d242e0e0c10c80cd242e0e0c04b800b00aa099414e808103fa4c343cf87a7247e491c97487b3021239ec73b8e791cea446c1f5926308ba2f9a084c0a303d606040bc8228810303341c18351012e002c02a80c3017e0a740848081028e06a41e581148353407485b827702023c8a0a3d0a72032040413b8f1e822b009c05180990eb6038c3f18c13214d0206040911a8213406c858827702023c82071c75b0fc61d543f0922505e611940e683130b5219e468f40cd8186015414a80bf012e0154066829d0ec227044cc829d012e060c89789fa819b010c50b40978016088c02a80bf237a34841c0809701c6104c3428043019a56345094097806634841c091bd00aa030c05f8097216e42ec857810100863c8c13b80b7203a16bc9dc8a08812f34841c0800b0446015406180bf052a025c3428043019b265c5098183022627e204bcd21070246f4005805504ca030c14e8ff11cfe025c0c58bf903fa06a204bc33d2045002e02a826501860a7404b800b006634841c0804506a2022405681a1022a416c82c905d20ae09c413d8277020e0fac43590051d8616bc05b8be7003211740c481ac8017025c0669297015a011400580e3a16e041c766400b81c6030c02a834f04ee0da4238818b00360a7400580031d96324c767400b820e39ec1e5800b0eaa4c92071d0a7020e3b22066c097053a399482a905b20b2324c82b4097819a0e0c8de80c300aa0a7404b8ff11fd6394c7ee8fe91fce4a5c1e584471d764c9413b87551fa648942d78464819b46f414e8d99242e013402590591cca41547618085001a0f2c07c93251e161d54078922508ba17bc82b4097a37a030c02a80bf0706025c85d90a5215e41640218595252e3b3407c8f2304ee40742d78a012622282204bc38306a246f40618055053a029406680e302124a5c732905520ae009c2ca83cb05e6433418985a90b5e1f84802875504ee354c04b8c42821302fc99a40cda15642d482e8e7f0ec200b417992971da6205c09c932504ee2c9c3a89023019a1cb2071c055052a030a040c2771cb5015606180bf053a0a6c00f810905da1c6c04095bf00aa3f7482c8e65022a46f41c183e50b4e415482e803f0b2a0f2c5b24055818602fc040829b003e01544dd91f901260424176829d03ee56fc393871b06a206c48de838307ca00fc4b480972b8206e40718e7f1cee39e471781fd028d06e60f58ff11fd63fa47f38fd30d0a16bc0e090cc8363030c05f80810536007c02a89bb02120bb438d829d029604b48fc808703ee56fc39482d306ce446c0c087c703d61d5c5248791203e42dca0281bf217e17349be913a80ab030c05f829b02120bb414e808103ee56fc394805506ce446c08a81eb0bc2054403188c502f6296a08ad05b02023c2a02ac0c3010247e404980bf05360424176829d03ee56fc394801f06a246f41c181b101a6178404b95c101c6045402a8e64822b07f408a8e7f1cee39e471781478b5e0fac0aa928e822b034c02a40e39fa6396c0f59004812f420489680e28103030c05f829b02120bb4393871b003e0a740408115237a0e0c1f28097028e0984758938c828f406472d9005203a3afc81181390d0a0f2c4874097818602fc14d801f022a0e0c08482ed053a02043938351028e205c04b8e8f1c5e3c8c7858685027222ba04bc0f902aa000c7668ecb1d86025c1f59026828f312c6ab88b2822b0d3c0dc866104c1042614e9297015a01140068109069e112c6258c291aae159c7d088a68213030c05f92970536098435986bf015a011401992a1075a007c14e83830cae3ac4ae380f9028e579cac782352bc204243b58e7503de04e47d588988213))) (q (ReplayFast.packedGroup 6 0x402480780a91cb200ac00080051ee604744f1875100f602bc07b816929c23c0c8a78f50815f02b4801802b000200147b986bd0d660214678900705ce0b5c472903f05123c0c07288d0805700248048f73041e403c096802b1ea202cc05680a92006396401483cb13c61d6c3f18765202e03a480381ff015e216a015c0b3025a00248048001000a3dcc08e820f201e024c05680a92006396401483cb13c600ac3ab87590eb61e443da87e30eca405c074900705ae07fc0c3822d080a153a071c37f242d0026071800882a704c46298f50823b055c0aa900701ee3c0a013c0271fa1038e7b9800500021af4359808519e2040481f8f028167001400086bd0d660214678903f043900ae00086b30d7e021c0ed81e100550016071900b000a40240548e590052403c1e5845d0bde1f9c65c92470165038e22e80052012403c6dc900b019b008c179852e800b403c00280af87d6402a015c55f200100160028009a02246f403e4005800a121400086b30d7e11fc00086b30d7e09fc0609500800b3dcc80380051b7200cc00491bd202100260028db9015a400c0ff845d0002083c8078085020e040475e8f0323ae402ca2c82f10bc90016057800880033dcc0028db9000200260859010800b402c0548e591ee602b4801800120220024807809300564024019800507720f0480682fb09c656e4aee81ad099a3d440988153019a047405880b512123c0c23b913e819b0fac2ab87810efe01ec3f1890d0f1a35141128186800b403c1f58f730152396400090110012083c0428c131012201c9128cb9248e4c9475e80b3000a0d1c22e846303dd02ce0548e591ee64c9475e8093010a0164071812d0262133404cc1251ea100ae7b980a91cb2083c8078093079600a46098809100e48943f092472afe47cc01580591e0610d475e812d22610006004900b019a39640e4815b2012403c1e580ad2006083c00090170eca201c92380988003403c1f583cb0166401c107809300024e1ca70854d08ba104489385ee81673dcc056900325721d4404c4001a01e0f2c17983eb041e13340598f5109ce4034627845d000102ce014900f07963dcc0569003041e024c098885b04962c9c0ff80b1016610d48038ebd01d200c406f415ba37a0722000cf73201e0fac1078093010a1734a70854d099a104440391ed1972491c07183f1264a00048068ebd09ce081c9c48f5102b604720e4c07d0011038e0498085264a01641f88218819b0024054807c815f11cc07f8f0280fb3dcc0f48db88013002480790130aaa3dca004d0132016002472c8f73015e403c1f6820f012602240ac80e300fa477c40280cd247a10446dc83b907820f2c056900d2012072480140e3815e403c1f6820f019a36e4056900303f640040718809100e489465c924703b2403417b83c12af615641cb84691ea213346f58f0283b3403c04c83b907963f6417d900881c7083c80780930112104420b87ab07720f0433c901504b24032066c03d018f021461a81d4815f403c1f6820f0126405c1159003015a3dcc6dc80af201a0bdc1e08411018e202440382351972038a057d0170456400c0568db91ee6083c8078085019a087c4298805105602bc10e810508ba076210fc22b20063dcc0ac80ad1b72403c1f6820f01260224329821f201208d4404882d082214b41dc84cd24b108d61078085244a41e470c845d1e0604140ec40cd9b723dcc0ac9017201e0fb41078093010a0dc403e922b0cfa2014912901502161044082901107723af40668039089e0bec975422ba01e083c100868106e23dca004d00b2026083c80780ab20063dcc004822b202e080434083708457404c80680a91b72403c1158db915623f42115d00f07da083c04987450e9e479c3f19351082e16a433c90d080133dcc0ac80ab2006403c1f6820f012600243a2874f0e92479c3f18f8f04561044773900105e20ee47ec901680133dcc0ac80ab2006403c1f6820f012602240048411082e1eac77383b90cf2405480b8259200207ec7c78235244a08aa12cd22f1fb219c42e18704846b02ac801809301120bcc8ef9009247a0722115c20f201e02ac8018ee7202e0fb404984170cf202a46dc884b0b524342004cf73201e2014004807c84531174aa540098156400c044820103f6405c800862b00120ec400b865a801302a46dc900f07ae002480442199d7a081c806420f86a2403c45f900b06a6348480441c985f63f641d890010c2607247e84207825a04c47a880b92671026604c8fd083df47ec78141e9843a041423993891d7903366dc8f73043a041475e91fb08ba033480541d9a3f63af20eacf731b72087408291d71d7907163548b7c832b0a6466b801e82bf10bc8708018823f047c21895b482331b5c380407f8d6a1684385807f256a035c38686b50772076c2d28323063a236caeb83c9099e04640fb839125fa009c92188450c321d4c0af81c482331c2c95a84cf0e1a0ee40ed819500d207b402386170c3213641f480a703fa04643a98c190b6e1ccc17b855902be469208cc64b0d02362434d811913d501fe35a870d0e16076c0fa85a503e20654628804725fa134c30b83c9053e068415f807f031a2684152861b040e478a0d0c1a3078d035e0388d1126ae02e406b911715421a248ec808d0341035ea87871703b234449ab80b903aa) (q (ReplayFast.packedGroup 6 0x10b40758257002a1b841258cb70c020e545e381de849703ac3709599002a004c9dd91592b220a5c5a7800d009602e421680eb0dc24d4c67e91b7049601fc29c424ba216158c9e0424780861bb2122c5f70139090e5618bc0846b180c66f422d885a2a6a115c29d03ed08a64f089fb1a12274a0e9c075118208ac5ba93df04520db411685650932074c06d8f4c845b18e4371422b89322eea114cb7526461264114892709fa2e9a114c5650932121411489270a0e2dfa114cced01a5089650a95bb0ad1025e04b89ae82630ad4098421f85663bc204bd5bb012d08764738a23116d0866362887c841f180c637420789b201fc12041ef8a26439c70441eb8c8a1414187866704c10556361815483d3010c37441e788461eec1fe4029875200a465041e19382142445981d9897a474a0eac4a11a51074e25d91ac80130d4c004401b8862006a0e4c6cd048d06b61a887a882db13ec0b6410b8a16042a0d4c5852735001e3348006832f4bf421e4187865a0be20bfc6c70f3905be215847e82db18eca104169856e0efa0adc4b1196505662ec85b480ff1c5c03f4147804246540a3415588160ed20a9c6410e7e1fe43fa8ead061615c42cd41458e3e17e40b74139a446372c1dd90908263190c3d0412f864230548a184bb0f6e17c421190cb235504868728a3703ed04762fa914a823347c4a8041139f723ec41ac8dac820f0a6c50c41019376034a07cd5910349038e6ac93ba807b180c01e40378bea046200ecca900ea00742ff8a16803b038c01b801d0502144c9da40e380ea00dc2b384c1142d00de04c85ff01c600dc39280f928220e94a1140f9a9c244f2071c0f90131007661780e30bfe538c9f381010039038e071943910a2020a071cc2f0a2a00dc392941119521c7435a807f0b4a210407141019b6201e201bc7250eea04740898cdb020e26fc3929151020215ec2d080750b4a00dc1999439098e0d1208ec107022615ec2d2803703ed044e08389bf0096041c4df81130bfe047403a8b3a823b044c2ff8107137e040408e909d10750476392874d020e1c9434d85130a16145c08389bf0202119c3de8535023a0cda089c107022504760fb8120821714dc2774107820e04262ff8098820f041c2bd859f240232a43de4107994a1a3c64141018e164d9407c857b00ea1694311801f020e0b24a8e8101095e0a6caad88691d89040608081078af6188c00f85a501f21c2c12786e10a3d04062bd85a50c4603e403a85a10e16467c751810109be53e40f388db021226b2080c57b0c46007ca7380f98bfe538a07bc32d06421832074c9ad02a22692071c3e1104602ae05593d881932c245f5817f129d031e40e87730ef2204441f84410ab62e4a060d5b3294e4d02059c17105a102be0c292c7014e0b72056cdd11bb102a662595d1294e13b204ec03d013301d450b407d925a0a4a03dc0012b0a2cf202cd02b20ed015ea8e8f90807b12e436c8a3d2b3202dc64b402b88025502014d43b0a81009e3159112803b17fca1183610e3e10040648ec6801317bc01483cb09fd001604d8b6b00b100067b98001000a36e40048f0301f2009a004c0051b720004004801d202a403c0158001189a4024aa5845d07064d54805802f1fa2400c72c81eb18d9007600480051b7200f400e900e807b00146dc8001005740440838027a3f23af200ec0a52a9611740b391bd112e402c80490130d560d5c2f78555244a20243d588530822400c33e83bb202e1fac8064009800a36e400080091d7a041c8088c25237a40247a88ebd025e4bcc809801d06a2403c35580a50aaa02b414e8e58803b00040264009800a36e400091f8800b096c12780051cb200f4085901100fa404c0ac81051d7a087404e81d5110e312cad9808b1ea2117480586ab026222fc7a8900720260024804803926520bc417d82a7068e403480087e709aa388c65c8613073900267a89007003a404c00081a9182240343f39225248e47fc9158057200207fc10681db2006405c3488242800b1af4359803d0216404403e901302b2041475e821d016e02746788035001205b40b38f51049e56cc0029269089e12c48e389ae800b1aac805845d200e022c01a86bd0d7e00046788145000a065c00c82f1117e0d1c912922b03fe083480190171a7207b412281d324ca328c31582e90602132a002c2a7200100060428001000a39640548009849e0752002c00520263dcc807855507da083c049802b0822201c9238009004e0162004c07b1d7a3dcc0048085025a04c404c402ba01e0f2c015900880f7403c00290131ee615541f6820f0126009409c80ad201200ac39e805880570024807808907720f0492c900c80131334004802b1ea201ec72c81311ee501ee00280010d7e133401584ed0a1e13cc7a88009025a3dcc0978ebd006a58049948251075604f2015c001001204b439740099ee6002472c900f000a404c1f68001041e024c042855500f6401c0158f03015a402407c8ebd043a04040719010815b0f2c39e89e280f70014809900f00f6501416b9003015a031a03dc00520260564807855507da1e34415852c8013403c002901307da000404980850156400c7b9855502b20024015900705ae07fca02878d1056218c29582291ea100ae0608d3a801302a410e4005816600ac7b98001010a02a472c81530012) (ReplayFast.packedGroup 6 0xcc16a89fb0066076c2c693d300ae21e44e094250cc9015e3768485231a4f7a024c03327065182019c1db284a1b9407c81db00ae0c140f2803300922854a7386b319c9015e021881d0c8e274c4fd849d2a6501262f38647248227ec0aa89c0806706940f2803328fe2074323858d01f500ce2c682b9006617744c440338b1a2bdc5718ad913261e6a012c12d02a2191c15e8043004a1b9c4fd40258a0627ea004c0130536002404b8049002600942278057135e0b24a8e803280af054459682c91db600ce836907306b641c2012c025012e004c77b8056804b002404e80970092004c07480491c8e025c0ed845d1f323e541ad8c6d1f3621647c9400988ba004c024809722660a6c02b8ea9013a391c7ca80091f2e0bdc01281db1f32026c1e0805b0eaa48948b58ca725f5002600980972266015c14d809d1f2a391c024845d086a00ccae780088067004c02480972266015c14d809d1f2a391c22e8435006600267c980091f3100ce47e8edf00664bec4d7409d812e316c0248013013a04dc04280b523ae02e477b80b08173113c15140b580260a6a04ec013053644cc04b80490026316c04e80b180ae0e2c4d7409d98b6573c3f7808501de4a4a04bc0db0a36052406d8049003e004c024851b297e0a6c625814f005e4a4a04ac2bb135d015e064815115e9014e16480568093014c194831720622a2c0298329062e30549dd8b1d1516014c19484b1182a004c2108097012a587409b808523ae01240098b3324b62a2c60a80d300a60c9c18384b116ba4e8c5fe81f12bce30141978c0a812b025c0098b3323e22a2c02983270962305421081e704a20c1c5f9876301a6540435786d903360a6c60381c309121824af3866d180a302c72588570725014e86b871b0962004c2108053012a027436c8c7f1abe47c409a80ef0091027600980950536025e258866104b50256029801302b632f42588b5d047208dc54c860923f20e32029ccdd182a12c40fb8c5b070d012614d86d908fd00ae00b8589039e02c2009c02b151600ac029959109623054127813b084202542299419062e30d404b80130091025e370870d027a1a545f981cb008e19ec13a8482809304ec60a8049049e1b8421080c7243502560158053182a04ec37084210e3202e2029c4b1182a0124127813b0dc210843ed8095197a05cca6f87190652008473880c68057093c130824f035e1b8421080b50056014c8ce93ba80a7014c370824f052602d490d828f0056108423f8b47089a05c48e593bb1a964b3c0f8402b849e02d490d8053013a025c77b80491d2e04ec370858302de2d1c22680e7051e0a4c8e5802b28ee56ec2ea860d1f9e3dc47d88f7d022647bc7dc40e7816a093c90d8583002e386a05ac053013a025c77b80491d2e04ec132845d079214c41de802d01ce005c17892c325060d2c92880b50ed21cc40c5818d099e4afc26940e7872a1c3438b842101ce03dc8a0804704e600ac97e869b02ed03de3708b4681cf0e5437084830e1a1ad43709141008e09cc9c385d6812f1b84210844f08fd004e210921b02fa34f4009405380923a5c127813b0dc210840758053089e00e404e809710d605f419c80f7296d025e386810d05f65622029c0491d2e04ec0299477012e1c64073800f26b204f2073c6b5013a0e541548277092a175204bd47700a63bdc09d86e1084202e4073809d003e025a05cc0b9027904361ca91c5008d014ea3b824f035e014a073c51926b1014e77b80eb00923a5c127809d003e183473895bb078d01261278261049e0124029921a80931ad438c923b2c5a554402487192c5a1ad491d824f02761174073804704e609d4132804b04c20ef426792fd24da13641a581a123c207f405a9205115a0f9caa040e780fe1c3409d8ef48093012425787192c5a1ad491d807f0e1a3a5c127813b0dc2108422e85a900960e5407394a30766120c1ff82770bad039e1ca8265008e185c13a827300c20ef426784d903fa09849a9926d287e0d2c908963f031e134a024c7192c5a1ad491d807f0e1a093c09d842108a62fcc023842101ce0e548d3804881cf1ad40d540c78b1602e600781f8816318c47ac8634813b00bc1958048812b0c5c65e408185c60202010d511002703ac3709599049612c4370842d01d6120c25a84b92b220df404e84d1103a121429080b90196095c00a800d00260c1c12c8293036e06ec27585d100420234aa38095132202c438880e70446031c8ed40e78d3207c45324021849612c425a800d002a10b400980eb0dc2095c241837d04b20a4c05c809d09a206dc0dd84eb0ba212e4ac884850a42032c183802124ee151c04a80b101ce299411381f081cf1c4440e801312f2088c6c080c7a58601440638441103220443ec878b106a0b740a0855b11d1031e388881d1726156c3eb883715ce21ec12340b1972a2074058880d23162e4a058c8f3016239ba04ac81d15ea389c04a88f301634e140218d28812b207496d880d0bd9008612584b1096a10b407586e104ae120c1be8259052602e404e84d1036e56440ae84850a420d4406580b1060e117429e850f1aca02441eb80932b76031c132810d021e039c8a3874b008202540108e42836f0054045808f036e551c2a395b50da90966ac881710cf64b3c11086990449092e00a824b01aa2c2a125c00d0096)))) (q (q (ReplayFast.packedGroup 6 0x9dc04c82970162007c8a993352b76028a058ca1f04c10276585826081331ad4a29941b008d020e127825b003a01fc13b849505fe031c5f69344803b3a5c127801d04c100ee5848179129d007600e80830c1634840d682a900fe093c01d828704ee21ac8468dd717da02e201dc01d0106182c690807f007609d426b403b80fe02dc00e80830c1606b4690824f013242346eb829106c603b405a803a813301fc00e80830c1634840d682a9049e09ec4358bed108d020e00e8d210106026414b84d681073a5c307401d803e4d1404e80b10bfe007404180750192028a04ed3450072348403f824f1b6202742ea82a901a2036c5e883350dc209ec4da40d19a4236c43e6809d803a099a03fc24f003e348461a8297013a01fc306860f00ea167400e808301920f1c0518aed086e067a051cd2126a6060203fc09d186a0a5c127801f0dbe028c99a80d12c2a06d42e0807f0be603a49628d41008d03a643580e880ff00e4127861115062e0403f80bb13aa2952068c297003e4cd401c86df1a42093c13980d10c2212b42bc85d7044219cc3858787030e21ac515926881a316a42f980d10bae1a3434781f71a82065c3fd8c1b15ad034635a858505fe03a2051c6df013a30d4127801f268a00e40778c8501a2028c6c08241236617cc3478bd10bae09cca2940a3a68a30d404e80ef01a2093c64280390dbe176414b8d21003e03dc43587fb1a3201d4a08835514563acc051864b057e3ba450a89970d4616aa07bc24f0d6e19dc07b961481df00e436f82971a42007c07780fb0f62556c06f80750af2504405d8ee9040d03ee01c86df049e035422480f7052619dc0be40f78dbe093c0da91110b823b7cafb86c081df00e436f824f003e360412085f30d1e1ec406a8449236605f42eb91cd28a5039e064821d004a2bd204ecd21049e027436f81a901ce0aa4435826100724eec86c40e9a7761fea073c09d186a0a5c690801f01ce452c99a87cd052e007c99a8039229606a436f824f190a19243ff8bd1066a3b7c24a8047239a0482073c09d0dbe30d414b8d21049e007c0738c8529364cd486c87ff05f621ac24a8047239a19da073c09d186a0a5c9a280e7229627fa073c09d1a4250443e6409d849e031c98780c7186a0a5c690824f103e132c04e82a904c20a5c26386e1099600e41e884830ac6442ca9a40c79a42211a05cc363213502d622784c6813b010c04e8c0681633a5c30640af81a6285a04ec5e30baa007450a4097960222ac574407f8e1601fc1f9406b859e30fa02dd53b27d24cbc119869680af105410c4033836a073c93d402b8606175a004c58d0dca06940a8830503ca012402b851b0066191404b80090056085c18389af0bd6016c28084a7080e01ac376405b8b1a012437281a5060a025c02b815103ca00240158217135e17ac0198645060e4884a3686e910f2220c3df87d900b62bdca0a8ab2812f00cc3228025034a054402b804903ca025c50e8a2d0d9e17ac18586e9244221fc52e873f05aa297c37594910d15025e0198025034a015c0248501012e286c1b9869e812f1b3c0a88a2f0a02191428d85eb0616101c374806b90f21ff41e98051296500ce01281e5147e01244d78151060a079402b81a50056146c2c686e50012012401984c9283100ce0a886e50092015c0d281e50b1a0024182802b042e00cc25388fd2b9e3b7c0e3862f0c6a192c0e1806b05de2b6c02d91791529016e02b81510a360c143a681a50dca016a035cad122f22a32015c42708461094015806b0031016e16a872a80af079402b8b5f03ca015c5c980492992207432289af0bd6075202bc049012e016c02481e51622025c2f5849d0dda21e402b88830fb21efc0f28025147e505454b409783ca26c404b8049135d025e02b881d05661a7a02bc81d0092079418281a50dca2b2c02b8097159e29ec562864514fe1b3c2f58407244245fc571887910fe1ff40a983cd24ea2b9204bc1e5034a2b6c02dc79b0bd626ba02bc049034a1b94565881d03ca2b5446c8b93159219142f58d288093015c04b804903ca069456d81a500b62ba2024c1a50092015c4c54097812e054202bc15100ae025e0d286e5020d015e02481e500ae025c2be89b3260e21e440881e5103a1b0c159879d0b264a6c4d840978bce177440e86c30c8a025c02d8b93139221e4159879c812f270c322881d060a1b94361830f05661c5477187c511da127424390f91df62eaa02dc6cd040a122c64d405780920acc40e81e50d8638843748879102202bc2be9533152e2d345a9929b08361642024c3050092015c02d809d012e181c0588ab5153a172c56040b1856616349e986cf103a02be3228fda813b0094a06940b10f2220c18787bf0fb2292ca0a8a9c812f016c0f2858d1712085202dca8b02a1015e0248645034a05440128057012e33745ce83072442289202bc049060a069457f8ae90f3617742f38b030c0e2c1a024c1a503ca2b6c0a88a8b00660c1430981e5004a2074024947f152e2d345b4849d281a21e443b888111061ee441787d90f7e0acc160826921f2086405781a705b10126182860703ca01dc15983050c0e20740f293cf24ae2a5a019c1e516bd0096012804903ca00cc06d9344804b0094459404981a6163402489fb00ae2da4280805b01374d9c43c405ba23a12ac61586ec80af) (q (ReplayFast.packedGroup 6 0x3c9f08a170092280a007c33b08de33b425d83211982002c00780db00c6285a007c60901b6193c135829b00a5002e0058917053a0c8460a8519001e0e1c1c484bb097e1214037805107ba4aec0ed843507720d44a3a80d52896032c304802b002a45f4708825d0d2606240f88d53142e004c44087772b7609940aa8023021e027c02087470f461e5c8f9819d1ed100ae38582cb061a058200ac5410c1219e428c848507ba0e3c95d81db077200ac399871d061a3244349801501923edc7e68fbf1f160fe41009582802b14642a08733192227bc2ec80132a2e21e44408825105e005401a886728c634bc87a855b175900d64f78af51256156c87a8ba8802b14642a0873319221c74349830d03e2070c6a9801515ea36ac7db8fcd1f1603ec7bd4015802621e442a951713de176400a8c7712760724492402b93de182428c9475019617640948143046206f4009951709fa21e44218785004e005468540278e22564449e4015802621e442a89ef09fa1464a3a9591002a306c9ea853106960f1c2cb81330121005633c869303e2070c63b899502ca27d2007c00b122e01bc14e851906424aec60a93e1001e020ca3a8387097e150406a824f13de11140be92830a620d2c0f98733025208c40de83c9078e004c2cb8133016a21e2007c3210e1a33042118d7301c5002e00589170642457c0838cc1182a26ec935924503b9002e007800b122e443c1db80890b9226ec8d5400b801632b448b842505e2005c01a8e9700e6003c08389ef04ca0c8460a843507720d441c485fb186a036c14a80270a8249ac5e491ab024e24b41e381d7010e024c13c807d02aa00b418887df0e9e01046d28d971b4e317c8f28daa801702646568917084a004400a80351d2e01cc00783210a320d441ee8303071218242d486df0056459c040826f04ee1b04941924d09a614c43a9829f001616da040c395079d01ce00783210a3201cc90a86db0d6e1afca5883dc80e701ccacb807308de003c60a80810cda17141278295051501ce237800f266a01cc040c9170bf6036c92d91aa80e74cd400789171a2e036c8d54035853a245a007c917053a03c40639597122e0a7400780f1018e0c8428c870b006a039c45a863126f2584c05e80b7010201ca073c917006a0a7407883210a320f741d38c150d920e2427580e681e3305467c86c92429031e00783210a320f7448b829d018e4d0401a838901e2035445a40f1874e0c849a0803509d60c8428c80e78e16530c1868608818f245c14e8c150d92003c35d8631122e0a7428c83210e1608bc3a6872b061a0e2203ecf631ed23dac7b78d9d1ece3d047b281fb05e602848f2400f81ce565c4dd800e80e74dbc31e400f8a320c8422c842707ba245c1d38149182a003c0e88659018d003e358800f032201cc04280f100f9039e190851907ba18ac48b83a7053a27bc1328c15086a0ee41a8803502a648548a184eb1aa6036c039926b1792024c078812527760624a619591125a039c0ae8155023636947bb8f85028e3da20aacf671b463e0c0a38f7482370bcc011916123e6046c3f08f4f1e961e947a24023804600b46ce4153922e00d4190851907ba0e9c0a4870b182a1ac487e81910b7a26ec01a807324d603c414a807c82931afca2c80352681041e70a810681e347ec078842708b1050635d903a807f1b948fc803f266904f615886e8813b143c4f7407580ea1b944d7801f140617ac004809d0c22079409e833502820a6c84141418a1a26ba09eca03003e509c0a8413b8c7e279209cc6cf150104de0018f90825f54e460141138bc626ba086c4a9135d01e601c8078821710244d741098e164ecc7a481cf03ee0f6449f408380721b7c12784bb03de0a143dd8321036a1adc04182e507b9041e097822e81f70fe413640f78316283489540ef87de0012058c0710a2e424c638808d016103a62ba813881a307fc9de40c7a2d2444499640b98a2e1d3205ac4fd0f3902c60a59231029d028e8ad855a80b7016c2ff8b4080b70474051805b0bfe508c6418bfe814717fc38f869c80b704242d0871f021215ec2bc805b016207142d380a303e902c638f81090af6016c35a81090b4e1c741ed81f480a7032402940af891e464a055c23b2969028e05587ee813b00e4182870b00724d940a84099863e43a2048c01310f21b0c3ce40138026546c0f44083849e00cc52740138132004c899803901b6305406940138132004c048809d010601fa04ec04309561bb2048c0430dda07a436580908133010ca8586ec812312ac5f14083848a00e203fcbe100cf0094531405d942a49044b54039935e007601c805d003a30d414b806700fe4d943d680ae80ff4b442704067986a0a5c00f946880bb031400e8bb0807300e400e805d0a22119a02ecc35052e01749ce8039003a007c03380270afe119a033c01d1f5a3ed41a98fbc80bb00e400e879315d500e661a8297003a093c00f84c9099601740098261242e0dac013c0c900ea039a00ec07f049e007c00e86df007215e461a829704ea09dc94380990bae17cc68c886b268a48dc2248b0d01ae4d3451582550872009c10d800700ce0244076816702162ef201cc01d0dbe348403f824f01060e548c88039016e1fec224817c810701fc00e824f0dbe09d413b809910d60274127807f003a020c64286df04ea) (ReplayFast.packedGroup 6 0x192033cb7921be2172032c9ef002a002c0f2801310f2204499f9385082a4f5c1b74063803a005400581e5049e004c43c88111086010c31786bb0ae24e2c4808261055e2e641b740578b1a1824020c00b0082014e1c4829d225d011624081f109024344115800b0b1a18244088b150c5602342009093071253fc3318307090a27bc99f938500ae2852016c00b062a00b4020c4c5070900c6385800b01c20a544ce400f803a005400581e5005256440074029855e276a007c1e5003a00541748007001e0064075870b02821b842c686e50c12093c01480711c360a4c256804502e2224409a8dc1096a0892014c2e9001e006407586e1049e386c0fb80dd08aa0a4a007c70b049e01bc19282611c3607dc0fa80dd006204d41668ad300c9001e00e870b002a002c0f2824f0026220c3ec887910221b7c2c080070d8200cc014800f001a0044ac8949b00de10fc192843304c230d40fb881d0062088c09a866b008237a457493852b760b72007c01d03ca093c36f85810e161b04019840d2b22003c00e8581002a00b437295910016093c36f870b0d8200cc0148860805b14541d393be801f1c2c00e86e5269a00540f2824f0dbe1604360803300521504005881d008614a4262800f10ea56ec9eb84e5014500a637c8b80804b143c3858a8f085e56d4650816b0052315c8c386af011e077c1494023839e1fca00ec0f9003a25ac4cc93cf0046004c43f873f004a387c01640258046004c44187d910fe1cfc4b580250a9a007403a83b9002a0d449e78999284a0174aff82dd041a055c01690fb07de029439d8410805b007450a402380fa007600e80230a9a00944b5401d805a014c00e8093284a1b0c031881d154a1e72031c02d00a60224a128067195227bc0398a4a805b014c00e80890126210ca12801506a200b4127804301062702016c0250c8e010c3d68ca913de00b49068073139900b61dc80250a9a191c0218679060e44bc14e86190b6e0fac179840f101248943f083491a1600b403991f280a7020416a801d0112010c04988430b1a2d84029806300da0c1c47c89ee80a7014c012406d8112004c43d94250d8647ac51f4063a41a29b200ed485003a02240499425049e3214012858d0d86018a00ed485004a28a42c6942501125214012807f07721c2c0498825102219e404c801d13de00541278c8500da541440e8a4b05c230d46f48260803b004c44187d9110220bc021867909ee12ac647923916aa060c2ad82c30a4a007204cc3b90c26004c43b881b00861ac435786e10dbe05ac5288a6f13de520c67a846b21ee107c057915d030a0fac1a18cfe80c724c4031879c812721e40098089860a52140044075804601f4029801311061f6443f873f10f24f3c127807515d207ac56d4075a79e01d45b881eb174501d600a8351010601d451f408383d6274a029c053002901f6164953904821b9414d805d20a1019e31c86470c7e29d428b883b14e5008e033801500fa22cc0a8801310f2020c0118c490405008e0a880230112141c5254089802621e4a12858d0d861e7431c8a4b126229cc6648a510e82457a041cae90a0e28a404d80128047008c0a8801310f2509420a9445119d008e4cc89ef09fa00540a8801310f2209443d94250b1a080c0118091126229d452581170a2a1c9420e8c7309b60e3c2908c3b075e2e2a00ec01d01a10206005801480fb002c06940758ada387c87d90cf041a0fbc052841102ae1cea039c4f901210196335932d2789014e25d91d280930124132826b00a61df2031ca3f0a0a292a029c81d0d9e047c45d8cc90f8221ec374917f0bb232745bb404984ca07943be4045a59e32540f84041890a240c89d403b861226ba01ac7190e164b0caa4814a805700ac14e8c5d0062455c0228929266e47540438295016500ae015851718ea475499b83c70346383c26c8065115a3064494402b85fa511c56e89290e1a528c16f40238d8a149a00ec3510039005601c80748007003c0058003002a008c5f540158b1a574400a4003801e17348c38e972ba21cd4081800323f200ac755400f801e285c005849a8047004c43c881117262ecc71f8940801f3a5c2c68151001e27bc28780a9059200546f98735004656ec015cef301fa3e8a011c58d02a2003c4f7850f015200546f987350592002c08195bb1d5620cc9c8803104b90056164829b037204dc2d9400f801e0b240118df30e6a00d2007c4cd00160b2400780151be62e4c0de8735019e3b3c755800307350056164829b037200ec7c8400f8ace4f54ad982c90e6a00aa005c00f1a4612fc5ae80151be6002c1908c15018233e406d8ccd0b8e032c4f793d5008201240de823109ca56ec362863f02e9012616480351d16110c0bd84931f8901061648735005600d6add8fa4805727bc0de8103022e000c7a24015801e12fc6668519182a51bc2a0400f801600d450b80490056003c4f783210a3230547108cab1c6e24ac00a917f10f220941ee838f21ea2ed201ac32122861afc35b800b01c2539a015c00b1a9235c428c832101b6116420c845b090a002c60a800f13de150400a8023055a053c038802b17d613dc1218bc1181a2ff44bf8a7708da1b144108130805701247168879104a2f849ee910680470b240114015802a04a2011c29b037241d200ac0490461003e0058ced0976))) (q (ReplayFast.packedGroup 6 0x13c44f74019875227ba00bc53313dd005628589ee802710a44f740118bb603a2007c30b135d002620389ae8007000c50b40078a42159a002c5df135d000e30a8003000a040400a4005800a0c1400481510e164d949e78007000600140d28987000e001400e8003152e1b3ca0f86e8800f00140d286e5001e141400386a1056604e43748879061e141432295fb0491003e0028151060a00243859365279e00140d28ae9056619140a886c3027a21e443d879d23d627bc0248a9c800f054418280090e164d949e74005ab22001c002801310f2000c3618077001e0acca77879c801f001c0218003245a2b6a003c003169a001cac882b315d1001e127800729360014001813b002621e442a884310f6010c36191eb0f3a27bc0078d7d173e48341e18c772606070c36e82550949003e003801d002621e40028665172600ac361887b23d627bc127949b001e16a4a0583070c9206cc0e387870d59003e00380130d8621ec8f589ef17361c34127801d293619242528033079d001e00180d2800b005400e800301a603e40098879102221ec02186c3049e0984a4d8c350c92032c002881d000e07acb1a8e630876110420c858d16a6025c37082b3121238ac3b640078006093c00e8261008603e461a8005002621e45748b93056619945a6400581a64d946548725000a0aa42fd80072346011c30b9109239a0182003c0b92946482a002c03f254e48ca001c1e5003a00540018011002e002c127826107ea34fa001c1e5000e0054005824f003a004c43c88551022210c021858d0dca000c31c8575241a0c1ca01826113b6032c961806f003202f405b8005001e2e644f7801b03864ad490886212c2a011c36e889303a63a6a00dc24f04c202dc961829d2b22002c0f881e325ee084402396150c12224c1c680530989003e1278261016e18e42ba94030016276c96195910b1a0e3c63b81c303e2078c97b82270422551cb0a860911260102002c1e5049e0074021801310f2210c001826110aa18e42ba920d060e500c00a800b13b6001c961806f00320a7403495910dca00141c783d918ee070c0f88233001e45f46549391047e1a4c29f897c801f28cc01440059876207443a809080071b9400e81e50086004c43c8811002a001c002800b0d86000c0078ca9165623bc00d870f1d4d006e477887b10f21634011876c801f00540018515003a002c37281e50086004c43c8811000e00144ed800f00de006400d83dd22820edc9fa8053011e1454ac881f125ee1a4c2b5401b93de004c43c8811060e00840e9933f173d000e00e801500161b940f28043002621e44088007000a276c007806f0032014412787850b1a207400d802107ae074c262959104c2000c4778d2f019602f45cc80a30122009c0de401b8dca001c00e801500160794021801310f2204400289db001e01bc00c829d049e220c3ec858d004a006c4f7959111de34bc1e3802907ba1c6c016822305ba098457c8f5f15d100b6005869d0bf6224c26283868053002c8a083872782131200dc01503ca001c372801d0086004c43c8811000a003c00589db00de0064012881d00a2093c3c2887b0d86143c218864f07ba23bc69783a10eda00a400d802d0ee2044409f894a805b4af406c8548805334bc40e8013110220bc43c87850b1a032c9c880270a4224ec7ad8c67123d009600a800b103a004c43c858d2b2223bc048802384323022007c007003a005400586e503ca010c0098879102200144ed92c2800b0d4412782650772076c2c6812d0a3a01c4155949b052a001489b80b10e1a32a40a68019031207dca879157026a553c95a819902964dac02a8d590c122d1401280232bc6017c3aa87990339001614a824f293601c48729157006a003ca8780712586066495a851d2a9e093c13080cb21ca04b4005835104ca0ee49a695310cf20f84012800507ce0edc6b48228804b3a146ff95e325ad001601195e30009008e73f8d751cba082405080f6801f4394038851d025a0d441dc83c9269a54c461386791cae3ffc7fb95e301dd001e011800f000e0054005801d0e161eb437284c503ca093c13080ab23f20e1a011c015000e003c8af89ef003a4aec38587ad0016079400988830fb221e440886e50c0e564401183a30052009457488d32bf63a6a014c00b0dc2093c3858261024207c431680ba804b1b841278223046630740768025057e2aec149402585660b62011c01d002a0794003800f2b22181c370915f13de4aec005824f0026220c3ec887910220f741ef806f00460094111823303da09844ed893f019606ec0758e9b05262ba49c29412804b1c6c30386e10e161eb4084869b0d7616240e3934901d636ec2414023802a1c2c3d6800b2785003e00a8007003a07940078315064a002c010851d00e21c2c38e865d1456557c0b040218042037c32e400f802a0c54192801d0e16001c3d6800b03ca3f84007850f0752193c011815f05420092007c9ef002a0c1c00581e5002621e4408933f001e5644574400f802a001c00e81e5060e004c43c881113de4cfc007838f21261c2c3d6800b172622044178b7f19a6248a007c70b0f5a00540058b9313de004c43c882521ee2dfa003c015001600740f2801310f2210c021858d0dca001c304800f006200b4014804500ae0c1c192806307520f541eb80671a36) (q (ReplayFast.packedGroup 6 0x16c50a864100172704005809d093e274a003c003000214744e080070c8219140198a14800f0034000851b13a600144fd86c709ea26640c18021043e260a000c00d0006266400289fb0306001c501805b142a00044b582b9219e190c3e8800f21e2274c40e817e801f000c0068999000a27ec0c180071406016c50a800112d6433c3e886430572090402e88b30a0632fc3ce4001800600340038a0300b628540108983000a27ec4cc811d000222cc00481690c8218dc0888117138200645084009801a00144fd88b30a0626640c1802113060b24a9c8cc5043d0006001800d0042000400289fb01ae083c63789c1021a002400f86ff2a7242da003c00d133200144fd81830042260c36280071382002c40e801b043d001e0068999000a27ec280802113061b140c18645043d0016001800d007227040098a030c8a1b144cc8007003a005400289d3004a076445981792a7221b2002c003000e005401c801d0026280c00289c1086a0c3c008800f091a466c4f08a0b02b2538a00ac003001a1c8405c8874802300340018013140600e4002801d13a62704187800f2336282c2b98505130626641268f9d0b0e28543af89e0801f003400f8029066a54e48534007800600340098a03000a00e44e08001003a001c00780c3003e00d4a9c89d3066a00a485340078006003450880391382004c50186450d8a466c505800713a600940ec90db10ea28540178010800f000c00e89832336282c36980390026280c508800513821414187801513c2106c24680e5236a203c40d800708d90056001919b003a538c3af80170bb200bc43740138006004c01e80228027000c01c89c100b628543908005006e282c08580310026274c01a851313c21b4401380150e163352012c0030072078200aca151422064c2bb80408027000c3908005006e282c02d8031142a00e44e0810b002628442bb864d0029004e001800d0072270401d85050d8e001402d8a15021619043858013071e0f34401952910ea1e82009c0030af61c8401b805b05b6159a002c0030072270424284b7098212f44f089d30a0a00ec8da88150fea1fc43fc873f000a004c501805b0af62854085802b2b86282a009c0030076141432280131416051450a810b005a0f34325838f18c1001600184b713c212f44e9841b0982121401c89c1142200fc5018d93000a009450580bf142900fe00180391382284425e89d30a0a12dc4f084c1007646d440a87f90e42016c50a810b02da00563b380150e3900e600193e70a2a000c00080c3096e00e2005c003000200d400580c2807351bc001401b800618e431f8a1100362852016c63f004a1a1a011c0030e42000403c84c10469006e385833e80270014597400d80060a64000cc35001a00041648003032a282a006c00d0002282a006c2630006003401c85fd0e0e065400d95b31e221dec38981831f210006000800d803e00e400680948003000c01f85a9037e000401c802d039a1d7c009918519ce55c2009c003005a073416485a9005a004c01f81bf008d004e0018d5f0e2e1d7c25c81cd0db2117401f81bf000200e42408675011a0b3c1ff907120e641bc83a905127c611e42a880a703fa08b4009845700463d52016c0030b5200fc01c802d008a2d74a1b80430cea0b3c20081b080870114016800316ba00fc2d481bf000200e400d95710cde01ac0214045805a00fc2d481bf003601149ed804700f60e0c1be80ad170a00fc2d481bf0002422c0e083fb041616e478a908720f6058c050804e808f000401c9570808b00b401f85a9037e00e402280470cea023420080f52aea41d2023c04900050116025803f0b520132016c03f0b5206fc0228047005a012c026d2530ce9012e00196210c4d00b60018039005a01263028058805b16a401c86750cda0f9c1ff861320e241bc836805905ee0df4016906b0fce32e47094047800600fc01c801b16ba50dc33a8bb3059e10040244045a7b600fc2d481bf00020114025804d1e3a011c03d404d800216e403d8f15008f0e0c1be80ad01fe011a025c003007e16a40df80010072006c5ae806b2ae1012683a8d4720e5011601f85a9037e000400d807b21162ecc022838306fa02b40238555210e16e484c40479f2a16e484280cd2131011600090890aa63e542dc8f9e80870004844908b08c23ad201fc003007e007c110960d0426011439181cd032a2d5c505807b000607343028a15159a3194021401f803e0b2201fc08b007d011604582c9007f00e409b803e8073000c15f80390e460baa021c021130500e60109538805f064c505401d80061c848c784c10071006e00187210036130459b401b8072007ca9c8003003e003401c82c922f6006c12f825301e608f200dc003003e003401c82c922f656cc097400d994e000c0178039003e0b2403c8511242e012c02680c51b3200d436c800d010e021409182610d7e07dcaf0801b1aae40dc44c401b8a8a3a2c75280cf0229006600c801d00361aec16d402b804e044c01540418b76441201fcf911b9a300c08291d71d8900d600184b30db20084210811880433a5c0014017802a005c00984b51c020082019c05b140500c60898a14803b027400c801c805b0d441a3402b86f626ba014c4a3135d009e1a089ae804b17a44d74023899a04aa010c4ed13dd007627789ee8037) (ReplayFast.packedGroup 1 0x70012001c4598001000a27ec0018a030c8a002a001c003000e22cc000800513f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41815 : (runProg 6 (evenMask 217) (s41815,get4 s41815 0) p41815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h118 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41815 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z1139 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R (R Z5865 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2704,Z6878,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z316 7),Z3863,(R Z7744 u28 28),(R u7 Z316 7)⟩,⟨Z1381,(R (R Z5442 u63 63) u127 127),Z1381,Z1381⟩,⟨(R Z2240 u99 99),(R Z6180 u82 82),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2888,(R Z7018 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u12 Z553 12),Z5002,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1703 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2362 62),Z6448,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3118 u122 122),(R Z7213 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5100 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1860,Z5761,Z1860,Z1860⟩,⟨(R u121 Z2544 121),Z6744,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3449,(R Z7435 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7602,(R u1 Z38 1)⟩,⟨(R u71 Z1175 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z5960,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2741 u61 61),Z6897,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4911 u20 20) u84 84),(R Z7768 u28 28),(R u7 Z341 7)⟩,⟨(R u29 Z1455 29),Z5474,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2256,Z6248,Z2256,Z2256⟩,⟨(R u57 Z2939 57),(R Z7063 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z638,Z5019,Z638,Z638⟩,⟨Z1749,(R (R Z5686 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨(R u126 Z3302 126),(R Z7258 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5130 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1899,Z5786,Z1899,Z1899⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z6784 u80 80),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3501,(R (R Z7456 u80 80) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3775,Z7652,(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1230 u84 84),Z5268,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2162,Z6024,Z2162,Z2162⟩,⟨(R u62 Z2786 62),Z6928,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4929,Z7792,(R u65 Z427 65)⟩,⟨(R u29 Z1554 29),(R (R Z5507 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2285,(R Z6308 u80 80),Z2285,Z2285⟩,⟨(R (R u121 Z2964 121) u122 122),Z7107,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z678,(R (R Z5041 u63 63) u127 127),Z678,Z678⟩,⟨Z1773,Z5710,Z1773,Z1773⟩,⟨(R Z2448 u127 127),Z6600,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3337,(R (R Z7293 u80 80) u82 82),Z3337,Z3337⟩⟩,⟨⟨(R Z969 u67 67),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1928,(R (R Z5816 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2643,Z6816,Z2643,Z2643⟩,⟨Z3593,(R (R Z7481 u80 80) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z273,Z3824,Z7719,Z273⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5296,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2196,Z6092,Z2196,Z2196⟩,⟨Z2854,Z6978,Z2854,Z2854⟩⟩,⟨⟨Z493,Z4980,(R Z7827 u99 99),Z493⟩,⟨Z1639,Z5611,Z1639,Z1639⟩,⟨Z2323,(R (R Z6376 u82 82) u99 99),Z2323,Z2323⟩,⟨(R u121 Z3060 121),(R Z7165 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5067 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,Z5739,Z1826,Z1826⟩,⟨Z2481,Z6696,Z2481,Z2481⟩,⟨Z3385,Z7393,Z3385,Z3385⟩⟩,⟨⟨Z1079,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5842 u63 63) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2671,Z6852,Z2671,Z2671⟩,⟨Z3635,(R Z7520 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z7589 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z1146 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R (R Z5870 u63 63) u127 127),Z2042,Z2042⟩,⟨(R Z2714 u84 84),Z6885,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),Z3873,(R (R Z7750 u28 28) u99 99),(R u71 Z322 71)⟩,⟨Z1388,(R (R Z5453 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2244,(R Z6196 u28 28),Z2244,Z2244⟩,⟨(R Z2900 u64 64),Z7032,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z5006,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1723,(R (R Z5652 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2368 62),Z6464,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3123 u122 122),(R Z7238 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z811,(R (R Z5117 u20 20) u84 84),Z811,Z811⟩,⟨(R (R Z1867 u99 99) u104 104),Z5768,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u121 Z2551 121),(R Z6754 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3456,(R Z7440 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7614 u99 99),(R u1 Z42 1)⟩,⟨(R Z1203 u20 20),(R (R Z5246 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2121 121),(R Z5976 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2758,(R Z6903 u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4915 u20 20) u84 84),Z7773,(R u71 Z361 71)⟩,⟨(R u29 Z1464 29),Z5479,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u12 Z2260 12),Z6264,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u57 Z2947 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5029,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1753,Z5695,Z1753,Z1753⟩,⟨Z2408,(R Z6548 u28 28),Z2408,Z2408⟩,⟨(R u126 Z3306 126),Z7263,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5134 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1905,Z5796,Z1905,Z1905⟩,⟨Z2613,(R Z6789 u80 80),Z2613,Z2613⟩,⟨Z3517,(R (R Z7461 u80 80) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3782,Z7659,(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1234 u84 84),Z5275,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨(R u62 Z2792 62),(R Z6937 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z436,Z4933,Z7796,Z436⟩,⟨(R (R Z1601 u93 93) u127 127),Z5591,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),(R (R Z6324 u80 80) u99 99),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3018,Z7137,Z3018,Z3018⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5050 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1788 u3 3),Z5714,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2452 u127 127),Z6628,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3353,(R (R Z7300 u80 80) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z1046 u5 5),(R (R Z5151 u20 20) u84 84),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1934,Z5821,Z1934,Z1934⟩,⟨Z2652,Z6835,Z2652,Z2652⟩,⟨Z3609,(R Z7485 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z289,Z3829,Z7729,Z289⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z6112 u80 80),Z2207,Z2207⟩,⟨Z2863,Z6990,Z2863,Z2863⟩⟩,⟨⟨Z531,Z4984,(R Z7843 u104 104),Z531⟩,⟨(R Z1654 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2339,(R Z6396 u82 82),Z2339,Z2339⟩,⟨(R (R Z3093 u28 28) u64 64),Z7175,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5071 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,(R (R Z5746 u63 63) u127 127),Z1830,Z1830⟩,⟨(R Z2503 u80 80),Z6715,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3424,(R (R (R Z7404 u80 80) u82 82) u99 99),Z3424,Z3424⟩⟩,⟨⟨Z1087,(R (R Z5168 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u7 Z1981 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2678,(R Z6856 u99 99),Z2678,Z2678⟩,⟨Z3645,(R (R Z7532 u82 82) u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7593 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5886,Z2052,Z2052⟩,⟨(R Z2718 u84 84),Z6889,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3877,(R (R Z7754 u28 28) u104 104),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨Z2248,Z6212,Z2248,Z2248⟩,⟨Z2913,(R Z7048 u104 104),Z2913,Z2913⟩⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨Z1734,(R (R Z5662 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u126 Z2384 126),Z6484,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 Z3192 62),(R Z7248 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5121 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨Z2566,(R Z6759 u104 104),Z2566,Z2566⟩,⟨Z3472,(R (R Z7444 u28 28) u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7627,(R u65 Z63 65)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z5992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2767 u118 118),Z6913,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z387,(R (R Z4919 u20 20) u84 84),(R Z7778 u99 99),Z387⟩,⟨(R (R u29 Z1473 29) u61 61),Z5488,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2270,Z6280,Z2270,Z2270⟩,⟨(R u121 Z2956 121),(R (R Z7077 u80 80) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,Z5033,Z654,Z654⟩,⟨Z1757,Z5700,Z1757,Z1757⟩,⟨(R Z2427 u63 63),(R Z6568 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3319,Z7268,Z3319,Z3319⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5138 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1920 u69 69),Z5800,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2625,(R Z6795 u82 82),Z2625,Z2625⟩,⟨Z3546,(R Z7466 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z247,Z3799,(R Z7688 u28 28),Z247⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5284 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨Z2829,(R Z6942 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u90 Z472 90),Z4953,(R Z7808 u104 104),(R u90 Z472 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5599,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2304,(R Z6333 u80 80),Z2304,Z2304⟩,⟨(R u57 Z3032 57),Z7142,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,(R (R Z5058 u20 20) u84 84),Z705,Z705⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨Z2459,(R Z6652 u99 99),Z2459,Z2459⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R (R Z5155 u20 20) u84 84),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1949,Z5828,Z1949,Z1949⟩,⟨(R Z2662 u99 99),(R (R Z6841 u28 28) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3615,(R (R Z7491 u28 28) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z293,Z3839,(R (R Z7736 u28 28) u104 104),Z293⟩,⟨Z1370,Z5307,Z1370,Z1370⟩,⟨Z2219,(R Z6132 u28 28),Z2219,Z2219⟩,⟨Z2874,(R (R Z6996 u28 28) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4988,Z7850,(R (R Z541 u67 67) u76 76)⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨Z2346,(R Z6412 u28 28),Z2346,Z2346⟩,⟨Z3104,(R (R Z7192 u28 28) u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5091 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R (R Z5751 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2507,Z6720,Z2507,Z2507⟩,⟨Z3430,(R (R Z7409 u80 80) u82 82),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5172 u20 20) u84 84),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2691 u20 20),(R Z6863 u99 99),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3656,(R Z7537 u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3715,Z7597,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1169 71),Z5209,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5910,Z2083,Z2083⟩,⟨Z2732,Z6893,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4904 u20 20) u84 84),(R (R Z7762 u28 28) u104 104),(R u7 Z337 7)⟩,⟨(R u90 Z1433 90),Z5464,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2252 12),Z6232,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z2927 u104 104) u118 118),Z7055,(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨(R u29 Z615 29),Z5014,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1741,(R (R Z5671 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u126 Z2391 126),Z6500,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3198 126),(R Z7253 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u5 5),Z5781,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2581,(R Z6772 u99 99),Z2581,Z2581⟩,⟨Z3491,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7639,(R u65 Z70 65)⟩,⟨Z1223,Z5264,Z1223,Z1223⟩,⟨Z2157,Z6008,Z2157,Z2157⟩,⟨(R u62 Z2777 62),Z6923,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4925,(R Z7788 u104 104),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),Z5499,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2276,(R (R Z6296 u80 80) u82 82),Z2276,Z2276⟩,⟨(R u121 Z2960 121),(R Z7084 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z663,Z5037,Z663,Z663⟩,⟨Z1761,(R (R Z5706 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2432,(R Z6584 u104 104),Z2432,Z2432⟩,⟨Z3326,(R Z7283 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5142 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1924,(R (R Z5810 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩,⟨Z3572,(R (R Z7472 u80 80) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3806,(R Z7700 u104 104),(R Z269 u5 5)⟩,⟨(R u90 Z1317 90),(R (R Z5291 u63 63) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u122 122),Z6068,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2849 u63 63),(R Z6961 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z484,Z4958,(R Z7822 u99 99),Z484⟩,⟨(R (R Z1628 u28 28) u64 64),Z5603,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),(R Z6352 u82 82),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z3047 121),(R Z7154 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5063 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z5729,Z1822,Z1822⟩,⟨(R Z2475 u64 64),Z6672,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3378,(R Z7363 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R (R Z5159 u20 20) u84 84),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1959,(R (R Z5834 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2666,(R Z6847 u28 28),Z2666,Z2666⟩,⟨Z3619,(R Z7508 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3859,(R Z7740 u28 28),(R Z298 u69 69)⟩,⟨Z1376,Z5431,Z1376,Z1376⟩,⟨(R Z2236 u99 99),(R Z6152 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2878,(R Z7004 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z547 12),Z4992,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1675 1),Z5634,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2354 62),Z6428,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3114,(R Z7203 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5096 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1838,Z5756,Z1838,Z1838⟩,⟨(R u121 Z2535 121),Z6732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3439,(R Z7419 u80 80),Z3439,Z3439⟩⟩,⟨⟨Z1129,(R (R Z5176 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2697,(R Z6869 u104 104),Z2697,Z2697⟩,⟨Z3670,(R Z7561 u82 82),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5866,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2706,Z6879,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3864,(R Z7746 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1384,Z5443,Z1384,Z1384⟩,⟨(R Z2241 u99 99),Z6184,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2890,(R Z7022 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u12 Z555 12),Z5003,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1704 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2364 62),Z6452,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3119 u122 122),(R Z7217 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1864,Z5764,Z1864,Z1864⟩,⟨(R u121 Z2547 121),Z6746,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3451,(R Z7436 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z7603,(R u1 Z39 1)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2744 u61 61),Z6898,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4912 u20 20) u84 84),(R Z7769 u99 99),(R u7 Z342 7)⟩,⟨(R u29 Z1458 29),Z5475,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u12 Z2257 12),Z6252,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u57 Z2940 57),Z7064,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5020 u63 63) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1750,Z5691,Z1750,Z1750⟩,⟨Z2402,Z6532,Z2402,Z2402⟩,⟨(R u126 Z3303 126),(R Z7260 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5131 u20 20) u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1900,(R (R Z5787 u63 63) u127 127),Z1900,Z1900⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6785 u80 80),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3503,(R Z7457 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z180,Z3776,(R Z7653 u99 99),Z180⟩,⟨(R Z1231 u84 84),Z5270,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2164,Z6028,Z2164,Z2164⟩,⟨(R u62 Z2787 62),(R (R Z6932 u80 80) u82 82),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4930,Z7793,(R u65 Z428 65)⟩,⟨(R u29 Z1556 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2290 u76 76),(R (R Z6312 u28 28) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7119,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z683,(R (R Z5046 u63 63) u127 127),Z683,Z683⟩,⟨Z1779,Z5711,Z1779,Z1779⟩,⟨Z2449,(R Z6612 u104 104),Z2449,Z2449⟩,⟨Z3339,(R Z7294 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z1023,(R (R Z5148 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1929,Z5817,Z1929,Z1929⟩,⟨Z2644,Z6818,Z2644,Z2644⟩,⟨Z3595,(R (R Z7482 u80 80) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z285,Z3825,(R Z7723 u104 104),Z285⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5297 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2198,Z6100,Z2198,Z2198⟩,⟨Z2855,Z6980,Z2855,Z2855⟩⟩,⟨⟨(R u12 Z500 12),Z4981,(R Z7828 u99 99),(R u12 Z500 12)⟩,⟨Z1641,Z5612,Z1641,Z1641⟩,⟨Z2332,(R Z6380 u82 82),Z2332,Z2332⟩,⟨(R Z3069 u127 127),Z7167,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5068 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z5740,Z1827,Z1827⟩,⟨Z2486,Z6704,Z2486,Z2486⟩,⟨Z3386,(R (R Z7399 u80 80) u82 82),Z3386,Z3386⟩⟩,⟨⟨Z1080,(R (R Z5165 u20 20) u84 84),Z1080,Z1080⟩,⟨(R Z1975 u118 118),(R (R Z5846 u63 63) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2672,Z6853,Z2672,Z2672⟩,⟨Z3641,(R (R Z7522 u28 28) u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3694,(R (R Z7590 u28 28) u99 99),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R (R Z5871 u63 63) u127 127),Z2044,Z2044⟩,⟨(R Z2715 u84 84),(R Z6886 u80 80),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z330 71),Z3874,(R (R Z7751 u28 28) u99 99),(R u71 Z330 71)⟩,⟨Z1389,Z5454,Z1389,Z1389⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨(R Z2904 u64 64),(R Z7038 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z5007,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1724,Z5653,Z1724,Z1724⟩,⟨(R u126 Z2377 126),(R Z6468 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7239,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5118 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5769,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2556,Z6755,Z2556,Z2556⟩,⟨Z3458,(R Z7441 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,Z7621,(R u1 Z44 1)⟩,⟨(R Z1205 u20 20),Z5248,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2761,Z6905,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4916 u20 20) u84 84),Z7774,(R u71 Z363 71)⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R Z5480 u63 63) u127 127),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u12 Z2261 12),(R Z6268 u99 99),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7073 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5030,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨Z2423,(R (R Z6552 u28 28) u104 104),Z2423,Z2423⟩,⟨(R Z3315 u127 127),Z7264,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5135 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1914,Z5797,Z1914,Z1914⟩,⟨Z2619,(R Z6790 u80 80),Z2619,Z2619⟩,⟨Z3519,(R (R Z7463 u80 80) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3784,(R Z7669 u99 99),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1235,(R (R Z5276 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2173,Z6040,Z2173,Z2173⟩,⟨Z2825,(R Z6938 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z440,Z4934,(R (R Z7798 u99 99) u104 104),Z440⟩,⟨(R (R Z1602 u93 93) u127 127),Z5596,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2294 u76 76),(R Z6328 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u57 Z3020 57),(R Z7138 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5053 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1789 u3 3),Z5715,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2453 u127 127),(R Z6632 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3355,(R (R Z7302 u80 80) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z1050,(R (R Z5152 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1937,(R (R Z5822 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2657,Z6838,Z2657,Z2657⟩,⟨Z3610,(R Z7486 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z290,Z3830,(R Z7733 u28 28),Z290⟩,⟨(R Z1364 u28 28),(R (R Z5302 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z2864,(R Z6992 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z535,Z4985,(R Z7844 u104 104),Z535⟩,⟨(R (R Z1655 u80 80) u94 94),Z5618,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2342,(R Z6400 u82 82),Z2342,Z2342⟩,⟨(R (R Z3094 u28 28) u64 64),Z7179,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z5747,Z1831,Z1831⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6716 u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3425,(R (R (R Z7406 u80 80) u82 82) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z1088,(R (R Z5169 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2680,(R Z6858 u104 104),Z2680,Z2680⟩,⟨Z3647,(R (R Z7534 u82 82) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7594 u28 28),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),(R (R Z5190 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z5890,Z2053,Z2053⟩,⟨Z2719,Z6890,Z2719,Z2719⟩⟩,⟨⟨Z334,Z3878,(R Z7755 u28 28),Z334⟩,⟨Z1393,Z5458,Z1393,Z1393⟩,⟨(R u12 Z2249 12),(R Z6216 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2922,Z7049,Z2922,Z2922⟩⟩,⟨⟨(R u29 Z605 29),(R (R Z5011 u63 63) u127 127),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1735,Z5663,Z1735,Z1735⟩,⟨(R u126 Z2386 126),Z6488,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 Z3193 62),(R Z7249 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5122 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R (R Z5773 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2572,Z6760,Z2572,Z2572⟩,⟨Z3473,(R (R Z7445 u28 28) u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7628,(R u65 Z65 65)⟩,⟨Z1212,Z5260,Z1212,Z1212⟩,⟨Z2131,Z5996,Z2131,Z2131⟩,⟨(R Z2769 u118 118),Z6915,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R Z7779 u99 99),(R u1 Z392 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5489,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2271,Z6284,Z2271,Z2271⟩,⟨(R u121 Z2957 121),(R Z7078 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z655,Z5034,Z655,Z655⟩,⟨Z1758,(R (R Z5701 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2428,Z6572,Z2428,Z2428⟩,⟨Z3320,(R (R Z7273 u99 99) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z954,(R (R Z5139 u20 20) u84 84),Z954,Z954⟩,⟨(R Z1921 u69 69),(R (R Z5801 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2626,(R Z6797 u82 82),Z2626,Z2626⟩,⟨Z3547,(R (R (R Z7469 u80 80) u99 99) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z262,Z3801,(R Z7693 u28 28),Z262⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5288,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2183 u122 122),Z6056,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2832,(R Z6950 u82 82),Z2832,Z2832⟩⟩,⟨⟨Z473,Z4955,(R Z7810 u104 104),Z473⟩,⟨Z1606,Z5600,Z1606,Z1606⟩,⟨Z2308,(R Z6340 u80 80),Z2308,Z2308⟩,⟨(R u57 Z3033 57),Z7143,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5060 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R (R Z5724 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2461,(R Z6656 u104 104),Z2461,Z2461⟩,⟨Z3373,Z7323,Z3373,Z3373⟩⟩,⟨⟨(R Z1072 u69 69),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1950,Z5829,Z1950,Z1950⟩,⟨(R Z2663 u99 99),(R (R Z6843 u28 28) u104 104),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3616,(R Z7492 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3840,(R Z7737 u28 28),(R Z294 u69 69)⟩,⟨Z1372,(R (R Z5309 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2222,Z6136,Z2222,Z2222⟩,⟨(R Z2875 u127 127),(R Z6997 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4989,Z7851,(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5631 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨Z3105,(R Z7193 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5092 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1835,(R (R Z5752 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u57 Z2509 57),Z6727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3433,(R (R Z7413 u28 28) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z5173 u20 20) u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z5857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2693,(R (R Z6864 u99 99) u104 104),Z2693,Z2693⟩,⟨Z3661,(R (R Z7548 u82 82) u99 99),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,(R Z7598 u99 99),Z35⟩,⟨(R u71 Z1171 71),Z5210,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z5918,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2735,(R Z6894 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4906 u20 20) u84 84),(R Z7764 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5466,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2253,(R Z6236 u80 80),Z2253,Z2253⟩,⟨(R (R Z2928 u104 104) u118 118),Z7059,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R u29 Z618 29),Z5015,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1743,Z5673,Z1743,Z1743⟩,⟨(R u126 Z2393 126),(R Z6508 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3202 126),(R Z7255 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5127 u20 20) u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1896 u5 5),(R (R Z5782 u63 63) u127 127),(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2582,Z6777,Z2582,Z2582⟩,⟨Z3495,(R (R Z7449 u28 28) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,Z7641,(R Z87 u82 82)⟩,⟨Z1224,Z5265,Z1224,Z1224⟩,⟨Z2159,(R Z6012 u104 104),Z2159,Z2159⟩,⟨(R u62 Z2780 62),Z6924,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4926,(R Z7789 u104 104),(R u65 Z421 65)⟩,⟨(R u62 Z1516 62),Z5501,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2279,(R Z6300 u80 80),Z2279,Z2279⟩,⟨(R u121 Z2961 121),(R Z7086 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z666,Z5038,Z666,Z666⟩,⟨Z1762,(R (R Z5707 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2434,Z6588,Z2434,Z2434⟩,⟨Z3328,(R Z7285 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5143 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1925,(R (R Z5813 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2634,(R Z6811 u99 99),Z2634,Z2634⟩,⟨Z3579,(R (R Z7474 u80 80) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3818,Z7701,(R Z270 u5 5)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5292,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),(R Z6076 u99 99),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2850 u63 63),Z6962,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4959,(R (R Z7823 u99 99) u104 104),(R u90 Z485 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5607 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2318 u61 61),(R Z6356 u82 82),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z3048 121),(R Z7156 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5064 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R (R Z5731 u63 63) u127 127),Z1823,Z1823⟩,⟨(R Z2477 u64 64),(R Z6680 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3380,Z7367,Z3380,Z3380⟩⟩,⟨⟨Z1076,(R (R Z5160 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1968,(R (R Z5836 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2667,Z6848,Z2667,Z2667⟩,⟨Z3620,(R Z7510 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3860,(R (R Z7741 u28 28) u99 99),(R u7 Z304 7)⟩,⟨Z1377,Z5433,Z1377,Z1377⟩,⟨(R Z2237 u99 99),Z6168,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2881,Z7005,Z2881,Z2881⟩⟩,⟨⟨(R u12 Z548 12),Z4993,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1692 65),Z5635,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2356 62),(R Z6432 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3115,(R Z7204 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5097 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1839,Z5758,Z1839,Z1839⟩,⟨(R u121 Z2538 121),(R Z6733 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3441,(R Z7420 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z1132 7),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R (R Z5861 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2698,Z6870,Z2698,Z2698⟩,⟨Z3671,(R Z7562 u82 82),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7579,(R u1 Z7 1)⟩,⟨(R u7 Z1143 7),(R (R Z5183 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R (R Z5867 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2709,Z6880,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R Z7747 u28 28),(R u71 Z320 71)⟩,⟨Z1386,Z5445,Z1386,Z1386⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨Z2897,(R Z7029 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u12 Z557 12),Z5004,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1706 u99 99),(R (R Z5649 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u62 Z2365 62),(R Z6456 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3120 u122 122),Z7218,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z778,(R (R Z5115 u20 20) u84 84),Z778,Z778⟩,⟨(R (R Z1865 u99 99) u104 104),Z5765,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u121 Z2548 121),(R Z6749 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3452,(R (R Z7437 u80 80) u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7608,(R u1 Z40 1)⟩,⟨Z1191,Z5242,Z1191,Z1191⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2745 u61 61),Z6899,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4913 u20 20) u84 84),(R Z7771 u104 104),(R u7 Z343 7)⟩,⟨(R u29 Z1459 29),Z5476,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u12 Z2258 12),(R Z6256 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u57 Z2941 57),(R (R Z7068 u80 80) u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z647 u69 69),Z5025,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1751,(R (R Z5692 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2403,(R Z6536 u28 28),Z2403,Z2403⟩,⟨(R u126 Z3304 126),Z7261,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z917,(R (R Z5132 u20 20) u84 84),Z917,Z917⟩,⟨Z1902,(R (R Z5788 u63 63) u127 127),Z1902,Z1902⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z6786 u80 80) u99 99),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3505,(R Z7458 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3778,(R Z7655 u104 104),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1232,Z5273,Z1232,Z1232⟩,⟨Z2166,Z6029,Z2166,Z2166⟩,⟨(R u62 Z2789 62),(R Z6933 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4931,Z7794,(R u65 Z430 65)⟩,⟨(R Z1578 u63 63),Z5588,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2291 u76 76),(R Z6313 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z696,Z5047,Z696,Z696⟩,⟨Z1782,Z5712,Z1782,Z1782⟩,⟨(R Z2450 u127 127),Z6616,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3351,(R Z7298 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1032 29),(R (R Z5149 u20 20) u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1931,Z5819,Z1931,Z1931⟩,⟨Z2646,Z6825,Z2646,Z2646⟩,⟨Z3596,(R Z7483 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z287,Z3826,Z7727,Z287⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨Z2200,Z6104,Z2200,Z2200⟩,⟨Z2857,Z6983,Z2857,Z2857⟩⟩,⟨⟨(R u12 Z503 12),Z4982,Z7837,(R u12 Z503 12)⟩,⟨Z1650,Z5614,Z1650,Z1650⟩,⟨Z2334,(R (R Z6384 u82 82) u104 104),Z2334,Z2334⟩,⟨Z3071,Z7168,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5069 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,Z5741,Z1828,Z1828⟩,⟨(R Z2501 u104 104),Z6708,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3388,(R (R Z7400 u80 80) u82 82),Z3388,Z3388⟩⟩,⟨⟨Z1081,(R (R Z5166 u20 20) u84 84),Z1081,Z1081⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5849 u63 63) u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2674,Z6854,Z2674,Z2674⟩,⟨Z3642,(R (R Z7527 u28 28) u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R Z7591 u28 28),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R (R Z5187 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R (R Z5872 u63 63) u127 127),Z2047,Z2047⟩,⟨(R Z2716 u84 84),(R Z6887 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),Z3875,(R (R Z7752 u28 28) u99 99),(R u71 Z331 71)⟩,⟨Z1390,Z5455,Z1390,Z1390⟩,⟨(R u12 Z2246 12),Z6204,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2909,(R Z7043 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5008,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1726,Z5655,Z1726,Z1726⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7244,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5119 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u104 104),Z5770,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3469,(R Z7442 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,Z7622,(R u1 Z45 1)⟩,⟨Z1206,Z5251,Z1206,Z1206⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2764,Z6906,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4917 u20 20) u84 84),Z7775,(R u71 Z366 71)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5483,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u12 Z2262 12),Z6272,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u121 Z2954 121),(R Z7074 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨Z1755,(R (R Z5697 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2425 u63 63),(R Z6556 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3317,(R Z7265 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5136 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1918,Z5798,Z1918,Z1918⟩,⟨Z2620,(R Z6791 u80 80),Z2620,Z2620⟩,⟨Z3524,(R Z7464 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3789,(R Z7678 u104 104),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5278,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2175,(R Z6044 u80 80),Z2175,Z2175⟩,⟨Z2826,(R (R Z6939 u80 80) u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u12 Z444 12),Z4935,(R Z7799 u99 99),(R u12 Z444 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5597 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2295,(R (R Z6329 u80 80) u104 104),Z2295,Z2295⟩,⟨(R u57 Z3021 57),(R Z7140 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5055 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1790 u3 3),(R (R Z5716 u63 63) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2454,(R (R Z6636 u99 99) u104 104),Z2454,Z2454⟩,⟨Z3357,(R Z7303 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z1053,(R (R Z5153 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1945,Z5826,Z1945,Z1945⟩,⟨(R Z2660 u99 99),(R Z6839 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3613,(R Z7487 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z291,Z3833,(R (R Z7734 u28 28) u99 99),Z291⟩,⟨Z1368,Z5303,Z1368,Z1368⟩,⟨Z2212,Z6124,Z2212,Z2212⟩,⟨(R Z2872 u127 127),(R Z6993 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z538,Z4986,(R Z7845 u104 104),Z538⟩,⟨(R (R Z1656 u80 80) u94 94),Z5619,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨(R (R Z3097 u28 28) u64 64),Z7185,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5089 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1832,(R (R Z5749 u63 63) u127 127),Z1832,Z1832⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6717 u82 82),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3427,(R (R Z7407 u80 80) u82 82),Z3427,Z3427⟩⟩,⟨⟨Z1105,(R (R Z5170 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z5854,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2683,Z6859,Z2683,Z2683⟩,⟨Z3649,(R Z7535 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7595 u28 28),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,(R Z5894 u80 80),Z2054,Z2054⟩,⟨Z2723,(R Z6891 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z335 7),Z3879,(R (R Z7759 u28 28) u104 104),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),Z5459,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2250,Z6224,Z2250,Z2250⟩,⟨(R (R Z2925 u104 104) u118 118),Z7051,(R (R Z2925 u104 104) u118 118),(R (R Z2925 u104 104) u118 118)⟩⟩,⟨⟨Z606,Z5012,Z606,Z606⟩,⟨Z1739,Z5665,Z1739,Z1739⟩,⟨(R u126 Z2388 126),Z6492,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7250 u28 28) u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5123 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5777,Z1885,Z1885⟩,⟨Z2576,Z6762,Z2576,Z2576⟩,⟨Z3488,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7629,(R u65 Z66 65)⟩,⟨Z1217,Z5261,Z1217,Z1217⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨(R Z2770 u118 118),(R Z6918 u82 82),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),Z4922,(R Z7780 u99 99),(R u1 Z398 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5493 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2273,Z6288,Z2273,Z2273⟩,⟨(R u121 Z2958 121),(R Z7080 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z657,(R (R Z5035 u63 63) u127 127),Z657,Z657⟩,⟨Z1759,(R (R Z5704 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2429,(R Z6576 u99 99),Z2429,Z2429⟩,⟨Z3321,(R Z7274 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z958,(R (R Z5140 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1922 u69 69),(R (R Z5806 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2630,(R Z6802 u82 82),Z2630,Z2630⟩,⟨Z3550,(R (R Z7470 u80 80) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z267,Z3803,Z7697,Z267⟩,⟨(R u121 Z1276 121),Z5289,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u122 122),Z6060,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2838,(R Z6955 u82 82),Z2838,Z2838⟩⟩,⟨⟨(R u90 Z476 90),Z4956,Z7813,(R u90 Z476 90)⟩,⟨Z1609,Z5601,Z1609,Z1609⟩,⟨Z2310,(R Z6344 u80 80),Z2310,Z2310⟩,⟨(R u57 Z3034 57),Z7144,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5061 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z5725,Z1820,Z1820⟩,⟨Z2463,Z6664,Z2463,Z2463⟩,⟨Z3375,(R Z7353 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R (R Z5157 u20 20) u84 84),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z1955,(R (R Z5831 u63 63) u127 127),Z1955,Z1955⟩,⟨(R Z2664 u99 99),(R Z6844 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3617,(R Z7501 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3854,(R Z7738 u28 28),(R Z295 u69 69)⟩,⟨Z1373,(R (R Z5311 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2225,(R Z6144 u99 99),Z2225,Z2225⟩,⟨(R Z2876 u127 127),Z7001,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4990 u63 63) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u1 Z1666 1),Z5632,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2348,Z6420,Z2348,Z2348⟩,⟨Z3106,(R Z7198 u80 80),Z3106,Z3106⟩⟩,⟨⟨Z762,(R (R Z5093 u20 20) u84 84),Z762,Z762⟩,⟨Z1836,Z5754,Z1836,Z1836⟩,⟨(R u57 Z2512 57),Z6729,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3434,(R Z7415 u80 80),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5174 u20 20) u84 84),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z5858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,(R Z6865 u99 99),Z2694,Z2694⟩,⟨Z3663,(R (R Z7557 u82 82) u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7600 u104 104),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),Z5215,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5930,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2738,Z6895,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4909 u20 20) u84 84),(R Z7765 u28 28),(R u7 Z339 7)⟩,⟨(R u29 Z1449 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨Z2254,(R Z6240 u82 82),Z2254,Z2254⟩,⟨(R (R Z2930 u104 104) u118 118),Z7060,(R (R Z2930 u104 104) u118 118),(R (R Z2930 u104 104) u118 118)⟩⟩,⟨⟨(R Z621 u5 5),Z5016,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1744,Z5678,Z1744,Z1744⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R Z7256 u28 28),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5128 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1897 u5 5),Z5783,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2589,(R (R Z6779 u80 80) u82 82),Z2589,Z2589⟩,⟨Z3498,(R (R Z7451 u28 28) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7643 u28 28),Z141⟩,⟨Z1228,Z5266,Z1228,Z1228⟩,⟨Z2160,Z6016,Z2160,Z2160⟩,⟨(R u62 Z2781 62),(R Z6925 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4927,(R Z7790 u104 104),(R u65 Z422 65)⟩,⟨(R u62 Z1520 62),(R (R Z5502 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2280,(R Z6304 u80 80),Z2280,Z2280⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z675,Z5039,Z675,Z675⟩,⟨Z1763,Z5708,Z1763,Z1763⟩,⟨Z2438,Z6592,Z2438,Z2438⟩,⟨Z3333,Z7288,Z3333,Z3333⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5145 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1926,Z5814,Z1926,Z1926⟩,⟨Z2635,(R Z6813 u104 104),Z2635,Z2635⟩,⟨Z3589,(R (R Z7479 u80 80) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3821,Z7703,(R Z271 u5 5)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5293,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R Z2851 u63 63),Z6969,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u90 Z486 90),Z4960,(R (R Z7824 u99 99) u104 104),(R u90 Z486 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5608,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),(R Z6360 u82 82),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z3058 121),(R Z7158 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5065 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,Z5734,Z1824,Z1824⟩,⟨(R Z2479 u64 64),(R Z6684 u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3382,Z7368,Z3382,Z3382⟩⟩,⟨⟨Z1077,(R (R Z5162 u20 20) u84 84),Z1077,Z1077⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5837 u63 63) u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2668,(R Z6849 u99 99),Z2668,Z2668⟩,⟨Z3632,(R Z7513 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3861,(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨Z2238,Z6172,Z2238,Z2238⟩,⟨Z2884,Z7006,Z2884,Z2884⟩⟩,⟨⟨(R u12 Z550 12),Z4998,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2358 62),Z6440,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3116,(R Z7206 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z773,(R (R Z5098 u20 20) u84 84),Z773,Z773⟩,⟨Z1858,Z5759,Z1858,Z1858⟩,⟨(R u121 Z2541 121),(R Z6738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3443,(R Z7421 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z1135 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2700,(R Z6874 u104 104),Z2700,Z2700⟩,⟨Z3672,(R Z7563 u82 82),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z1145 7),(R (R Z5184 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R (R Z5868 u63 63) u127 127),Z2041,Z2041⟩,⟨Z2713,Z6884,Z2713,Z2713⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u71 Z321 71)⟩,⟨Z1387,Z5447,Z1387,Z1387⟩,⟨Z2243,Z6192,Z2243,Z2243⟩,⟨(R Z2899 u64 64),Z7031,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z5005,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1712,(R (R Z5651 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u62 Z2367 62),Z6460,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3121 u122 122),Z7227,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z782,(R (R Z5116 u20 20) u84 84),Z782,Z782⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5767 u63 63) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2550 121),Z6753,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3454,(R (R Z7439 u80 80) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7612 u99 99),(R u1 Z41 1)⟩,⟨Z1197,Z5245,Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R Z5972 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2757,Z6900,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4914 u20 20) u84 84),Z7772,(R u7 Z344 7)⟩,⟨(R u29 Z1461 29),Z5478,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2259,Z6260,Z2259,Z2259⟩,⟨(R u57 Z2945 57),(R Z7069 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z5028 u63 63) u127 127),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨Z2405,(R (R Z6544 u28 28) u99 99),Z2405,Z2405⟩,⟨(R u126 Z3305 126),Z7262,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z932,(R (R Z5133 u20 20) u84 84),Z932,Z932⟩,⟨Z1903,(R (R Z5795 u63 63) u127 127),Z1903,Z1903⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z6788 u80 80) u104 104),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨Z3506,(R Z7459 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3780,Z7656,(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1233 u84 84),Z5274,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2169,Z6032,Z2169,Z2169⟩,⟨(R u62 Z2790 62),(R (R Z6936 u28 28) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4932,Z7795,(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),Z5589,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2292 u76 76),(R Z6316 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5049,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1787 u3 3),Z5713,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2451 u127 127),Z6620,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3352,(R Z7299 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1038 29),(R (R Z5150 u20 20) u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1933,Z5820,Z1933,Z1933⟩,⟨Z2648,Z6830,Z2648,Z2648⟩,⟨Z3606,(R Z7484 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z288,Z3827,Z7728,Z288⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨Z2206,Z6108,Z2206,Z2206⟩,⟨Z2858,Z6988,Z2858,Z2858⟩⟩,⟨⟨(R Z519 u3 3),Z4983,Z7842,(R Z519 u3 3)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5615,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2336,(R Z6392 u82 82),Z2336,Z2336⟩,⟨(R Z3092 u64 64),(R Z7173 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5070 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,(R (R Z5742 u63 63) u127 127),Z1829,Z1829⟩,⟨(R (R Z2502 u80 80) u104 104),Z6713,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3390,(R (R Z7403 u80 80) u82 82),Z3390,Z3390⟩⟩,⟨⟨Z1082,(R (R Z5167 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨Z2677,Z6855,Z2677,Z2677⟩,⟨Z3644,(R Z7531 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R (R Z7592 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),(R (R Z5188 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2051,Z5874,Z2051,Z2051⟩,⟨(R Z2717 u84 84),Z6888,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),Z3876,(R (R Z7753 u28 28) u99 99),(R u71 Z332 71)⟩,⟨Z1391,Z5456,Z1391,Z1391⟩,⟨Z2247,(R Z6208 u99 99),Z2247,Z2247⟩,⟨Z2911,Z7044,Z2911,Z2911⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5009,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1729,Z5656,Z1729,Z1729⟩,⟨(R u126 Z2382 126),(R Z6476 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u62 Z3191 62),Z7246,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5120 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5771,Z1871,Z1871⟩,⟨Z2563,(R Z6757 u99 99),Z2563,Z2563⟩,⟨Z3470,(R Z7443 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R Z7623 u104 104),(R u65 Z62 65)⟩,⟨(R Z1207 u20 20),(R (R Z5257 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),Z5988,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2766 u118 118),Z6908,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4918 u20 20) u84 84),(R (R Z7777 u99 99) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5487 u63 63) u127 127),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2269,(R Z6276 u104 104),Z2269,Z2269⟩,⟨(R u121 Z2955 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,Z5032,Z653,Z653⟩,⟨Z1756,Z5699,Z1756,Z1756⟩,⟨(R Z2426 u63 63),(R Z6560 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3318,(R Z7267 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1919 u69 69),Z5799,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2623,(R Z6794 u82 82),Z2623,Z2623⟩,⟨Z3545,(R Z7465 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3795,Z7683,(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5283,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2177,(R Z6048 u82 82),Z2177,Z2177⟩,⟨Z2828,(R (R Z6941 u80 80) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4936 u63 63) u127 127),(R Z7801 u99 99),(R u12 Z453 12)⟩,⟨(R Z1604 u127 127),Z5598,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2299,(R (R Z6332 u80 80) u104 104),Z2299,Z2299⟩,⟨(R u57 Z3022 57),Z7141,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5056 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1791 u3 3),Z5718,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2456,(R Z6644 u99 99),Z2456,Z2456⟩,⟨Z3359,(R Z7306 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z1056,(R (R Z5154 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1948,(R (R Z5827 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2661,(R Z6840 u28 28),Z2661,Z2661⟩,⟨Z3614,(R Z7488 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z292,Z3835,(R Z7735 u28 28),Z292⟩,⟨Z1369,(R (R Z5306 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2216,Z6128,Z2216,Z2216⟩,⟨(R Z2873 u127 127),(R Z6995 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4987,Z7849,(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5624 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3102,(R Z7189 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5090 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z5750,Z1833,Z1833⟩,⟨(R (R Z2506 u80 80) u104 104),Z6719,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3428,(R (R Z7408 u80 80) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2689 u20 20),Z6861,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3651,(R Z7536 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R Z7596 u28 28),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z5906,Z2055,Z2055⟩,⟨Z2729,Z6892,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R (R Z7761 u28 28) u104 104),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),(R (R Z5463 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2251 12),Z6228,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2926 u118 118),(R Z7054 u82 82),(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨(R u29 Z609 29),Z5013,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1740,Z5670,Z1740,Z1740⟩,⟨(R u126 Z2390 126),(R Z6496 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3195 126),(R (R Z7252 u28 28) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5125 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u5 5),(R (R Z5778 u63 63) u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2579,(R Z6764 u80 80),Z2579,Z2579⟩,⟨Z3489,(R (R Z7447 u28 28) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7634,(R u65 Z68 65)⟩,⟨Z1222,Z5262,Z1222,Z1222⟩,⟨Z2151,(R Z6004 u99 99),Z2151,Z2151⟩,⟨(R u62 Z2774 62),Z6919,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4924,(R Z7787 u104 104),(R u65 Z415 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5498 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2274,Z6292,Z2274,Z2274⟩,⟨(R u121 Z2959 121),(R Z7083 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z660,Z5036,Z660,Z660⟩,⟨Z1760,Z5705,Z1760,Z1760⟩,⟨Z2431,Z6580,Z2431,Z2431⟩,⟨Z3322,(R Z7276 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z961,(R (R Z5141 u20 20) u84 84),Z961,Z961⟩,⟨(R Z1923 u69 69),Z5809,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2631,(R Z6804 u82 82),Z2631,Z2631⟩,⟨Z3551,(R (R Z7471 u80 80) u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3805,(R Z7698 u99 99),(R Z268 u5 5)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u122 122),(R Z6064 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2848,(R Z6957 u82 82),Z2848,Z2848⟩⟩,⟨⟨(R u90 Z483 90),Z4957,(R Z7821 u99 99),(R u90 Z483 90)⟩,⟨Z1614,Z5602,Z1614,Z1614⟩,⟨Z2313,(R Z6348 u80 80),Z2313,Z2313⟩,⟨(R u121 Z3046 121),Z7148,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5062 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,Z5726,Z1821,Z1821⟩,⟨Z2472,Z6668,Z2472,Z2472⟩,⟨Z3376,(R Z7358 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5158 u20 20) u84 84),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z1957,Z5832,Z1957,Z1957⟩,⟨(R Z2665 u99 99),(R Z6846 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3618,(R Z7503 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3858,(R Z7739 u28 28),(R Z296 u69 69)⟩,⟨Z1375,(R (R Z5312 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2234,Z6148,Z2234,Z2234⟩,⟨(R Z2877 u127 127),(R Z7002 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z545 u67 67),Z4991,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u1 Z1672 1),Z5633,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2351 62),(R Z6424 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3107,(R Z7200 u80 80),Z3107,Z3107⟩⟩,⟨⟨Z768,(R (R Z5095 u20 20) u84 84),Z768,Z768⟩,⟨Z1837,Z5755,Z1837,Z1837⟩,⟨(R u57 Z2518 57),Z6731,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3437,(R (R Z7416 u80 80) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5175 u20 20) u84 84),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R (R Z5859 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2695,(R Z6867 u99 99),Z2695,Z2695⟩,⟨Z3665,(R (R Z7559 u82 82) u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,Z7601,(R u1 Z37 1)⟩,⟨(R u71 Z1174 71),Z5220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z5956,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2740 u61 61),(R Z6896 u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4910 u20 20) u84 84),(R Z7767 u28 28),(R u7 Z340 7)⟩,⟨(R u29 Z1450 29),Z5473,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u12 Z2255 12),Z6244,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u57 Z2933 57),(R Z7061 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z632,Z5017,Z632,Z632⟩,⟨Z1746,(R (R Z5679 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2396,(R Z6516 u104 104),Z2396,Z2396⟩,⟨(R u126 Z3301 126),Z7257,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5129 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1898,(R (R Z5785 u63 63) u127 127),Z1898,Z1898⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z6783 u28 28) u80 80),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3500,(R (R Z7452 u28 28) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3764,(R Z7648 u28 28),(R u12 Z156 12)⟩,⟨(R Z1229 u84 84),(R (R Z5267 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2161,Z6020,Z2161,Z2161⟩,⟨(R u62 Z2783 62),(R Z6927 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4928,Z7791,(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5505 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2282,(R Z6305 u80 80),Z2282,Z2282⟩,⟨(R u121 Z2963 121),Z7098,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z676,Z5040,Z676,Z676⟩,⟨Z1764,Z5709,Z1764,Z1764⟩,⟨Z2440,Z6596,Z2440,Z2440⟩,⟨Z3335,Z7289,Z3335,Z3335⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5146 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1927,(R (R Z5815 u63 63) u127 127),Z1927,Z1927⟩,⟨Z2640,Z6814,Z2640,Z2640⟩,⟨Z3591,(R (R Z7480 u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3823,(R Z7714 u99 99),(R Z272 u5 5)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5295,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2194,(R Z6084 u104 104),Z2194,Z2194⟩,⟨Z2852,Z6973,Z2852,Z2852⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4965 u63 63) u127 127),(R (R Z7825 u99 99) u104 104),(R Z488 u76 76)⟩,⟨Z1637,Z5610,Z1637,Z1637⟩,⟨(R Z2320 u61 61),(R Z6368 u82 82),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z3059 121),(R Z7163 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5066 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z5737 u63 63) u127 127),Z1825,Z1825⟩,⟨(R Z2480 u64 64),(R Z6688 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3384,(R Z7383 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z1078,(R (R Z5163 u20 20) u84 84),Z1078,Z1078⟩,⟨(R (R Z1973 u104 104) u118 118),Z5840,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2669,(R Z6851 u104 104),Z2669,Z2669⟩,⟨Z3633,(R Z7518 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3862,(R (R Z7743 u28 28) u104 104),(R u7 Z315 7)⟩,⟨Z1379,Z5436,Z1379,Z1379⟩,⟨(R Z2239 u99 99),(R Z6176 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2885,Z7007,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5001 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1695 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2360 62),Z6444,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3117,(R Z7211 u82 82),Z3117,Z3117⟩⟩,⟨⟨Z774,(R (R Z5099 u20 20) u84 84),Z774,Z774⟩,⟨Z1859,(R (R Z5760 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u121 Z2542 121),Z6739,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3446,(R Z7425 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z1137 7),(R (R Z5180 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5863,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2703,(R Z6876 u104 104),Z2703,Z2703⟩,⟨Z3674,(R Z7566 u82 82),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41815 ok41815)
