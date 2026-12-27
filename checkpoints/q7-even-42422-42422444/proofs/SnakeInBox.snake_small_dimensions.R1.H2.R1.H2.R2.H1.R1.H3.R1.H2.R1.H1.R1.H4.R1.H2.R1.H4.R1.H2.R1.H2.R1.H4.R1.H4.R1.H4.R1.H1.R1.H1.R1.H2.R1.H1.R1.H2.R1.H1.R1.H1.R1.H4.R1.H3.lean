import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 475147) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 864776894657511452) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 1117018059967332406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 8781316788803793485836) (lf 974965) (lf 974965))) (node (node (lf 42334217805837) (lf 1008911876090232843) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 11543167020) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 7822338331533634011208) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 1116978477548142616) (lf 1812127763) (lf 1812127763)) (node (lf 1441187619047702576) (lf 136353133035596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034775) (lf 963886876006727764) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 999900282681540634) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489084564) (lf 1117002666804314136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117661570236610) (lf 981879284283686956) (lf 117661570236610) (lf 117661570236610)) (node (lf 16040911015) (lf 6272523563778688778248) (lf 16040911015) (lf 16040911015)) (node (lf 3408241) (lf 909831590682116158) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13020250244) (lf 1138794) (lf 13020250244) (lf 13020250244)) (node (lf 95669055742090) (lf 7379562406379015110684) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040730831) (lf 109958679560250) (lf 16040730831) (lf 16040730831)) (node (lf 974903) (lf 7453178237092054122508) (lf 974903) (lf 974903))) (node (node (lf 7527046286980976582794) (lf 112157702848523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 13690830902) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510256153) (lf 963880278936961096) (lf 6510256153) (lf 6510256153)) (node (lf 3211543) (lf 5903651740395191353366) (lf 3211543) (lf 3211543))) (node (node (lf 84023517438318590189256710) (lf 94561624227864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1153027620231053472) (lf 126458467762266) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1008928926708908190) (lf 1117009263874359380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 936849888300892192) (lf 3162443) (lf 3162443))) (node (node (lf 10805829783) (lf 981902372551442456) (lf 10805829783) (lf 10805829783)) (node (lf 14027399365) (lf 918839882200645686) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 5903651732698609958920) (lf 128108608659657) (lf 128108608659657)) (node (lf 3219847) (lf 7674728344649111994430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 981879282806915083) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 8043699236229295472668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298487312) (lf 123152819290170) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105581) (lf 7453250294686092181516) (lf 2105581) (lf 2105581))) (node (node (lf 1695889) (lf 119856096477274) (lf 1695889) (lf 1695889)) (node (lf 1414164371881812010) (lf 15435874362) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 12765570287955625001034) (lf 1117002666804641864) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244321) (lf 936849887629803542) (lf 3244321) (lf 3244321))) (node (node (lf 1677893641) (lf 116553870131224) (lf 1677893641) (lf 1677893641)) (node (lf 97926681115943860034904068) (lf 917610) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025113761) (lf 9150593986731289870426) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 7010555471708161441828) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293657) (lf 1117018059967332376) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 109958679560246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 7010555456314998652936) (lf 7315742765) (lf 7315742765)) (lf 85771235328024))) (node (node (node (lf 109960827576452) (lf 123154631229494) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 8265123215508996046876) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 918839884214009920) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 136348770959466) (lf 3288604689) (lf 3288604689)) (node (lf 4362592311) (lf 116561655005256) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 9150566957436944203852) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 6272631660065350516762) (lf 3375405) (lf 3375405))) (node (node (lf 33537319477275) (lf 954868679756480536) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412670172896167502018) (lf 900814490588217388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076773038304280612) (lf 1117019159479058534) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375461) (lf 8560081977201117233194) (lf 3375461) (lf 3375461))) (node (node (lf 1008911880453079184) (lf 10469851164) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939109294114897932) (lf 981902372551442486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960527) (lf 7674755336560062316552) (lf 7449960527) (lf 7449960527)) (lf 9329000472)))) (node (node (node (node (lf 548869) (lf 13422911560) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 963856087936057372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 918839882200645690) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931))) (node (node (lf 81000834017453136398098442) (lf 918844280247222279) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8781505959783715651750) (lf 112161729380396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510272597) (lf 918844282260521032) (lf 6510272597) (lf 6510272597)) (node (lf 3162383) (lf 828755799856988180) (lf 3162383) (lf 3162383))) (node (node (lf 83418980732527781374738436) (lf 12885426200) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691389105) (lf 125358553464916) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087639) (lf 981901274516242516) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 828753601639006240) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 1008918473160097816) (lf 1302559) (lf 1302559)) (node (lf 126458200178882) (lf 1026915280154820652) (lf 126458200178882) (lf 126458200178882)) (node (lf 66527500755045) (lf 7674476113383164837896) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539313) (lf 1071961177267748926) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483101701) (lf 16643981319) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 864776897476165660) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 112157300195386) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 1008922871206674443) (lf 385041) (lf 385041)) (node (lf 1515685) (lf 15301640246) (lf 1515685) (lf 1515685)) (node (lf 8120967241) (lf 9150566955237920948296) (lf 8120967241) (lf 8120967241)) (node (lf 3326231) (lf 828750302432985110) (lf 3326231) (lf 3326231))) (node (node (lf 14362591383) (lf 963864884028997656) (lf 14362591383) (lf 14362591383)) (node (lf 1614019) (lf 125359358771296) (lf 1614019) (lf 1614019)) (node (lf 6510338141) (lf 9150566962934502342742) (lf 6510338141) (lf 6510338141)) (node (lf 3342667) (lf 7453340377673756033056) (lf 3342667) (lf 3342667))) (node (node (lf 12819095707) (lf 117654858416152) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 1008911876090232886) (lf 14027399305) (lf 14027399305)) (node (lf 128108541542600) (lf 6493974564656153624584) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441021) (lf 8781587032269226901566) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221798021) (lf 94567328989228) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 918820093407363100) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 7517061178) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986864191) (lf 7453277316283856453644) (lf 7986864191) (lf 7986864191))) (node (node (lf 1433759) (lf 123152416636939) (lf 1433759) (lf 1433759)) (node (lf 1414164371814563866) (lf 109964048269376) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245001371) (lf 8412670172889455689804) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 8560145016600784257046) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 125351036895256) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 864785690750533676) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 119854284488794) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342681) (lf 828755801064947750) (lf 3342681) (lf 3342681))) (node (node (lf 87046201075363972919787536) (lf 136347495825432) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8043708269824413548682) (lf 1008918473160097846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 936849886690279432) (lf 7315693645) (lf 7315693645)) (lf 94567328481304))) (node (node (node (lf 109960827576452) (lf 112155286781963) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 9150566931048665137180) (lf 3154468903) (lf 3154468903)) (node (lf 6241820755) (lf 954868681233039424) (lf 6241820755) (lf 6241820755)) (node (lf 3449251) (lf 5903651739295679725588) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 85765531074584) (lf 10805715085) (lf 10805715085)) (node (lf 4228341815) (lf 125357748158536) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 9150593979034708475980) (lf 6241755165) (lf 6241755165)) (node (lf 3244337) (lf 6494019610548032061466) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 1026926274868150296) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 8265060173910305767468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 101165808132128) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424615) (lf 8191210146121038413866) (lf 3424615) (lf 3424615))) (node (node (lf 2886000675) (lf 774704901707366428) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 117655261069366) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 5903624713299868942348) (lf 131407076245678) (lf 131407076245678)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 14362435670) (lf 548875) (lf 548875)) (node (lf 15436464295) (lf 85769423601692) (lf 15436464295) (lf 15436464295)) (node (lf 6376005711) (lf 1026926274868150330) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 7674521151578461880332) (lf 958565) (lf 958565))) (node (node (lf 112711552868493) (lf 109960491778120) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 125355869110316) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272585) (lf 8265096218100487585864) (lf 6510272585) (lf 6510272585)) (node (lf 3293455) (lf 7453340371076686266388) (lf 3293455) (lf 3293455))) (node (node (lf 14295408773) (lf 14362001432) (lf 14295408773) (lf 14295408773)) (node (lf 141300197744801) (lf 136353669906516) (lf 141300197744801) (lf 141300197744801)) (node (lf 105784551419033653416149022) (lf 1008922872280514644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506497) (lf 828759099197227040) (lf 3506497) (lf 3506497))) (node (node (lf 6375612447) (lf 1117004865827602456) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 1116987273641803820) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 828743704423596040) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 1044942878038360132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 94567328563244) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 7896107269240841109532) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412365) (lf 1008922871206674490) (lf 53331750412365) (lf 53331750412365)) (node (lf 17181909176) (lf 7674566187574735667212) (lf 17181909176) (lf 17181909176))) (node (node (lf 647179) (lf 116555749425163) (lf 647179) (lf 647179)) (node (lf 12349374612) (lf 16643981366) (lf 12349374612) (lf 12349374612)) (node (lf 12691792315561036808216) (lf 1026930673317609544) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3277083) (lf 6493992586751244533782) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768341) (lf 1035922479140667416) (lf 18143619768341) (lf 18143619768341)) (node (lf 42336097181763) (lf 136354475212896) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338081) (lf 1026938370301657174) (lf 6510338081) (lf 6510338081)) (node (lf 3178833) (lf 8560172043696106668064) (lf 3178833) (lf 3178833))) (node (node (lf 14966841503) (lf 119853881704472) (lf 14966841503) (lf 14966841503)) (node (lf 128106595131529) (lf 1116998268757737526) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355938164705535475786) (lf 6272631650169745866760) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359103) (lf 8191291228506517274698) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 9328607286) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 8412670146501176623132) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 8265042170506912530496) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640521278) (lf 909828289194442764) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187857) (lf 1117015862219309152) (lf 1187857) (lf 1187857)) (node (lf 4362575917) (lf 119859653066816) (lf 4362575917) (lf 4362575917)) (node (lf 120960977551514) (lf 8265105227498765598796) (lf 120960977551514) (lf 120960977551514)) (node (lf 3260711) (lf 8560172038198548529174) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 105557411708952) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840344261) (lf 7379562415175108132908) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564843680) (lf 123152819372128) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490139) (lf 882806693175001126) (lf 3490139) (lf 3490139))) (node (node (lf 106113677893777) (lf 105563585773596) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679437) (lf 963886874261880886) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 7674701293364533772296) (lf 15906676909) (lf 15906676909)) (lf 105557411430407))) (node (node (node (lf 352267) (lf 7114014731) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 5704818709) (lf 8265123235300205346880) (lf 5704818709) (lf 5704818709)) (node (lf 3178761) (lf 7010456383720266088468) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 918820090991050776) (lf 11879456905) (lf 11879456905)) (node (lf 105565935485086) (lf 136352864600136) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853149) (lf 1035940071998275660) (lf 14832853149) (lf 14832853149)) (node (lf 3359031) (lf 7453250302382673575962) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663780156267462668) (lf 918844280247222296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503794371) (lf 9150503889449974857772) (lf 15503794371) (lf 15503794371)) (node (lf 129757741613220) (lf 855780694075883568) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391851) (lf 855785096081817648) (lf 3391851) (lf 3391851))) (node (node (lf 1315106069256880132) (lf 7822194192156302082076) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871693) (lf 119854284357686) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946225) (lf 6493920523659648335884) (lf 62129856946225) (lf 62129856946225)) (lf 918820095219302428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 954848888547131420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 963880277192015930) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 6493947545257412608012) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552966797) (lf 1026932874555457612) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 136350985551916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839069209) (lf 9150539933640156676168) (lf 5839069209) (lf 5839069209)) (node (lf 3227925) (lf 8781505944386189901844) (lf 3227925) (lf 3227925))) (node (node (lf 47832447000599) (lf 15435874328) (lf 47832447000599) (lf 47832447000599)) (node (lf 141300197630113) (lf 14362214486) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162911) (lf 9150611997831264501844) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195205) (lf 8781442900588476366880) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 1026937269984591896) (lf 4228112407) (lf 4228112407)) (node (lf 7047094345) (lf 117653516009526) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 828744803935240200) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 1044949475108126800) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 900814492802809900) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 900805694495195164) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 1117009263874179130) (lf 62128917192781) (lf 62128917192781)) (node (lf 893021) (lf 7453232280287582666764) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 1008926172627337306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 14227767354) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1035937872975020104) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 828755799991205910) (lf 3490077) (lf 3490077))) (node (node (lf 2214797335) (lf 3892756504) (lf 2214797335) (lf 2214797335)) (node (lf 55531042086981) (lf 136354743648356) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 1117010363386036310) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293521) (lf 8781695102167609573408) (lf 3293521) (lf 3293521))) (node (node (lf 35736342732825) (lf 123152819290136) (lf 35736342732825) (lf 35736342732825)) (node (lf 50033081294923) (lf 981894675969933366) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 7231871349203642138632) (lf 1941613) (lf 1941613)) (lf 3473791))) (node (node (node (lf 9740205138888510980100) (lf 117657073008694) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 8265105201110486532124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 941365585509941392) (lf 9150485886046581620800) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248821441) (lf 7674755338759085572108) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 126453166194790) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244535) (lf 12885770304) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 8265123241897275113548) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 6272613645666841002010) (lf 3195179) (lf 3195179))) (node (node (lf 119857371897994) (lf 7114014744) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377247941) (lf 7527172396562072010796) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163))) (node (node (lf 864779649745649808) (lf 119857237147676) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 51132727140421) (lf 1035944469373550646) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856929895) (lf 7453367386077380771848) (lf 62129856929895) (lf 62129856929895)) (lf 123154631229464))) (node (node (node (lf 1400971) (lf 918839882200645643) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1035913683316555804) (lf 12819243183) (lf 12819243183)) (node (lf 14765695124) (lf 1008911876761583680) (lf 14765695124) (lf 14765695124)) (node (lf 3293449) (lf 828750302298767380) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 1008892084880637976) (lf 14027202705) (lf 14027202705)) (node (lf 105565935485086) (lf 125358016593996) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832804045) (lf 1117004865827897420) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 855785094605422618) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 1008916274136809496) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430101699) (lf 9150539918246993887276) (lf 14430101699) (lf 14430101699)) (node (lf 108203214782563847118798886) (lf 5460866824533992112136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3285391) (lf 7453340386469849055280) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565637) (lf 774704904928591900) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301325) (lf 123152416636982) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 7453151215494289850380) (lf 62129454063665) (lf 62129454063665)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 90117) (lf 1138746) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 900805692213346332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8117504253868195217548) (lf 126450951569462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 5682272791614206427148) (lf 958563) (lf 958563))) (node (node (lf 80999653353768227677749252) (lf 1026926277485690944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 11543199788) (lf 12819226791) (lf 12819226791)) (node (lf 6376054807) (lf 7896125307828606435400) (lf 6376054807) (lf 6376054807)) (node (lf 3260685) (lf 7010501419716539875348) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 11543085080) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702560) (lf 117661971955796) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510338139) (lf 9150548947436481200212) (lf 6510338139) (lf 6510338139)) (node (lf 3522875) (lf 7453340374375221149722) (lf 3522875) (lf 3522875))) (node (node (lf 990879889489084556) (lf 954875276826345496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 126457663258818) (lf 8412724198492798189612) (lf 126457663258818) (lf 126457663258818)) (node (lf 130857454854310) (lf 6493884492663606050824) (lf 130857454854310) (lf 130857454854310)) (node (lf 3441009) (lf 936853188446388286) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1089541) (lf 917511) (lf 1089541) (lf 1089541)) (node (lf 95669055742090) (lf 7527136358968959959068) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695947) (lf 1117002666804314170) (lf 1695947) (lf 1695947)) (node (lf 7986798679) (lf 7674539165976971395084) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 112159515082828) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 14227767350) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120868937) (lf 9150548940839411433544) (lf 8120868937) (lf 8120868937)) (node (lf 3227927) (lf 6272586621870053474326) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279848181766) (lf 900814488306286616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1153027619828400288) (lf 14630600794) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1008928926440472734) (lf 1117009263874408532) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195211) (lf 999900283084193824) (lf 3195211) (lf 3195211))) (node (node (lf 12819112095) (lf 1008923970718318616) (lf 12819112095) (lf 12819112095)) (node (lf 15638012101) (lf 954868679756480566) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 6272586614173472079880) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375485) (lf 8560172060188781084734) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 8265060165114212745244) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 1117015860944044090) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105565) (lf 8191120057635816423436) (lf 2105565) (lf 2105565))) (node (node (lf 1302667) (lf 1117012563684425818) (lf 1302667) (lf 1302667)) (node (lf 1414164371881811994) (lf 868410) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 12765570287955625000986) (lf 7896161338824648720460) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277089) (lf 1071957876451164182) (lf 3277089) (lf 3277089))) (node (node (lf 2214797321) (lf 117653515976728) (lf 2214797321) (lf 2214797321)) (node (lf 112713432342723) (lf 16643981418) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490593) (lf 8486529214475047567450) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211609) (lf 8560081973902582349860) (lf 3211609) (lf 3211609))) (node (node (lf 87045020344130017658339344) (lf 126450951569432) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385855918090) (lf 1117002666804314166) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194661) (lf 7231916385199915925512) (lf 7584194661) (lf 7584194661)) (lf 196619))) (node (node (node (lf 109960827576452) (lf 9329000502) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719399) (lf 8412697168098940895260) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7896161332227578953792) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 136348770959472) (lf 5436088337) (lf 5436088337)) (node (lf 4362592287) (lf 117661166649416) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 8412724216084984234060) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 6493992588950267789338) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521691) (lf 963875879145439256) (lf 51129505521691) (lf 51129505521691)) (node (lf 7822338331541218279556) (lf 900814490990870572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 136347495825514) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391845) (lf 909828291207708714) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880453062800) (lf 10469900316) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912724082885) (lf 1008923970718318646) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 8560226073697495678984) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 7516389387)))) (node (node (node (node (lf 155655) (lf 13691347020) (lf 155655) (lf 155655)) (node (lf 1425575) (lf 1008892084880850972) (lf 1425575) (lf 1425575)) (node (lf 8707854109071898083468) (lf 954868679756480570) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 7010438364923710062604) (lf 811091) (lf 811091))) (node (node (lf 95117487743109) (lf 954873077803057159) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 5839167561) (lf 9150503904843137646664) (lf 5839167561) (lf 5839167561)) (node (lf 3211535) (lf 7453250299084138692628) (lf 3211535) (lf 3211535))) (node (node (lf 10182981044251920580612) (lf 13422362648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691389089) (lf 126458065109076) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376087631) (lf 9150566961834990714964) (lf 6376087631) (lf 6376087631)) (node (lf 3408193) (lf 7674593220167616217120) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 1026932871938015256) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1026915280557473836) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 5534689829625983565832) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359091) (lf 909834889216999492) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 16643981323) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 9150449837458353291292) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 112157702848570) (lf 1958095) (lf 1958095)) (node (lf 1693419988264583272) (lf 828750301761896460) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647185) (lf 1008922874092453972) (lf 647185) (lf 647185)) (node (lf 1515669) (lf 15435874358) (lf 1515669) (lf 1515669)) (node (lf 6510157849) (lf 1008916274808094792) (lf 6510157849) (lf 6510157849)) (node (lf 3162395) (lf 7010483406417541988374) (lf 3162395) (lf 3162395))) (node (node (lf 1753239) (lf 981879282806915096) (lf 1753239) (lf 1753239)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051153) (lf 8412724221582542372950) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375437) (lf 7674701306558673305632) (lf 3375437) (lf 3375437))) (node (node (lf 14966579355) (lf 117655261069336) (lf 14966579355) (lf 14966579355)) (node (lf 15638012041) (lf 1026926274868150326) (lf 15638012041) (lf 15638012041)) (node (lf 136355080093896) (lf 828750301493461000) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473789) (lf 7674755369545411149892) (lf 3473789) (lf 3473789)))) (node (node (node (lf 7231862348606289805445) (lf 94567329038380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 9150503880653881835548) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 7822320312737077985344) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449862207) (lf 8560081960708442816524) (lf 7449862207) (lf 7449862207))) (node (node (lf 1695903) (lf 123154631311456) (lf 1695903) (lf 1695903)) (node (lf 4362575931) (lf 112163071557696) (lf 4362575931) (lf 4362575931)) (node (lf 122060556427466) (lf 954875278302806092) (lf 122060556427466) (lf 122060556427466)) (node (lf 3162407) (lf 8781505945485701529622) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 7113981976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 864785690750566444) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714698912) (lf 1026943867457142880) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359067) (lf 7453250308979743342630) (lf 3359067) (lf 3359067))) (node (node (lf 106113677910173) (lf 94568469331996) (lf 106113677910173) (lf 106113677910173)) (node (lf 927853687049044106) (lf 1026932871938015286) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 999900281473581064) (lf 7315693613) (lf 7315693613)) (lf 9328574488))) (node (node (node (lf 1138699) (lf 112159514787898) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 8412724189696705167388) (lf 4228243499) (lf 4228243499)) (node (lf 5704933445) (lf 9150539929242110165056) (lf 5704933445) (lf 5704933445)) (node (lf 3482023) (lf 6125012668180596998164) (lf 3482023) (lf 3482023))) (node (node (lf 11879456909) (lf 85765799510040) (lf 11879456909) (lf 11879456909)) (node (lf 4228341791) (lf 126457259802696) (lf 4228341791) (lf 4228341791)) (node (lf 15101305051) (lf 1026932872340865100) (lf 15101305051) (lf 15101305051)) (node (lf 3260721) (lf 828755800259641370) (lf 3260721) (lf 3260721))) (node (node (lf 85835946946058649289785356) (lf 105560230330392) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8412670172896167501956) (lf 8412634126500250615852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129757943210180) (lf 855771897982861344) (lf 129757943210180) (lf 129757943210180)) (node (lf 3228009) (lf 8781505956480817807402) (lf 3228009) (lf 3228009))) (node (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 1117010363385823286) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040706222) (lf 6051198665889813790732) (lf 16040706222) (lf 16040706222)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 14630469639) (lf 286739) (lf 286739)) (node (lf 15436464295) (lf 1116978477548355612) (lf 15436464295) (lf 15436464295)) (node (lf 7449747535) (lf 1116998268757737530) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 6051225687487578062860) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 954875280517398604) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 126455380754476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120967255) (lf 8412670170690432434248) (lf 8120967255) (lf 8120967255)) (node (lf 3326223) (lf 7674701299961603538964) (lf 3326223) (lf 3326223))) (node (node (lf 116558702747780) (lf 14630469656) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115288670369) (lf 123159664394326) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195735) (lf 9150593983432754987092) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522881) (lf 7010555469509138186272) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 963886874261880856) (lf 2080595991) (lf 2080595991)) (node (lf 7047028805) (lf 109955995090998) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 7010429355525432049672) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375481) (lf 936859785516154954) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 94561892663303) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 8043681221830785957916) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192783) (lf 1026937269984591930) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712007864) (lf 7010501415318493364236) (lf 16712007864) (lf 16712007864))) (node (node (lf 385031) (lf 116557561593940) (lf 385031) (lf 385031)) (node (lf 34638307581975) (lf 12885426234) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900401952093700120) (lf 1026930673720262728) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3293467) (lf 7010501420816051503126) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 94565113888792) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 126459138850916) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 9150611998930776129622) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211601) (lf 8781532972581023940640) (lf 3211601) (lf 3211601))) (node (node (lf 1318945) (lf 1117012562409111576) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 918844280247222326) (lf 128107132035209) (lf 128107132035209)) (node (lf 13355938164705535475754) (lf 6493992579054663139336) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3383707) (lf 8781650089261079969866) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 105557411676171) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 954848890023739420) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 8412616123096857378880) (lf 123709085524113) (lf 123709085524113)) (node (lf 210014103650366) (lf 936849886958714892) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1140957193) (lf 1035953267949748324) (lf 1140957193) (lf 1140957193)) (node (lf 4362575901) (lf 123158187999296) (lf 4362575901) (lf 4362575901)) (node (lf 122060489179290) (lf 8412679180088710447180) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309863) (lf 8781532967083465801750) (lf 3309863) (lf 3309863))) (node (node (lf 86871888846986) (lf 109955995090968) (lf 86871888846986) (lf 86871888846986)) (node (lf 125908377215173) (lf 8265006130714777223212) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214430625952) (lf 1117015860944126048) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162463) (lf 909828290939273254) (lf 3162463) (lf 3162463))) (node (node (lf 123705863938193) (lf 109961632350236) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921925) (lf 981901273039798326) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 8191210127429340741640) (lf 15906480301) (lf 15906480301)) (lf 105562444922904))) (node (node (node (lf 614411) (lf 9329000506) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1026906484061798428) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 8412697187890150195264) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211529) (lf 7453178241490100633620) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 954848888546885656) (lf 14026940553) (lf 14026940553)) (node (lf 12886466734) (lf 116561923440716) (lf 12886466734) (lf 12886466734)) (node (lf 15101305045) (lf 9150621000632472748108) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 7674611231267590848538) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 954873077803057176) (lf 88521223397525) (lf 88521223397525)) (node (lf 14430101705) (lf 7896161321232462676012) (lf 14430101705) (lf 14430101705)) (node (lf 1062977070777794724) (lf 104465953628222) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3441003) (lf 936849889374634032) (lf 3441003) (lf 3441003))) (node (node (lf 1315106069726666756) (lf 8043555121041219354652) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 121510062301381) (lf 1117012562409111606) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 828743704692031500) (lf 62129856913489) (lf 62129856913489)) (lf 1026906486276390940)))) (node (node (node (node (lf 1138821) (lf 15435874315) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1008892084880883740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1008916274136809530) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 1035940073810214988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 475190) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885273) (lf 8043744296414825070664) (lf 8120885273) (lf 8120885273)) (node (lf 3277077) (lf 7453367392674450538516) (lf 3277077) (lf 3277077))) (node (node (lf 30238650327059) (lf 868376) (lf 30238650327059) (lf 30238650327059)) (node (lf 869299194036617376) (lf 136353804124246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008928926708973774) (lf 1035944469642133588) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227973) (lf 855785095008075808) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 116555346771992) (lf 6375596055) (lf 6375596055)) (node (lf 5436416009) (lf 123151745237046) (lf 5436416009) (lf 5436416009)) (node (lf 13282160193960349040712) (lf 7010438362724686807048) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473785) (lf 1071971072872398928) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 918828891312324652) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 900805694897848348) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1117010363385823290) (lf 62128917192777) (lf 62128917192777)) (node (lf 892989) (lf 828755799320117260) (lf 892989) (lf 892989))) (node (node (lf 1187979) (lf 1026940571136852058) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 14630469690) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189259) (lf 9150620998433449492552) (lf 52233044189259) (lf 52233044189259)) (node (lf 3522845) (lf 7453250300183650320406) (lf 3522845) (lf 3522845))) (node (node (lf 1677910025) (lf 105557411676184) (lf 1677910025) (lf 1677910025)) (node (lf 97926090784102505085681668) (lf 15435907174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 8412724223781565628506) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342673) (lf 828753601907441700) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777241) (lf 1117015860944044056) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829174317131) (lf 1008916274136809526) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194667) (lf 6494019600652427411464) (lf 7584194667) (lf 7584194667)) (lf 3506559))) (node (node (node (lf 9740205143286557491204) (lf 119852807667723) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 8412679153700431380508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322190992) (lf 8043699256020504772672) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 8191264172823892541452) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214731785) (lf 126453166243942) (lf 2214731785) (lf 2214731785)) (node (lf 4362592315) (lf 12885819456) (lf 4362592315) (lf 4362592315)) (node (lf 6241869901) (lf 8412697194487219961932) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 828750302701420570) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 7516667928) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 7822320301741961707564) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 125351842627684) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 1071957877524906022) (lf 3342687) (lf 3342687))) (node (node (lf 1008894837821505680) (lf 123155772080156) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928820162629) (lf 116555346772022) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211051) (lf 7674728314962298044424) (lf 7584211051) (lf 7584211051)) (lf 125353654517784))) (node (node (node (lf 1663115) (lf 954868683447631936) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 85769424027676) (lf 16040468655) (lf 16040468655)) (node (lf 14295793812) (lf 9150593972437638709312) (lf 14295793812) (lf 14295793812)) (node (lf 3326217) (lf 7010483405318030360596) (lf 3326217) (lf 3326217))) (node (node (lf 7674638256168252833928) (lf 1026906483658555416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819218590) (lf 126457528238156) (lf 12819218590) (lf 12819218590)) (node (lf 14832803997) (lf 8265105231896812109908) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 882806692369694746) (lf 3391803) (lf 3391803))) (node (node (lf 121506840682637) (lf 1026930672914726936) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503843523) (lf 8265105209906579554348) (lf 15503843523) (lf 15503843523)) (node (lf 16040927463) (lf 5682227753418909384712) (lf 16040927463) (lf 16040927463)) (node (lf 3309935) (lf 8191210149419573297200) (lf 3309935) (lf 3309935))) (node (node (lf 15369281669) (lf 774704905331245084) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323533) (lf 1117015860944044086) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 7674512144379207122956) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 11543863340))))) (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 918820090991263772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 1117019159478976566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 6051207673089068548108) (lf 958547) (lf 958547))) (node (node (lf 81000833945388945089052676) (lf 105560230330379) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 105564659515436) (lf 16040452263) (lf 16040452263)) (node (lf 14967038103) (lf 8043699260418551283784) (lf 14967038103) (lf 14967038103)) (node (lf 3293453) (lf 828753600833699860) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 442392) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806208975238779502624) (lf 119860995244116) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510338135) (lf 8412697198885266473044) (lf 6510338135) (lf 6510338135)) (node (lf 3244351) (lf 8191210137324945391642) (lf 3244351) (lf 3244351))) (node (node (lf 990878240020267148) (lf 963882476215304216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200129730) (lf 1008900881645305900) (lf 126458200129730) (lf 126458200129730)) (node (lf 1908841) (lf 7231754255613330292744) (lf 1908841) (lf 1908841)) (node (lf 3457393) (lf 999903583229689918) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 917515) (lf 872488965) (lf 872488965)) (node (lf 11544125578) (lf 8265006121918684200988) (lf 11544125578) (lf 11544125578)) (node (lf 14966972619) (lf 954875276826345530) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8191048000041778364428) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 1117004867103031372) (lf 139275) (lf 139275)) (node (lf 105564995960976) (lf 14630469686) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704851481) (lf 8265123239698251857992) (lf 5704851481) (lf 5704851481)) (node (lf 3277079) (lf 828747003898052630) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 918828887084204056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 14630649946) (lf 1597507) (lf 1597507)) (node (lf 1004422578034032798) (lf 8412697199984778100822) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244363) (lf 1044936279357980704) (lf 3244363) (lf 3244363))) (node (node (lf 14966595743) (lf 1026938369496236056) (lf 14966595743) (lf 14966595743)) (node (lf 13490495625) (lf 963875879145439286) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899593) (lf 828747002958528520) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391869) (lf 8781532989073698357310) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8412634117704157593628) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 125351842578490) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941725) (lf 8560054939110678544396) (lf 1941725) (lf 1941725))) (node (node (lf 1433739) (lf 1026943869671735392) (lf 1433739) (lf 1433739)) (node (lf 11584834534455803985946) (lf 917562) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955624935450) (lf 8043735291414593568844) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326241) (lf 7674701301061115166742) (lf 3326241) (lf 3326241))) (node (node (lf 1269787) (lf 119852807667736) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 16643981424) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890896033) (lf 1026940569324912730) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227993) (lf 855785095276511268) (lf 3227993) (lf 3227993))) (node (node (lf 87046200935750735069642768) (lf 126451354222616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 963882476215304246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194637) (lf 855785093397463048) (lf 7584194637) (lf 7584194637)) (lf 1138712))) (node (node (node (lf 13422895236) (lf 7516635147) (lf 13422895236) (lf 13422895236)) (node (lf 4228259887) (lf 981870487788011548) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 8265096213702441074752) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 10469212184) (lf 5436219409) (lf 5436219409)) (node (lf 34638576148527) (lf 119860189937736) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 1008918473831350348) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 6272640667264605274138) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 981890277923356696) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 9150485875051465343020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304034852) (lf 666609718516678668) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424613) (lf 936849888971980842) (lf 3424613) (lf 3424613))) (node (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 1026938369496236086) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040902862) (lf 5534689831825006821388) (lf 16040902862) (lf 16040902862)) (lf 9329049624)))) (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 15436464295) (lf 1026906483658768412) (lf 15436464295) (lf 15436464295)) (node (lf 1695823) (lf 963875879145439290) (lf 1695823) (lf 1695823)) (node (lf 1666396741098553426) (lf 7231799293808627335180) (lf 1666396741098553426) (lf 1666396741098553426))) (node (node (lf 95118293082253) (lf 981894679258415176) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 119858310889516) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120885333) (lf 7896161336625625464904) (lf 8120885333) (lf 8120885333)) (node (lf 3244303) (lf 855785094202769428) (lf 3244303) (lf 3244303))) (node (node (lf 10537312389) (lf 13690830872) (lf 10537312389) (lf 10537312389)) (node (lf 141300197744825) (lf 14227947604) (lf 141300197744825) (lf 141300197744825)) (node (lf 6376087583) (lf 8412724220483030745172) (lf 6376087583) (lf 6376087583)) (node (lf 3440961) (lf 7453250305681208459296) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 112157300195352) (lf 2214846487) (lf 2214846487)) (node (lf 5436416069) (lf 9150611975841031946284) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 5682263782215928414216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391859) (lf 936856486981271620) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 16644137080) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350187) (lf 7527172387765978988572) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040845519) (lf 1117004865827602490) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 7010483400919983849484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253963) (lf 1026937272601968724) (lf 253963) (lf 253963)) (node (lf 1351829) (lf 868406) (lf 1351829) (lf 1351829)) (node (lf 8120967193) (lf 9150593976835685220424) (lf 8120967193) (lf 8120967193)) (node (lf 3195163) (lf 8560009908611962896406) (lf 3195163) (lf 3195163))) (node (node (lf 14362591383) (lf 1008900880973791256) (lf 14362591383) (lf 14362591383)) (node (lf 1663171) (lf 15033253984) (lf 1663171) (lf 1663171)) (node (lf 53332690051105) (lf 1008923971792142422) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391821) (lf 8191210140623480274976) (lf 3391821) (lf 3391821))) (node (node (lf 12819095703) (lf 1117010363385823256) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035269) (lf 1035933474257109046) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080077512) (lf 7010483398720960593928) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506557) (lf 8560226106682844512324) (lf 3506557) (lf 3506557)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 8043735265026314502172) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 7896107289032050409536) (lf 123709085556937) (lf 123709085556937)) (node (lf 210014640652382) (lf 855785093665898508) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695919) (lf 123152819290123) (lf 1695919) (lf 1695919)) (node (lf 4094124077) (lf 116561118134336) (lf 4094124077) (lf 4094124077)) (node (lf 122060556427418) (lf 954875278705459276) (lf 122060556427418) (lf 122060556427418)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 7516635160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 1008900880973905964) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564941984) (lf 1026943867859796064) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391835) (lf 828759099599880230) (lf 3391835) (lf 3391835))) (node (node (lf 123705863954589) (lf 10469425180) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982156300426) (lf 112157300195382) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315497005) (lf 1044936277747367944) (lf 7315497005) (lf 7315497005)) (lf 3892510731))) (node (node (node (lf 106507) (lf 116557561364538) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 1008892085552283676) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 963875880487796800) (lf 51132995625029) (lf 51132995625029)) (node (lf 3547567) (lf 6272586620770541846548) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 864776894657298456) (lf 14026940557) (lf 14026940557)) (node (lf 4228309039) (lf 13422641224) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1026932872743518284) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 7010528444612839030810) (lf 3309873) (lf 3309873))) (node (node (lf 85837127663781805736280084) (lf 105560632983576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893181635) (lf 918828889097732140) (lf 13893181635) (lf 13893181635)) (node (lf 129757943210148) (lf 936836691275677728) (lf 129757943210148) (lf 129757943210148)) (node (lf 3342697) (lf 7453367404769078444074) (lf 3342697) (lf 3342697))) (node (node (lf 1315075282931302404) (lf 7379472334386467536924) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112713566560397) (lf 1026940568519524406) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 6124985642184786214924) (lf 131407076245678) (lf 131407076245678)) (lf 774704907143184412)))) (node (node (node (node (lf 548883) (lf 14630469643) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 864776894657544220) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 918844280247222330) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 6125012663782550487052) (lf 991351) (lf 991351))) (node (node (lf 112710479093893) (lf 981896878281670732) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 11543593004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510272537) (lf 954873079279550536) (lf 6510272537) (lf 6510272537)) (node (lf 3178773) (lf 8191210134026410508308) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 15033171992) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 125358687682646) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195727) (lf 1026937270387376212) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 981901273039798296) (lf 4228112411) (lf 4228112411)) (node (lf 4899512329) (lf 112155286782006) (lf 4899512329) (lf 4899512329)) (node (lf 62129454227529) (lf 5903633718300100444168) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408249) (lf 999910180299456586) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 94561892663307) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 116555346772026) (lf 53331750395977) (lf 53331750395977)) (node (lf 140754200363192) (lf 8560027917512914272268) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 647199) (lf 1117009265149542484) (lf 647199) (lf 647199)) (node (lf 1396180759832092710) (lf 13422362682) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12691900407449786056728) (lf 9150611991234194735176) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3326235) (lf 828753600967917590) (lf 3326235) (lf 3326235))) (node (node (lf 1677910037) (lf 94565516541976) (lf 1677910037) (lf 1677910037)) (node (lf 55530505183301) (lf 15301689444) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321697) (lf 9150621006130030886998) (lf 6510321697) (lf 6510321697)) (node (lf 3244369) (lf 8560226086891635212320) (lf 3244369) (lf 3244369))) (node (node (lf 35736342749213) (lf 1026943867054456856) (lf 35736342749213) (lf 35736342749213)) (node (lf 1044949476249731208) (lf 954873077803057206) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13355938164705535279146) (lf 7010501413119470108680) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 112159514787894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 792728653582860428) (lf 954848890426392604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322191048) (lf 900825485704495168) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018081) (lf 7453340366678639755276) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731789) (lf 125353654567012) (lf 2214731789) (lf 2214731789)) (node (lf 4094009373) (lf 125357211287616) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 963882477960216652) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 7674755344256643710998) (lf 3326247) (lf 3326247))) (node (node (lf 981871590655615114) (lf 116553870163992) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853765) (lf 8412580083304722071596) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1117015860944175200) (lf 6913040483) (lf 6913040483)) (node (lf 3211615) (lf 936849888703545382) (lf 3211615) (lf 3211615))) (node (node (lf 123708011454621) (lf 112160655638556) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 1008922871206674486) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307430383788) (lf 8560145008904202862600) (lf 130307430383788) (lf 130307430383788)) (lf 116557561364504))) (node (node (node (lf 1155211) (lf 7516667915) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1026906484464451612) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 981890279399964736) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 7674539170375017906196) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 963856087935844376) (lf 11879587985) (lf 11879587985)) (node (lf 12886466718) (lf 119860458373196) (lf 12886466718) (lf 12886466718)) (node (lf 15101305037) (lf 112157703094348) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 8191120065332397817882) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397517) (lf 963880277192015896) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503843529) (lf 8265096202707324796972) (lf 15503843529) (lf 15503843529)) (node (lf 1892455) (lf 114361558278224) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 999900284157935664) (lf 3457387) (lf 3457387))) (node (node (lf 11611185285) (lf 8264916049926136627228) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323589) (lf 1026943867054456886) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 7010429357724455305228) (lf 62129856913457) (lf 62129856913457)) (lf 85771235967004)))) (node (node (node (node (lf 1597573) (lf 15436177510) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1026906483658801180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712335) (lf 1026930672914726970) (lf 1712335) (lf 1712335)) (node (lf 974951) (lf 7010456379322219577356) (lf 974951) (lf 974951))) (node (node (lf 7526974222789667537028) (lf 112157300195339) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 12885426230) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510256201) (lf 8265105225299742343240) (lf 6510256201) (lf 6510256201)) (node (lf 3326229) (lf 7674728321559367811092) (lf 3326229) (lf 3326229))) (node (node (lf 47832447049751) (lf 917528) (lf 47832447049751) (lf 47832447049751)) (node (lf 1153027620231119024) (lf 123159932829786) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8265145767599913156766) (lf 1035944470044786772) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260741) (lf 882806692772347936) (lf 3260741) (lf 3260741))) (node (node (lf 6375858207) (lf 116555749425176) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874249) (lf 136347495383094) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860044872) (lf 7231799291609604079624) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539321) (lf 1044957171689521246) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 954857688331354156) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 9150485866255372320796) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553310987325458780586000) (lf 1026943867054456890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 761917) (lf 7010528436916257636364) (lf 761917) (lf 761917))) (node (node (lf 1302673) (lf 1035947770391609434) (lf 1302673) (lf 1302673)) (node (lf 34638710399019) (lf 15033172026) (lf 34638710399019) (lf 34638710399019)) (node (lf 52233044189211) (lf 109958679838792) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178785) (lf 7010555464011580047382) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 109955995058200) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681079912863791333380) (lf 15435956326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 1008926170412744794) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375445) (lf 7010528450110397169700) (lf 3375445) (lf 3375445))) (node (node (lf 35736342732817) (lf 125351439925272) (lf 35736342732817) (lf 35736342732817)) (node (lf 58829979623499) (lf 1026930672914726966) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 7231889363602151653384) (lf 7315742821) (lf 7315742821)) (lf 3539327))) (node (node (node (lf 9740205143287027277830) (lf 119856096297014) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062946280693858444) (lf 963856089278496796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229322158224) (lf 8265060184905422045248) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 8560199054298754662412) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 7517061131) (lf 3288473609) (lf 3288473609)) (node (lf 35738356211759) (lf 136352327729216) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869853) (lf 8486484170782192386124) (lf 6241869853) (lf 6241869853)) (node (lf 3309867) (lf 7010483408616565243930) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 136347495383064) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311429) (lf 7896107278036934131756) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1117018059967430756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 7674728331454972461094) (lf 3490145) (lf 3490145))) (node (node (lf 1008911880453079196) (lf 125354795368476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388872717) (lf 116555749425206) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 8560172030501967134728) (lf 7584211047) (lf 7584211047)) (lf 7113736199))) (node (node (node (lf 1155085) (lf 963875879145439243) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1116978477548781596) (lf 11745452199) (lf 11745452199)) (node (lf 120960574849172) (lf 1026926275271098432) (lf 120960574849172) (lf 120960574849172)) (node (lf 3178765) (lf 7674566191972782178324) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 85769020735512) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 13691076684) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 8412679184486756958292) (lf 14832738461) (lf 14832738461)) (node (lf 3440955) (lf 909828290133966874) (lf 3440955) (lf 3440955))) (node (node (lf 121506572181645) (lf 109958276907032) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909059) (lf 8412679162496524402732) (lf 15503909059) (lf 15503909059)) (node (lf 131407277777063) (lf 5903588682303826657288) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342703) (lf 7674728336952530599984) (lf 3342703) (lf 3342703))) (node (node (lf 125355869642884) (lf 9150359765465805717532) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793800333) (lf 125351439925302) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 8191020978444014092300) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 442379))))) (node (node (node (node (node (lf 286725) (lf 12886040640) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 954848888547098652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898132620) (lf 900825483422728250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 6272568601973985820684) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 105560632983563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 14899929238) (lf 8265060189303468556360) (lf 14899929238) (lf 14899929238)) (node (lf 3326221) (lf 6494019607249497178132) (lf 3326221) (lf 3326221))) (node (node (lf 10182728842672787832836) (lf 475160) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1441187618913386528) (lf 123159530176596) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338079) (lf 981901274113589332) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 7453367395972985421850) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489035404) (lf 981896874993221656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 126458200178888) (lf 9150593961442522431532) (lf 126458200178888) (lf 126458200178888)) (node (lf 62129454243941) (lf 7453115184498247565320) (lf 62129454243941) (lf 62129454243941)) (node (lf 3482023) (lf 1044939579503476798) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1138800) (lf 1409359877) (lf 1409359877)) (node (lf 11678343306) (lf 8412580074508629049372) (lf 11678343306) (lf 11678343306)) (node (lf 16040714443) (lf 1008918473160097850) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 8781343810401557757964) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 981901276328181844) (lf 253969) (lf 253969)) (node (lf 105564995944592) (lf 15033172022) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120868889) (lf 981894677446475848) (lf 8120868889) (lf 8120868889)) (node (lf 3293463) (lf 6493974572352735019030) (lf 3293463) (lf 3293463))) (node (node (lf 1294487) (lf 954857684640038936) (lf 1294487) (lf 1294487)) (node (lf 5033730115) (lf 136354072559706) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 981902374027870294) (lf 1843297) (lf 1843297)) (node (lf 3293515) (lf 1071957877122252832) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 1035945568885194776) (lf 10671579287) (lf 10671579287)) (node (lf 15638077641) (lf 981890277923356726) (lf 15638077641) (lf 15638077641)) (node (lf 136355080093924) (lf 7453178234893030866952) (lf 136355080093924) (lf 136355080093924)) (node (lf 3416479) (lf 8191291221909447508030) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 918820093004709916) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858317001) (lf 1117018059967332410) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181802716) (lf 7010555458514021908492) (lf 17181802716) (lf 17181802716))) (node (node (lf 1695883) (lf 1035951068926492768) (lf 1695883) (lf 1695883)) (node (lf 1414163272302936090) (lf 16643981370) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 121510733373595) (lf 8265096220299510841420) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195173) (lf 8191210135125922136086) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 123151745204248) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571876035) (lf 94561892745260) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345375905) (lf 9150612001129799385178) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277145) (lf 7231979450987862016036) (lf 3277145) (lf 3277145))) (node (node (lf 87046201075363972919820304) (lf 7517061144) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410282221763) (lf 981896874993221686) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194605) (lf 882806691161735176) (lf 7584194605) (lf 7584194605)) (lf 94560952975371))) (node (node (node (lf 13422952585) (lf 105557411708939) (lf 13422952585) (lf 13422952585)) (node (lf 7449485359) (lf 981870488190664732) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 8486457142587358347328) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 7010438369321756573716) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 774704900767711256) (lf 9731940489) (lf 9731940489)) (node (lf 34638576148511) (lf 123158724870216) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 1008918474234003532) (lf 6241820701) (lf 6241820701)) (node (lf 3211569) (lf 828753601236353050) (lf 3211569) (lf 3211569))) (node (node (lf 51129237069845) (lf 1008911876090232856) (lf 51129237069845) (lf 51129237069845)) (node (lf 8412670170696942895236) (lf 8043699245025388494892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 765696606900404250) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457381) (lf 7453340383171314171946) (lf 3457381) (lf 3457381))) (node (node (lf 2885984291) (lf 774704901438930972) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 117654858416182) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902830) (lf 5682263784414951669772) (lf 16040902830) (lf 16040902830)) (lf 136348770959384)))) (node (node (node (node (lf 286731) (lf 14228217940) (lf 286731) (lf 286731)) (node (lf 1884327) (lf 85769020948508) (lf 1884327) (lf 1884327)) (node (lf 5436465227) (lf 1008911876090232890) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 7453160222693544607756) (lf 991349) (lf 991349))) (node (node (lf 112710479126669) (lf 1026930675532202056) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446959) (lf 123156845821996) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 8043735289215570313288) (lf 5839167513) (lf 5839167513)) (node (lf 3260687) (lf 936849887495585812) (lf 3260687) (lf 3260687))) (node (node (lf 14295474325) (lf 14227767320) (lf 14295474325) (lf 14295474325)) (node (lf 106115691323553) (lf 14227996756) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376054815) (lf 1008922871877861460) (lf 6376054815) (lf 6376054815)) (node (lf 3473729) (lf 8191120068630932701216) (lf 3473729) (lf 3473729))) (node (node (lf 4228128799) (lf 112157702848536) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874309) (lf 94565517049900) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 5903624711100845686792) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424627) (lf 999906881764573252) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 94561624227851) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 7822320292945868685340) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 963886874261880890) (lf 1712209) (lf 1712209)) (node (lf 17181909224) (lf 7453205258689818394636) (lf 17181909224) (lf 17181909224))) (node (node (lf 385035) (lf 116557561544788) (lf 385035) (lf 385035)) (node (lf 12416491669) (lf 917558) (lf 12416491669) (lf 12416491669)) (node (lf 8120770585) (lf 8486529204579442917448) (lf 8120770585) (lf 8120770585)) (node (lf 3244315) (lf 6272631657866327261206) (lf 3244315) (lf 3244315))) (node (node (lf 14362591383) (lf 1026915279751708696) (lf 14362591383) (lf 14362591383)) (node (lf 1613893) (lf 15033303136) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 9150593984532266614870) (lf 6510338129) (lf 6510338129)) (node (lf 3457357) (lf 8781505950983259668512) (lf 3457357) (lf 3457357))) (node (node (lf 14966579351) (lf 1008926169741606936) (lf 14966579351) (lf 14966579351)) (node (lf 114912455598217) (lf 105560230330422) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 8560009900915381501960) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539325) (lf 8781587035567761784900) (lf 3539325) (lf 3539325)))) (node (node (node (lf 188423) (lf 3892756491) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 8265096193911231774748) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724066449) (lf 8043681241621995257920) (lf 114912724066449) (lf 114912724066449)) (node (lf 210014640652350) (lf 882806691430170636) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 927837191354318986) (lf 123154631360608) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4094124061) (lf 117660629778496) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253801626) (lf 9150539935839179931724) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 136347495350296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 1116987273641410604) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 9150612004428334268512) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473755) (lf 855785095410728998) (lf 3473755) (lf 3473755))) (node (node (lf 123708011454623) (lf 10469457948) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982089117834) (lf 1117004865827602486) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676941) (lf 7231979435594699227144) (lf 15906676941) (lf 15906676941)) (lf 9328607256))) (node (node (node (lf 221195) (lf 117653516009483) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1008892085954936860) (lf 4228243495) (lf 4228243495)) (node (lf 6241820741) (lf 9150548936441364922432) (lf 6241820741) (lf 6241820741)) (node (lf 3383707) (lf 828747003763834900) (lf 3383707) (lf 3383707))) (node (node (lf 10805715081) (lf 900805692213133336) (lf 10805715081) (lf 10805715081)) (node (lf 96111964126363120197550110) (lf 13422690376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 9150611993433217990732) (lf 14832853197) (lf 14832853197)) (node (lf 3326257) (lf 7231889373497756303386) (lf 3326257) (lf 3326257))) (node (node (lf 85837127663781805736280076) (lf 1116998268757737496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430052547) (lf 918828889500385324) (lf 14430052547) (lf 14430052547)) (node (lf 127558718357668) (lf 101166881873968) (lf 127558718357668) (lf 127558718357668)) (node (lf 3359083) (lf 7674728333653995716650) (lf 3359083) (lf 3359083))) (node (node (lf 10773348923200854310916) (lf 7527046286976412385308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793849485) (lf 119853881704502) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 6272559594774731063308) (lf 131407076245678) (lf 131407076245678)) (lf 85771235541020)))) (node (node (node (node (lf 548899) (lf 14630871130) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 900805692213379100) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 954873077803057210) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 1008918473160097803) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 11543642156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120885321) (lf 954873079682203720) (lf 8120885321) (lf 8120885321)) (node (lf 3195157) (lf 8560145015501272629268) (lf 3195157) (lf 3195157))) (node (node (lf 30238650343447) (lf 15301640216) (lf 30238650343447) (lf 30238650343447)) (node (lf 141300197695649) (lf 126458199326806) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025162959) (lf 1026937270790029396) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178821) (lf 8560081971703559094304) (lf 3178821) (lf 3178821))) (node (node (lf 6375596059) (lf 1008922871206674456) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 116553870164022) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 6493929528659879837704) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424633) (lf 999913478834339920) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 864785690750451723) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 8412616103305648078876) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418185) (lf 116555749425210) (lf 62127843418185) (lf 62127843418185)) (node (lf 958557) (lf 828753600296828940) (lf 958557) (lf 958557))) (node (node (lf 647215) (lf 1026938372113596502) (lf 647215) (lf 647215)) (node (lf 1396180759832092694) (lf 13690830906) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 12691900407449651839000) (lf 1035937872572366920) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3375389) (lf 6494019608349008805910) (lf 3375389) (lf 3375389))) (node (node (lf 18143619768329) (lf 1116987273641295896) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 15301738596) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 117655261233238) (lf 6510223393) (lf 6510223393)) (node (lf 3260753) (lf 8781587015776552484896) (lf 3260753) (lf 3260753))) (node (node (lf 18143888220177) (lf 123152416636952) (lf 18143888220177) (lf 18143888220177)) (node (lf 1663051) (lf 963880277192015926) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 828753600028393480) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364534) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907620) (lf 9150539909450900865052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8265082710607389065360) (lf 900825486107148352) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018049) (lf 7453367388276404027404) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473613) (lf 125351842578443) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 126456722931776) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 9150548943038434689100) (lf 6510321755) (lf 6510321755)) (node (lf 3162411) (lf 6125039693076896153626) (lf 3162411) (lf 3162411))) (node (node (lf 119857237680266) (lf 117653516009496) (lf 119857237680266) (lf 119857237680266)) (node (lf 125907571875973) (lf 9150449846254446313516) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 1035953266137808996) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 999900283486847014) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454609) (lf 116558702215196) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336231399437) (lf 1026937269984591926) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999)) (lf 119856096296984))) (node (node (node (lf 1269899) (lf 136348770959418) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 14765695172) (lf 8412724209487914467392) (lf 14765695172) (lf 14765695172)) (node (lf 3260681) (lf 6272613642368306118676) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 981870486713761816) (lf 14027071633) (lf 14027071633)) (node (lf 105565935485086) (lf 123158993305676) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101304989) (lf 1117004865827848268) (lf 15101304989) (lf 15101304989)) (node (lf 3522871) (lf 828759098794573850) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 981894675969933336) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909065) (lf 8412670155297269645356) (lf 15503909065) (lf 15503909065)) (node (lf 61029942616103) (lf 909831586185822270) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539307) (lf 1044936280431722544) (lf 3539307) (lf 3539307))) (node (node (lf 15369347237) (lf 8412490002516081475612) (lf 15369347237) (lf 15369347237)) (node (lf 114912724033677) (lf 1035951066443415606) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 7231790286609372577804) (lf 62129856716849) (lf 62129856716849)) (lf 85771236016156)))) (node (node (node (node (lf 1597579) (lf 868363) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1116978477548388380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 109958276907066) (lf 14966989007) (lf 14966989007)) (node (lf 974935) (lf 7231817308207136849932) (lf 974935) (lf 974935))) (node (node (lf 7527046280383705464964) (lf 112159515033676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 13422362678) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967253) (lf 963880278534307912) (lf 8120967253) (lf 8120967253)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 16643981336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1153027620231119008) (lf 125358956118106) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008928926708973726) (lf 116555749605460) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342661) (lf 909828290536620064) (lf 3342661) (lf 3342661))) (node (node (lf 10805829787) (lf 1117009263874179096) (lf 10805829787) (lf 10805829787)) (node (lf 7047028745) (lf 900825483422728246) (lf 7047028745) (lf 7047028745)) (node (lf 136904835916005) (lf 8559964864919107715080) (lf 136904835916005) (lf 136904835916005)) (node (lf 3187075) (lf 1071978769453793374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 963864887586111532) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 7822338307344378200092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901283135817486237712) (lf 123152416636986) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1711431637323710524) (lf 7231889365801174908940) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1433745) (lf 119856096428122) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 15301640250) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1117002666804592712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))) (node (node (lf 2214797333) (lf 112155286749208) (lf 2214797333) (lf 2214797333)) (node (lf 97926681115941660810297348) (lf 136354877866086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490641) (lf 1008926170815397978) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391829) (lf 8560054952304818077732) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293661) (lf 125351842578456) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 109958276907062) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 7453250292487068925960) (lf 7315742797) (lf 7315742797)) (lf 85771235328007))) (node (node (node (lf 9664798852) (lf 123151745204235) (lf 9664798852) (lf 9664798852)) (node (lf 1433647) (lf 9150548916650155622428) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 8412634137495366893632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 9329049706) (lf 5435957257) (lf 5435957257)) (node (lf 35738356211743) (lf 112163608428616) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 981896876067078220) (lf 6510321749) (lf 6510321749)) (node (lf 3326251) (lf 7674566195271317061658) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236557) (lf 900825483422728216) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 8265042159511796252716) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280644) (lf 1117019159479009382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 7010555475006696325162) (lf 3514795) (lf 3514795))) (node (node (lf 8265006124671624773776) (lf 126454307012636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 100344827939109294114947084) (lf 1117009263874179126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960551) (lf 8781532959386884407304) (lf 7449960551) (lf 7449960551)) (lf 7113736203))) (node (node (node (lf 24740957921293) (lf 981890277923356683) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226795) (lf 1116978477548830748) (lf 12819226795) (lf 12819226795)) (node (lf 120960574849172) (lf 1035933474525855808) (lf 120960574849172) (lf 120960574849172)) (node (lf 3195149) (lf 6272631656766815633428) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 85769423388696) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 13691125836) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 963886875604074580) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 936849887898239002) (lf 3473723) (lf 3473723))) (node (node (lf 720662262378037388) (lf 109958679560216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503909071) (lf 8412697176895033917484) (lf 15503909071) (lf 15503909071)) (node (lf 15638257831) (lf 6051162634893771505672) (lf 15638257831) (lf 15638257831)) (node (lf 3375473) (lf 882809992917844030) (lf 3375473) (lf 3375473))) (node (node (lf 1368103) (lf 85765799723036) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 125351842578486) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312604388730732592) (lf 8559955859918876213260) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1138742))))))
set_option maxRecDepth 524288 in
private def p31733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e413a80ce879b01ec1e65141809a02e4344879f0ce201640039054a27f107c067507b817241ec090513d9fb6060a1e7c07b079d44ee59e85df168144e613b80cea26f0e4421e405d80ba44d685481c8a267030406682a28ee31dc43d391318f6a1932369c2b30da544be06082a4a25b01ec20d80f9019d44ae01280868d1b1a3405c51298e6210fa893c575224b10ac2f75123884e17aa346c68d0cea0162349c6930171448602681370241447e05e911d81920a8a1e2c5af0789446e2998fe4a23319d439a5117869615c288ac57f0419444e34480b8a0ab4154102478d8f4e1e34306511185b62a6a5ccc2e11731443e2ba8386a207013488142ef857e0bba886c0cb019217aa885c6750dd144261948380a20f036c882c04d00b9440e0148054a20304dc06d82630da543fe026802b072e015a87ec2ff053143ee2c085eea10b14cc22150698afa17ba369c04d210a1d6436982030026001c8345085809a19e43539084a0f341e4103506b817241ac0e450f9817a032415250f785d2219a87ac6a30d5d41be00c80b920de197a36ec7590db91c6e3c8871aa117422c05c468b8d1602e27f2c0b908863f9434450f3804e013406d815d00ae1a5c08350f181d60a7a877d0a9038543b602680d30106015c875c6750d0143a6080811e84330afc10c50e784f20bda872c0710431433e30790cea1c70b2c16d8300a1c31ed437dc7a70df5437e35186c0a1bb00e47fa50db81ea0a9286cc6dd0eb21a1284bc07501d6093484b50d78f2e1c32333c6670e754356315863f0f2a1e9c3d250d3817a4202868c2770415433e30a862aa19b1ed43a6c7a70e991c261d384588df342fc37c87b30e111e5e3cc87968d231a4405c473f8f4e1cfa865c0f1210140f6180903d0df143260ea8320a18f187c2828650a18b06a417d50c38b123f1a860d04b064542fe17482c2a09703a482546978d2e1e8433950bd8842033a85dc2870bd542e60d68126a16f03bc0ec46d78f3e1b5a85ac537088542ce07983a900cd42c61d490af806e3ef2856c2fd053142ae3c886cea1531b0433ac7910ce9427e028909ea14f039c02f50a5826e070a851c04f017241ec09250a18f661be2373c0cb05f51b6636c86e70529404601c9010a13f009c02a467f8f4219fa827d04f05293f26306863f1f921e2a84ec7b10ca1426e307903f0f6318fc7e487b0a1333eec3b050978082026a843c07100a207a4843821b212b1b34849c7a10db101861d48060a0f341e4367509183aa0c8a847c051210d42360c5815f01720214845c6890f3e19f2333c0b90cce1a4a844c68d0171421e0f48204938b27142ef89c6a10b0154002811ea10700ec7f946e78f421b9a840c03900bd41fe03d841b019d1bb637680b88d471e44351507d8bb6247283dc6a320f31e4434646ed8d1e403c08f46658cca1bb2825c07502f2412a34fc79f0d3d41de027802901b604dc83ac055209b02e482686708d631de4358506587420d92365d0650d9541ce0c9811ea0e31e7c36546ad8f421ab2837c7a10d1541b635e81c4a0d7413435e46a58d4a1de43685069823e0154833c69f20cb1e7c33850638386041c830c6bf20bf1e8434b505d8cca1b4a82dc7b520b31e9c3b8505784f203ac15150558da602e43328690a0a707a410150518526413e05c86e5209b1e7c344504b807e026a824c0bd208f02fc17d50458506082a3c2c7b90bfa19ae33587849faf00f47eb4fbd81ce018a0acc07702b10bd630a8fbc85e70bd406482f2a0870d3c37bc4f908ed19b633686f6a083168c31747098e120c0a0b6c14702d919be3c9866f0f6240fe30a8650a07b19bc384503b8e1219bc3d890398c42194281bc4fb206b043c23c50338e121bc63d986f0a06306c417c502f89de191a816c119056d1e3e3c7860ca05701140fe50298ea21d7c380474b8f661d2a334c6690dea0ada813c27f0441409632a862e88bf19342fd87b10f661dfa22ac4550182117a811c56b2043191423b501f8c420b8415a501d81e2017a7f0c32d1fc133ce03d8423065a0f3a678ccf10b0e164c6794cf199f21624678501b8caa18d280cc2950d961e7c3725017817a03042905015885206bc242851ca027030406581daa02303bc030500f8ef21a92806c0c70041402e2e190098c221594803c63f0eca1e643d4500588460e02801c0ef03420762800c42d019d3ffe27a84069ffb069428e4ffb8cae18d27fcc40f08813fde07781a103b53fd6077805e8ea71e7c3a941e389ea102a0eec1e3017a07727f9c3b300c53fc62e986469fdf15047f6c41f08b93fae07880629fd30ec40314fe781ea0c4c1524fe58f3e1cc27f1c27b0bd93f8603d8423079115162a385450c8d14fe29f853b0c8d3f7e0d281d903b6196429e86469fab01ec1958fd49fbb10741d0851f86520e0a28dc51f0196146a7e8c41d1fa13f6e0d28541083e14827ecc41d07520e0a7ebc0f3075e01827eac3e308360f227e9c41d07520e027e8c3a908b93f3e31f83010f4a1e9c3854fcd83f60082705c1391c153f2e27e86469f931ecc3d142238502088a7e3c60f0c5615847e2c7950ec71e9c3b1423f89b6173411f863f0dc61e1c3d54fc38ba63f0627a86469f7f16041094fbd8c56193c3c98fbb8f661ec27dcc5c7052217fa7dbc2d905960b02109c27d04253ed621b843b19d1) (ReplayFast.packedGroup 6 0xf7a915d0d7060548a60e981cd019d09061488240a44f16e432346b7a1421ada912c07300da4892911c07300e2488a912c43907bd488e2ab85b6a443196432342c985d20b22862c27f2189487e03984170e41487603a80e9019d486e27784d0a433010c04e51c981ee472290bc1690105485601580dd072e0162909c0d707ae00c4043521189ee061a907c037013917a621085e8a41b069c0a9520b8ba610222a8c0c1017e17aa2a5c5510c86152a8dcc083237207127f4c03d1fd148260d38126a1df0bfc0c790eea40f0664159811ea40b13ac28984caa407067c0b98152a4030ca424291a8a3ff036401883dd010d1b6611581e70db147f615180cd08b147ee2418124a3f306c429151f781f20a8a8fac075030947ce27d86468d971b2c10251f1856643a43528202a3df09e418491e6a3db0c6432351eb883a0e0a8c3c251230d47a618a8646a2ef00dc84b824d22ed479e07c82a4a3cb10a41c451e387460e0a8f0c4110e41477e0128054a3bb0ba410f51db804a0e441ee91d980ae475e8758084a3ab06bc093429f84f60a7a8e9c27b05451b6e36d86a321d1474606481d8a39f0c3c8e6c27921b5472e1369088a39315040ef51c789f2191a8e2c2bf04d61aac36b91c30026087a8e1c2bf032a052a8e0c279036245628dfc1b1236145360d6914ca37b15d41c151bb838a02148dcc67f0d7d46de272863ea36b10b48c851b384c615dc2fa85e2a3630a1c80051af885212141c351ad8d321a028d5c39b0a6e441485481c4a35310a41c05195a32a041a876c6750d321a8c8768056a34f0f740424ff381e63fca1d8c3b100c9469627c8478a34710741c051a18a6e07128cfc41d08ad467605f80bd05ed094e1298646a33703b40be83f90139466685087a2a32f0e6c88250df8a62120c0e290df0241406613185770bea406410251958d3e1a52836c72120d944a63909128a32711c40845191850e17b28c7c12121ea05328c6c3290711462e2ba8388a31319d402c5179813a45e40ef518787f6027a8c2c7130c7d460e14391628db3098436c821aa3030ea4344517f8b861daa8bbc09f09fa060289bc32907460d9a895c7310879448617e82f0a22719d4882510186520d9287ec0ed07ee027a879c32906cd43b6084848b0241423631f908b8e260c0a843c1970e41421614382f8a0f30eac3445077826e41ca82ac03f02f245da02ec04d00b91ece036908a8f5f014482a47ad80a241e23d5c0d521191e9e0c69076843301c410c47a581be44da3d0c41121091e7e13290fc878b01cc1e2479981fe43ca3c8c06d21d91e3e0c691208f0f0634880477d80da44aa3bdc269210d0166026805880ab013402a405b809a016a02bc04d00ad158e3088562829701bc0a5420380a2080a043c06d010d086e038821a829b01bc0a6414f80de053a041c06d01050f0603983c084130144104420580a20812103c051040d049602781248243013c0904123809e048a08fc04f023d0efe03983be878701cc1e1408580da0212044c06d011111ce3098472843f01c410f462b8c1e18aa10ec0710439159630885648abf18442af45618c2215823bcc7990f1d1da63cc87688deb1e6437a47658f321d923b5c7a70f491cb63d3872c8cc31e44330475f8f221daa3a2c7910e891b263c886c88d331e4434c47218f3e444a32ec79f0cb91c563cf87208e271c5438947038e2a1c0a35dc7150d751d763af875c8ea31d7c3a847418ebe1d0235cc75f0d711dd63c387748e5f1e1c39747678f0e1d9a306c7b30c191dbe3d9876e8e0f1c1c3be476d8e0e1db23adc7070eb51d2638387488e771c1c39d471f8e0e1c7a3acc7590ef51d5e3bc87568e8f1de43a346c38ef21b0a32fc7a10cbd1c663d087188d8f1e84363463f8f5e18fa3d4c7ad0c7d1e963d2863e8f471e8c31f478b8f5618fa331c7a90c7d18363c5860c8033198c00c46618cc2006232fc65f0031197632e8018a1df036c02690eea28b01448a250738202013c839517b831645ea813c079204d3f460798fd09fdf03dc7f743c980f60f22051c0750145027e03a809e879701ec1e5422780f2089a110c0790441089603c8224813b01d404e409b80ea026a050c0750141055603b815482a701dc0a9415780ee055a802c32d20093fae01d8feaa10703cc841517d82860712877d0ef00a945ee03780ff02ba052a02ec53707360172371c7870dc5427e06e909ea2f30fec2a2517781d201d404e809b03b645cc0ec4fc18cb23f028bac26501c20bfc14951738cb23f0a8b8c229209545be05f85eca1d3065402882b321d145b611581eca2d70694292505389a21482367c0f708b10bbe1378051032a0bbc36790528e0b190c18e46cf8d9e1e4438247298e0e1ca2355c79f0d5545a60d08126a2cf03d413b82a2a2cb0684067422380f2088a2f7c2810bdd1a2601d8062817302e42fb86890f3e1b9414c51638856033a8b0c58f08bd1a3e34780b89feb00dc7fa515f80763fd280ec03b203945761d58062a2b703e420e80cea2b303e489f508ba116021a4ffc9ff05c228528abc3a500c501a601e8068a14f00dc853515584f60a9234dc7790d35454e2fb843ea2a30bfc0e1514f85d2254a8a6c28721791e263c487150e260c1a8a5c3d108b1452686f81c8a28f183c17a5079a0f202e28a2c26920a51c8e3d08722a287)) (q (ReplayFast.packedGroup 6 0x4ad47758eb91c763d8c17382e500fe057c957840f082a14e2407c15b00ea01dc9608891205a4b44821889f1c351fb603d80750b7217342e092e90fda22bc27c835908111fb629380c7018601dc456902d117614840a385031e011f2641887c9107a203c3f6849f108e196441f8810907339e4737815f1be5204641e849f1076204427382cf107120fe42384e7059e13d49138839911e051c95d848d107d203e709849f108d1f263f992bf205a210c3e484fb09e61fb40a38e288f9340b4421807b00ea01dc3e4880f0fda051c70d8efd1d4a38a492a84af027620e46d29043075e20ec1ea8efe9c531fb43e480c3017601dc42388b783b606ec76d480f80ea01dc70c47f3a57e0ae4416880f10061fcc3fd488f8c1e212631f8703217d20462df88488fe71ffc45b8827018a082c189830911a639ac30d860f0fe616e42e987eb059e2044771902d111e1dac40c8795246d223e27484dd11291fce30d807500f2096c0f582af111e1e543b188110fe6170c76e87f491a701d403c85d125a920467148e71057e204245bc07500f2096412a85b90ba2209c0f5882110321ffc2ab85930c363f1a447c62b0b2616342cc87db11a6223c24d8377116d39ae73582af00ea01e403b817f030a0c4c3228258901f203c4014ea180ea01dc734c4fb1c33043c0c24e1380ea01dc9764e0389e611e244fc081113d0bd630782e905e91aee31f86bb02e1204603a80771c0639c2407d2bf057220b4709830b101e204410b882090230314105807900ee3a8c7728eed05661ffa407d2eb1c3201ec3f587c5028e205c902902d1022123c4074e47846a08ac7234e19818602ec0ed4e13a57e0ae441692eb25ba384c70c87eb1c52051c771902d102d386610b87e1095a232a709c0bb003601dc76c821725de386470982af00be1f843fa88cb03763a8473481331b413b660628229017601d403c80771c2e3a8c76c8ee104760a8c7744ed980f201dc76c82af1c5239b409887c09c3301d403b823504563862719ce33045e3d02979c5570ac14bc610b8e28a5bb196411480c5018602ec1518e7785f60c82714c07925ba38a40af81651ced38a696e807500f237bc0ae8e28a5df08a495e52d1a5a21fd2975c07500ee4bac976c4f703aa060a975d2ed09f64baa976c07500ee061408792eb8faa127c3ecc4a70fb11f563ea84ad11554ba62e0889ea05b01ec03b84ed09a13d2e313902c9dc7006c0894ebb842e0ef47b38ebb05663d2a709c07500f201dc7098ee1045e3b8a735c07500f201dc12a825b0626398632281829c0739ac1598e611d4205a470152e78dea3b5e08a82b69cd701d403b8ed71cd605a470a52e58f1619ac2fd4d6780f201dc1638d6723314b8e3ba86fea5c3020444a52df8f161d9c2af52dd80ea01e403b8e171db205a473652db85d2217296cc25925af031496b4edd8aae3b7296bc0bb05494b560fb825aa59f0adc967862aa5a71ec432752b5859a4ad2968c147117d4aee03d8843240a211a425c84b11be171c424484b8b7617044254edd8ac239ee2c988269ce301d403b8e2d9ce24aec73d81651c5919a633487b69ce339c476e52cf8cda1e7232ec1e90cb94b360a3919905854b2e2e08862a5931174203509b89fe0ba484d52c780f601dc26852c5804a015c875877ca587229c24f88b8a58322bc24f88caa57f030c0934e2382d2057471152bd818a02ec1514e719ce205a470e52bb82ba057c6fa52b984ee083295bc043013d0cd65848af3066a2b8295ac5c1042e1e8c85082c0a56701c41308690a56303e422d51e38652478a957c10120f54ab61e583cf255713bc26652a980e6105439052a784de067484452a583ca07b2951c13b02454a860758245013d4a7e0d48152a53b1874327529b81ea4a660d180cea52f13d41f58646a52b03d40d280cea52710ac1c3529184ea0a8a947c41d08b14a3613a8243044132e62cb85931971496e2e1925aa51716342c8858919653f167e2862aa5130b44181503589ee40d22b1c5570ac54a1e1ea83d31bed4a1616882911f9d4a0e2fe92818cd61e6a93fc13b1bc9433686684c2a4fb12d43a4867aa4f703dc0748dfaa4f300941ea8084a4ef12fc1df50d9845e020c86c90e4a4eb16bc1e05273832604040a55271a1d6020a8c9c033232549be03c827f019d49b623884b08d2f0e54238869700ad49ae07e81011bcd1a5e34b810886d30ca402183ff013e17441b4507b809e41ea87ac0fd02ca064c0a590f5024149a613081e70456086a933c0cd041949962fb8298a4c7069c097524b88520e1a7b5c42324951eee0d4922c8e9f1d443dd874f0eea176c2d886070c990a9e075809e85430a9c05f82a08bc3085c2ed8f6a8a17142c2f0864ca4c313f404c8186a4bf09e417d525d864647042a9525b8aaa158292cc6570c8d495e2799220a4ab13cc23b52538bb6193a928c34f08fd49061659240a49f10b42f6524d81da116a925c32d07051dce2af836b8eca1dca1b0c361003a0daa924c78b0cd617fa923c0ed013d491632a8646a48713b423c52238b7a488a91ac5bb2469490616d82c4a47f0d6423e45b58b821e8c3b785b4a47b0d4c23d523b8cb2152291cc3590ae148de2c9862aa46b176c2da52338cb2075418f52318ede1caa811c3532045131628184c4a45f0d44205522d84fe0bda1efc4390b8a) (ReplayFast.packedGroup 6 0x1e823cfc0e10f3d4c7620b83c48f3304f43cc4791804a1e42975c40f25d536860d58da0a63706ac96151ad805a46b298cc1a10251158e2de8562901f16ec407525b8b0e496a98bc2e120714c560d89084a39306948e4518781da461a8aec0f122b91df6069877ca6271954318519b807e466a988c27d04414c3e1f8824b261e027c00e8221019a0f2a987c0bf04414c362168281019d1dc60ea8770821711c4085530b8b86157a984c1371dd94c1e18582f2a60b08ac8ba5303884e17ba430c1e910c14c0626c930099db33b498185c50b8633aa981cced1ab6172467a4ced8b7616fc2de8ceca603139c2728a40a5ff23cc47784a3120126564ca84dd11e54bee4df898f067226726acc59525f5163e2ca858f0b32356265bc5dd0bb632da97ecae925f7166459c528b86720cdc56f4cbb8b0e16542c98cba995f32d49458caea4e3009493851b181ce46c285ac39b21694be635281229f7b00dc1d98fbca5ef07941378202a41f039c90752f58072044a977c1ab02a505b626e816ca5db0ca48d152eb864e0f4c1df52e98af622da938c0d324e201526d0c4251b41179e0d682f88bcb179406685e6a5c309940728fe58bf23f92837c06f0202064c83752dd891e125424d8d12a5b7076c91081d8a5ab17242af48478c2e1554423862aa5a317247e346c989fa061a0f7c6810d9207ba965c17501394b0e2648154a583439436e92b2a577173c7e552af87c6116291fc3e31faa48de9218362860f0a441688306a44f151422e51ad82d246b232fc07103d2197a8d6c0d50109462634c86ae9dc700b406a8ee2a2cf13e423e478785661e1a333c23b010d11063338440a1b30794101509b842e3eda847c5dd05c24a727b1c0dd04c61c8483d8671000a01527a0c1e90f5d3c06134908e8cdf19bc8674de1827206340e44d899bc20f5c6c44efd8aae16f42b04ef78ae216b23d5c06f0f553bb613786d29dd719d402a4ee382d23b8a774c4f9247d3b9630a864c9b4313242904d8d83264aba6becd7d1b1e35e40af8d8c9afb3b946be81651b413b960b4815d1af53b8e04291ad02113b8601580571dbb0cf476cc7190ce53b3e2e886469d73440c33882010e413a9688582949d471c6419d4d9982723662744c1311b3139967448137027a3992744ce7902663aa2092c2090d4a0492738c2e1207239be1808e6b8e261ef2734c5d103ee15c271dc2630f5d38a627881869c33079413882049c2313ec23b4d67887a23468c487349197103c1e983bf067622fe38d8724917340341c148b788560e0a45ac0cb01820782457c0c122dd1ace19583c882970afc11786b30296001400988ae8d671acc35886dd0d0608640038082915f098486c48ab83260404092489f809e066c348489181d205d404d488f89923f82430c269041121760cc812490b348a43b848578f161dd42d848478f2a1d8c2af48438072019241fc3371023155c2af477189ee153a3a7c1a324dd18262dd85030e9e182c30487710b611d3e28185bb0e9e204241ec2d50b9a0204418c78b0e5e0f823b9c5c30bb6155c3b985b09023135c28184c0901f17642ac85b08fff174c04c8258868f0d1c1ab80208fef0b8494447f58086028a3f7c8d300fd1f567a48f530b5e3d6a3c1c7650f051f2e2c6881c8d97200c3f980c501860bec41380c7018a1ffc17488210bd6176c7c4407f80fe200a29cc6cb00b101fe3f985390cb218c43ff807f018e03140618079109a238c17d85eb0faa238229cc07f0a721fcc3e587ef205a230c426807500ee1fd473487f88feb229403a80770102051c70d47ef91a2238481688c309ae21342e0821709f240b446182cd00ea01dc6b381471c321fe23e5c07f0a72213446887ff0f9622d23f0c5a10ad51f2e47084df0c261f2a3ebc8cb0a0622fa3e4c4370bf514e632b87f3018a030c05d82fb05460c72173c2e71c220f4c70642e787aa0f5c767423785d23e1203fc7f300f61f2403f8539046e1fbc43082e710ae1f5c42e9205091a21623ebc14710ae139c96582cd10c6085c6b342e7a05a21740a3807900ee3bac10b8862846f4afc3f987c900fe14e43f0902d05ce1f5c11b9257117108de30780c500ea01e403b84dd028e0b347758e1b1d4a08dc31f870305860acc1058ee68faf1f2403f92bf0fe614e417382cd0c1e01d403b85b90c821f5c26e81470c7e359c70d8ea50e0608bc1618ef705ae0acc18f91671dcd1f5e3f987c900fe1f8429c82e7205a1f5c81680750fea12bc44692db20864b8472647f5818a030c17d47e18f9201fc3f9853905ce031406187e10fea0bec17480c7018a01e445985eb0bc11fd610b85c1059a01d400d807909ce359c71d816502263a223f0c8af094e1f823f6c44d0aa51f667dd864e8fab0ba42f047cb85d24ad23e0c10308e514e67508e130fb222aa03fc07f0a723a8425687c08ebb13f420345398a4e127c3ea42e7818e0314061807905f617ac3fb82e90bc21fd203fc7f3093e01fc42b902d10ba051c0ad8527018602ec03b88b70f9501fe24f84e30a4e1f24166860f0fe64afc03f85cb0c7e1c0c17385392586051c85f453980f601dc84d84d285cf4afc3f987c9093e183c27182cd00fe172c256863f0e0640b417482c3028e1f5a03fc4e30a4e0b34307807b00ea01ac03c80770fda1ea43ae84ad0952124c40784e3042e))) (q (q (ReplayFast.packedGroup 6 0x12942478c9ea88b33fc4cd84991929510e681899f09323262a20c981091626b2a1fc215287d49c611d9270a87f0edc2db543d86520e12a1dc5570b61162e2c58d60a873165c2c98aeea86f0cbc4234451867211429a6c763269950d632c81d509ee154aa19c1750aa51d2e3a587a2a86313fc2a6542f8c3e18845f5542d85720c7aa15ce6b0c9d50a631e82e121164d82a13c6552081509632a87eca8470304292542185c21ec499e541f8f6a193aa0ed2472421114619b8c8a8893114422480cea83713ec23c5419865e11daa0bc34908f94d6e2c9935b2789505626f8b04a827124c2568910a6ff01240fe52f3895a243a5c5c4a1126d08ce2e5861104661dac3d1937f0f021dbc2fe822b26c908ce5c587810ec64164979823326c94b0613092c0a823129c24689a2a30b0b448c292888fb31f643bf540f85c20c029cdc2e10bb64e6a3abc68f0eae1442a06c5a30c65433630f84650a12433432846c9812a1b22a05c76524b54fbe9f78b06a813195c15c863099a7334c24a898aa66b0b448c287f69717155c2fe822d04724cd49b24b89971216ec2e085bd17152686281850513414d069a093658aae16ca803d0071021341626f84d71a091e263c485fe9f730a447dc870f06014946077818699d713f40879250888f111c9b24b6b96d633aaa03c61126fd50162439403885214829f6d3ed191a12544b9540189fe19ba9f7d3ef193a123c4bc53ff8182148a9fec4ab19311c3e335870ea7f7032c22b53f9894e24529fbc49f16194fce1488ad0a7c34fcc9f053f58bb64ef29f9c49f09522b829f0d3e1160d4fc61db832f08011d2e3a584c2a7df122c25289a2a7db124425589928c6b195c15c8634a7c74f8c0218184a7d7176c9b053e9852217f21abc3570add4f9e3208322a2631dac89853e5884a0f2a9f1c181030a03a404f4b858bb617ea5b4cb850b7e17045b44b8599ca17345c253dfa7be4f629f0c4a3094e25e29efc4a1094a32b29eed169090d4f6e26f84d91a814f664dd8981093a267a964c07500f602ec06392c89a17135c68553d78ab217642d953d589f611fa7d9c5030bbe0ef47d953d3895a124c2548974a7a34f4424d84af19394f464bc849713451476060851ca79f4f3c7d385371e594f3e298852f1e5547d603b91f4a79b07840c153cb8c32186c5f153c9821241840e253c786560f2a9e2c5db1dc92dbe1de860896db2db42df85c10b762dba5c8cb910b7e17045b84b919722173467b53c38c8218ba9e0c59f0c654efe0e883209cdf39bc32753bda506433a9ddc5dd0b1a17ea9dcc583276f10ac1c053598b9e4d62683c5db0b6233d6303864e971f137c26b8d0696db2db467a85cd171d356e27184e1148d2db62e285c716d92e266ad85c70b862e226adcd5b0b962e3a9dac03f0135299627184d714c94ece01f93b181d6026a9d7c5090a0634ba9d6c4d713b14eae23b832f1f894ea6276847724864e9e195804706c94e9663d84e3145533a66748a4b09c229c2674c4e909c633a29d1c2e10a6a14a481dd03b06054a7694e84e109c62912511ca2318ba13a45124a2389c2138c51153a189d2276a94ecce309d229aa82dc5df272e416c94e4fc58b7a3f14408539f8b961daa9cec4d909be34f2326c5df0c3a1932861c5550c2e430a9cdce6f26c14e6602080a296d716f45b553978ab2177c2d84ceb99d6172c2e48b6c99d72e242e68cea96d717042df8b6aa72b4e549cb8a3f09c2293a9cbc4e309d2331a9cac4e509be139c5214ccf8082027252bca5709d2333a9c9c1bf21194e461708302a71f0a2c12b538d883615229c5c01d01394e262df85bd19c54e1e076809ca70b106c1e553838b92211a9c0c32d08460f2a845d08b0f792f4e1708bd2a6ff155c2de937da00e158242bc5570b7a215a9bdc41b08b94de60df81b913694dde30f850921394dd62c9859714754cbe9978a26a6e712a4256897aa6e3032c17c536f837e23f2655ccab095a25f29b6d2030a994dae13a8226a6d30324113536783520bda9b2c44f019d4d8e0d98302a6c31884170864ea6bf0a04113535d8b1a3dd49add33f0f6d4d661a887e0a6af069c0aa535581ee11729a9c5930bf94d462aa85870b864b7a9a7d059269b1e042fd4f758c3a17743264d1b9a3e177468d4f119ee63c442998f749a3b176c2ef8d1ca6531284994512981ca44a29a5c0c903c14d262c185a307014d1e2268548a68b3eec99e534386a215c29a0c7750f72193a0fcc35d03f215c299fc797219d4cf62ee929ca677067c06753398ed61e5486753378b8618fa999c55726654cd61b58560a66718547e3533184ea0a92997c1bb12d120fe2ca883ea65b09f4113532b817e089a994c49d091225d2993c49313254c960cf81dea647176c17a5321a1c2193a6b3c0df1acd052e132814a907b13a441e51b981aa46e286fc19121bd46ae06f91aaa2ef03ac8bb405d81be0172085c033021542d606f90b4908f16244234e4781de019a465c327119538ce7238e32a4cb039493252a780a24a9a8bec0db22f947c613791f0a36301d48d8416d859e05b2333c02f0ccd197e028865e8c13176c304483f8b7a20fa8fdc19b23f54a9601492a49973162465c51a781b2469a98fc0f9251d4a6e13c929aa42f00b490b44c589ae1312912c5c52449476e06c91da843309ac10c47a181c6) (ReplayFast.packedGroup 6 0x3bc0ed551789f20d6423b548b885a522aa89c533038d442e88591029dcb140c772550982d200b406a80830b9a46b29e4c0fd031a4f22a3fc4eb09ee055245fc327078222fc19e5265806e51fa8c2ce0309e6011c23b50b585d20b0270dc5db0b650f6621690ba85bf544ca848e1a8023002406f80590cf61cec33c86650022104c2fb9265006a1a3414a90b505be0f6c1ec918483db1b3436381ecaa2b173c2b9445f8b0e177430e845ea91b01e4140948caa2705a470d4e1582d2057470a420784de081a76ec02b064e0f5c76e951181a601623d8c5bb2a221dd42d88d070c061ec2a88c7b90f1618043274387883a0e1a81ecfb705b240f2a87c54901ee1532a86c61309ce1daa8d1d1a32a1700740314e1b9c56057470d550982ca3b6aa83d50516722d142c38b3ea5034a042ff5505aa0a2cdc2c68b32aa0b16242c98b3c83df00bc11d81ef0ccd540e0e386c30dd536660a18d989b2f050c09c8d96aa03007c1b254ff804a020aa7ec101024153ee080814ca9f3109426486b28afb15f4106510ba2160a4aa7bc2fb017e1162a7ac3a125d953ce0128056a9e302f40658458a9df106c9e354ed89e6154aa75c6650f3d53a6038806f1c2d02e613380b8a29306348a4811ea9cf1c7c34354e5946a140c51954e38caa154a8d0c0e3234153862cf856ca9bf434c09354dd8192049aa6dc423065a0e22a6cc5771c321b543b6859aa9af0cac9f2538d8bf64baca1d412d835a04b228ac515271a132a752c0dd1d4a0162a6ac40f087d534e7359360a9a310941e4539185a64e42a67c10f24852dd65ba892d093e249a5c5cb7917162e1a5bac4ad094e2dd2a66c511029a1ab43aa54cb8bba163417a54c98bb64d3477e54a1a942494aa51c5db1f8a50ec1e985faa9430b5ca5042ed833a0bb43b3525ba67a426492d546f859e1daa828c60f059e13a499c476781ca104482845618aae1d9c3ba94a30ac14ef62ed946f06420a2c9de534fa69e16c2a63c04928b149361f4924ca05340a426154c5897e3b9a334c6210cd240e2a61c19f02a5454e2e982a0806b03948a94019864e00d400c468d809a1a32a60c57f23c552fe01380ff02ba036c0a6947900ad52f60cd848328cd44fe07981b1227d52ee03c827d019d52e61d09200a96f03fc0c5814ca3b30e541eb91d8a96b14c40c8917c8d2f009c34b54b383260482188c3110c8d52c6238833aa95f13b426654ad81ba0162a55c71b067952a6270876aa94f036c0e190a900ad4a06940862aa94b0b6415a54a3a6ca07ac10a8256a9430a2c18e47e186a61f82a4fc58127f94d1e27a9346a4cb099c932549b8262526a9bbc09926ed509627a9424a87716f4a1d53658b7a4d923b8c6590ee107e62e981f8902316f440852398b9e48e28d8c1b12361199e06b8666a93b0e9c98f521781aa485a912c4e1244939962758e64a2f313b423b4eb980a23ae2876c13521d91bb60769178880b013c3764403880a1914201549b831a519aa4cc3910056015aa4bc6d10cee015400382049b1b01bc6c65495807600829cfc611273d524e14e829b019d524626d8662a91f00e4031548d81ee42f2915d22b0c550c1616882910609522e13d9294a913097412d829b044d521e2819038a79b01dc03a93cca90b0b6c737548380ea01ec2045481a8c2121aa3fc0e7013d51f61a6856aa8f7136427288948297035c0a554798d5a19caa3bc1d5242124e616d8938a8eb0d7ca2b53d9a45a068c0d48182a75f02fc9a54f3d833e05626a0d3af27b23502744cf3d0305331e2568cc69ccb144c2664d919cca36ac7448d909ebf0d3423e4f3d80ee008271ece331ebe38f411d8f3ca79b02ec06193cca8b301eca2c4b4785c20b6c5a35473a0a6133aa38c03d00c94fee05e93faa8df0b5c8a3546d85a239ba8d3c031234d51ae0d48158a8b30cac0104c31a8b2306c2518c30a8b3127ca2c546982420034390546781fa0482a32c2e9182d518e2d7821aa84702f4a11546188520e0a5d8c2cb05b60c0a5cecb9d1761517e16d8b92a8bb03f40c6907aa8b70ca445c53d386520082888d45322222a729e8d3d327a151662548c16a8af0d3401050fd808643f2a2ac0cb0705115e20f8456a8a70b841748ab2a7fb0a141064f6380a23d8a8d5c14323552ec660982e917614f7e7c185371e354f662828d28975f4f7c9ec93fd1a25194616d82cb0ca243841624bad975e177c5d64d39821e0ac2635cd3918d54fb615d82b0973307dc12e475d81321d724d1c2db173126864d089af0a12268a994d32927d905ee0bd8646a8a3302c1748ba2973b0b8416d8b9ca89b13dc922542f8c2a50ba917c4fd245d51160d28522a6ef13f4905524982b205fa637c4f10995313621b8c4c98c7136c9bb4c4d8b8a49224b1cc63189a1294245896298c7318c625849912c131ae6378c6a9a7334e42468d39094e258a626c95f091e3132a21c6151f8911be30a86111f8a11bc99c5441a89a123425389a89a73318c24d8960993f327ca224d23a8865104252848f1945272669189c9091e34e2637cc6f091e25ba491d4510946129c491545196b612bc493544fa89e128c253897ca89f3254257899a9327128c257899296e72dcc24684a712512dce5b9849b124d513667f849b1335512e1f38646a8933eec9b0544788c613643a54c9f993e26a4245897c993f)) (q (ReplayFast.packedGroup 6 0x3f4aa41c5ed1c0115f612f826304ce37b42be8e00a8f70c246f954739bde37ac6f8825504562a42a2fc3b300cd4f861898df2a79b037c02c52f181ca17e422152c584560a52942c38b200947d61938df723030e940344f4180e23d0289fcdef0f76379a85dc3e329dd42b60708191209d40fe20f90ba8edb1db46f78f010daa1c1c2f185af1bf23ac62648cf28edb10a40d8926f01de37a40c68de5090a498a2cec0a70aee3c0436a87070b3a16bc7588df88b3b0b5c2fa817104c646cc2098419082e37ec6fe8df90362167400381e91bde09fc89f8d7900b219e433290ad05f1167619685f50aee175c2c2826303fe4064102859d1af2160c7ec459d8daa1db42ce903f0f7a1c4c85586e905324a24838867122db050c882504f8bea15dc8278071001e37bc80c827f214b08a4110504f84c601443d7904f03d208a48138dee90db15dc29c886c9fff108c2bb926f1bde07a4780901920e208ac3388deb27020f8c6fb9215230235e2758ccf31f663ac46fa4fb3833a06546fe84c91bcd3ac60c48eb11bce064c0cb8de51bfa3dee24281289d6313246fe819b1d3f42e46f24e9d9bd203ec0c791bf1be914e6001800f0a713a26039840f22811b4e6f2927f0da53a0629784429cf70bfc6fa4e639cc645a46f44e63831648246f34e09803a3fca702c3ab00cd36ce1c08db1890a360e3258dfc9aff05c42f985f51bf637c413c915a975f079c8b64b9ba2ea0bfc0c7950297170e8c9744b75811a061a5b7d3e1175d2d2647988f9093e240241cc4a7095a343216fc2df10712d1e5a38b4905d22d2a5adcdab02763aa250bcba905d2303a4f6c13b0282050c731493981b6429246dc8db046a08ac70448db9c0a08bc75848d196ea2e2a460c4fd080122ce9438e9c915b22b474f83d71bf522b61ee83d31bf1229e06f88d110e5228e00e83829133104c428489381a64b12446c3d310e616bc43dc7330e460f02439c3d329a921b6138914090a3037c1cd84431097446402b482d87d24e02413c9391275206607683f908ad1fee40187fa90130b6c1708b9a900f137c27189d69007200c0e081bb13a1200e56981b913b51fee48a8909037e23923f5c521258e033a3f2c55d19251f4e170945e8bc30b4c1658a168a8b2d6c27389ec85ef0b4416989ec847f03c4033417182e220642a282f700ea006c03b85850fa6178411f88c10b3222342b6856f1cc20d4c08947d39032234c40185450fa505c6401854502e2206446987d380ea01dc0bf87eb0ff64bc4410417182e212e440c854500ea006c03b85850fa6044c730856d047f206446981eb047d1f4e08787ea82e3040c40c82f70c1e006c0ad84dd059e051c08988d310961ea435c81710f961f4c040880a8fa7234c3fd47cb8b9e1f2a3e7c07b00ea01e403b80811c82385c1de814710e51f2e27c8359290516d61a984768a8b1b2c06180bb03c2076427b91f5021e0bdc2a285b50b261f9425388b28b6b1f6c25388ac8a8b201c06180bb0d9607640f084f723ea043c2a287cb05ee16d43e984a710f5151603d80750b9e15147ff45b58d96030c05d81e103b213dc8fa810f0b6a234c0d982f710960b2c307863f0e262ec22dac5b505ed1f2ea3d88a709b6224a2dac86d094e1f3a11fc2f70c1e205c410882710061fec10b87cb0b320b34404935910160ef411f84db0bea16d240cc8191cf60bda403c0c3017601ec03b88071136076a403c4f1258d17868168075003e006c08984f11d110bde41688db018e030c03d801f003601dc2c282f7117218bc32188a320a61784821847706a622622f0c01b0b0a236c31788070226030c32b80bb0bc1201e32b885085ef236c17b88070b0a18bc428c64327990bde063801f05ee0e0446d80c310a240b4093940490a3030c403801b022602ec46d85e183be1782403c5850c690bde2c2863506ee236c17b45e1818a030c178807500ee201c3f588511c590bde06380c5018602ec03d807500f201dc2c2862f2a860bdc29186410c86178246fc235045e3a0246dc585204a20b246cc4eb0c8d215e308885691ab174c7e548cf8b8e4a12463cf1b026e3afa428c2db10a1231603a807702fe030c05d81e109ee47d22f0c2a5099e096405d80c5054a201c40187fb0bc2209a1a8c5cf25920d44a4147d79b621f5c6bf822b1b051f5e11782351b65178616d8079052217843eb8f7a917b01d403c8def1bd608ac6f848bb9bd615746fb48a3818e030c03d8077204a18bc3219472913713ac26848998bca226c45d88990b0e228a45dc07b1176233c46f8fb3118122ee2c388c511aa2dbc45d489b91b6231c46c88bd16de226a428c2e110a136ee0af81c49b6336046d8823b1b75550e06380c50bd555062e7856c8ad7173c2b5553f8b7e13a43b5521ba4364bbc265440b8816101c19783b70ee554f612d8d3d81d60272532ca6514da137469e542b85b650ac5d8553b85aa138c3b55539867220429a9c5c326a554de1859314aa6b07542a6553384c60812a98c67f235954be1fb9218aa5b1214a6d552b8332519aa94c55525bd549e06f9498a00f16f4803522b8c3648aaa92c4a7134902e607280b8aa47160c1bb85acaa43188417482cf25a54e3e92990991df90c0616582d91f6e0c0410a938eaa3f0b2c7e7456185161582051c03f014554762e881f70ad9546e2e8856caa33) (ReplayFast.packedGroup 6 0x47bc6fd907704021c1c6f681892146067c0d18d791bce37d4037826f228141de06f80e32ac508062ba87071bda032c06482011af241dc1d58dff0aee520a83bc0cb017a542c1c14201a2521c1c6f6826f040237d4a59956720ed44a62ba80cb236644a46fb91e31bfe4a9c001956aa25300acab541b7836e44a470051efa3de35e41d491ef23e235e2956c3b3019602f406482a323ce11748b994f0a3e302f403351ef8e0e37b4028818923e237fc9568df5034606b40d481b1296637a46f28de724d637f406d806f074e4c2497b900f0f1e37cc24091ef25da37c46fb8263005641d297bd1f11bfe4ab46fa81b11bfa52cc0d481a31bd2036c1d393091bce01bc3838ded00a2062433b91031bd64bdc34753098832105470095691bf14bde3838ded019209a41319308a55b47c46ff87071bda0624064826f25ee37940d381af0342379c6fe8de900de036c8d992ad1be25584ab686bd2ab955b63838ded00a2062495487211bf2106470083a72ad30cb4974556185fa479a956d1b325ee37940d08de901b606bc6fe818905fe4ab4aaec53103914ab697b8de5034237a406d81a71bce01bc0d78dfd0e0e37b4137805103121af49568720a5ef46cc3838ded0566062497b90e90246379c0d584831bf94bde353905d25ed3f8e7f18e00a5ef1c1c6f682b30312032477692f7228a03746f593099bde37c412191f6a3e31c1c6f6930901b637a40d0819f034637946f38df5056646ccaae91f10d4e403c003905d0cee55842ba8206aacf419c8825309a3664c22a59c1a3035a37a409b8de4a61355a46fc80732ace4a9a81ec2cb20794a9e3838ded261237f41cf91050ce219d434f92a71bea06b40d48de51bce120c93594b2aad31c1c6f695672ada0e846fb802b2ad609a4ab4556ba3661c1c6f68051031241d40378de7034e06a4ab5556f84e221b2ab6c7071bda03247b585752ada37dc015839700b219c48388f01044e37baab6c0cb017a4abaab3c0cb017a02ac9848dfd082a37e4ab3838b072e4abc6fb55678156559c33891b322094c263838ded031206bc0d881a51bca4c246fa556b8da637d2ab3d0710e0e37b4ab385751e0255a69b48deeaacf1a7c05587071bda0624ab38df5255a37f40d781a51bca4c269848de8aacf068c0d681a9036237a46f2926b1bfa1e3c20a848129b637e2956c0ab016e1c1c6f68189019613fc20a8df9065a1b4c0d392acaacb038406e95639bd2460c6bc4e3b84ce38eaab0c05500b6037c1cb8dfb2abf3f746fb555d8342067c6f290731bcd41de0d181ad035237a483b8de4a5c304e46f441b7819206dc1058dec836f46cc6bc91831bd204e46f281a71bce01bc0bf80bd00be00ec6f5803d031209bc0f2955d1bfe22ec97087af036e15bc4ee52e1a36635e405e91831bd204e46f281a71bce55746ff805100de019c1c585310312032c2ba83a91bf64b847f18df0aabb050c7028d78a36749fc0a181a11bd144a60d68df5035e360a83bd0771bcd3ffe99680711bdd3a2612182a29c7717d414c47078192082a2cec171019e49bc12f828304f237bc6f68df100e207a4894820501ba38ec36a859d0e0e0e748d98dfb0b5e3ffc6fc450784e21034214841d084637f46fd8df9073a037c74485070885556e06f868caab310ac1c45557881e555619383c0a9b3360c7005183a30637fc85180ef29b237f40d281710852033c1428e01227237c42fa94bb1bde457c6f5825504562a5aa6cd55529b13f661d4950b1fb15556a4f90a2a9b33804851904523f7192c6fa50a39bda460c6ff80ef214638048fd8df1203a019c02f8deb071600f445d94d90be6554e1d48dfaa3f7460c6ff85f501de019c8af838b074a37ac45d94d8a14737b48c18dff01de47ec6f890a31bde019c8af83a91bd609546fd822b0bf22a5a8fdc27b01de4f8415251838756391a86cc38b072e0e0c1948df6a14710ac07780790e9e0a046fa80cf22ca09bc0d2819f1bca37f4159926b23f61a9c82e90d9214544a60b8857723063802851d15f1bd536ce13e8def00e209dc6f882851c02013c12f80cd0192039420985f70d261a2c38386ad0bc616bc3258df91bfa149425c84c91bce49ac15f814e915738042fb841301ca15d412f80cd09020ddc6d98de5009e06640928ded04fa37bc95987590bc616bc3258df91bfa22ac67941258332013c15981252112428c855801304110496006800f024936ce1be8db291570df4aa88e01090212142898de527ca15d42648de7115637c4038825f017e0f448948fed1bf522ae12f827704f237b46fa81e9056622aa894c193009e17dc0729129088212ac6c648ab84121a9445551298bee44a2aa8ce01017e104c20c84171bf637f46fc837719e6144c7f6554f83ce09a4102554d817e08328dad1b51c01552e17e919ca62b0c2498a5549826e44860938de4a2170984115912122153a7e145842f036603ecaa28e9eaa8f12146fe511b8822446aaa2c0ef1bd203cc6fd80f11be20eac6ff85f902722472704c42903624cac9374baf890203cc1d4841d175e55142ba85771fb238246ff4baf8d9a1b44363900f02460484159800524d637d403b8689035249bc6f580cf1bde09e45d78df0aa8b38643448deaaa87004c10254698e6a1cc43519468aa0703c406754ef831e099439054d580e209ac8444fd3865a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc33a9105024e49fa32fc3292aca4bc42218dff0bee2e2c700411b9bfe15ec70040119bee00ac1cd842f00a6428c4538df900220ed47b540118cf619e433282632aca02bc2118f6b29b6478c2408df7175e37f42428de50da637d4851829905fa0be4015867120e219cc1cd82632aca01346b2827f050e37bc7008071228a104c39080110236197a369cde503321b4a29ac3951bee10748f1422d845a15ec6ff422d845a10848b74231a53e379a116cdff225237c4a2f8d7920d237a4ab28421085e050c8ac91050cee19e43618665045a108405790df019d08b6ab285d71aca0a1c1408df51bde063c8ba879f05fe08c411681c90a6a4b92834d565084245048c88def0ce245246f6828520d146468c18d7908424564882915da2d249fa8acc3951bee15ec8f15149a0e23c048a2857522d2379415991911be94506057948ca25b0ca45c551299bfe108407c827b074e11643688df301f2479c8f48db18ba60a8a368c45909ea11720b0d3e11bd1029e6bc95651be209ec70082791bea029c08fc0af1b6204a2053cde524fe55946f882771bda09e46fa82b304f638042bb82751bde3c0483886710da2403c83b8dfb014e058408f8481000a016c1c5839725da37da87fc1591bcd43ee05786790cca19c40268171019e44e414282831be238046fa9565243e0b8c71d4447874e37fc0b880af088e4e02202c0f908091e1e86f80af0f0e09ec8ac50df8036007c0b88dff0af60e9c45c47879bd235e46f890df081a1e1c87d8dec8f0f437c057878705f637d286fc285050e37b43c38df4a17b37d49378deea14717dc8da503f805641dc453843f1bf20f444474123a3064b840914ff3874e0e8493f8dff21fe37da7f1c429085653627dfc2b3040507860f08de89d3f4504346956f0aea00ac6ff91e31bed3a7625c83ce9cf71214aac4e09885638026f0c1431be64c1c6f44baf871614bc20890770e761d6c21e83d11fc212e445e851091133dac6bc839b0a5e104483b88891be22ebc6ff83a31bee526445e86710cf61d4c39d85110f4a12e41e88fe0975f41dc8828423082241dc33d873b088617cc7f14889884635e41cd852f082241dc4448df723c637fc882911925e122266bc804d0a5e104483b802b2932222442886751bea22f42fb94d51c024c0c6f748bd833606746f28899a17237d2444c423005614bc20888510bee4644700487b815e04a22cdc04d0a5e104483b87210e621e942cd83d11fc212e43ab8481009a14bc83b80af0eae120c0948de48dab104c2178df9115a166c2d7832710f5141e2bb8271040a1b5439d85069077104c20b8dfb225a37e23afcfbf1bd91d26209827321111c1e0288def00e219c439086eb9bea06647318de4888b37dc29b844507561bac6bc8e010056050c2fb8898888b0cb41c58537085e37fc1da92f10826380422294951bd51bae1c58537036641dc217842b05160eac2bd91e31af203ec6fb8143293219dc33d86c30e76166c03d8e9d237e39ec0e4459ba0ee10bc6fc88ad081e10f2222c42f08560a2c0f58445075615ec8f18df70b3601e403d88bd04aa100c456883a8b3706cc217828b0b3511160d9842f051637fc0b884450b373a7438344459bfe05c40f5838b074a37dc45d84451bea3a7c8df44458bf214dc83b842f05fe1e7c37486eb0dde1d7c361873b0b36378422285751bca54b44564707836610bc1458d7901f6050c8df8e7b00b91a9e21580af04f6540c00d817122ba37fa347c48109721442202c27b2179082606d814300ad08061369462836f03cc0334123824600740db8dff1fe600748ae8df10afa460c6f480e1065a37e403983291bee02bc6fd8403115a103c29b838d087a22243988721031a3dec6f241b782460cb41948df7036e37ec20188ad071e25c20dbc12301e6542a091c429230637a4a308381090212146f281231bda16042bf8e011bfe05c410381b7040237ea0dbc413036d081e057825f04ce081a100cdff02e202bc0798fd70d1252ec89c856f117651ca0dbc18d009e41dc29b85f3073251a42214123a8c2460c6f481231bf606dc1048dff0af638041388200841306dc0918dfb0852460c6f480af02e2080412f8263040f540c6f84201a8c215d42148381090212146f2818d02c237d483b8f411c1237ba0dbc1231bf6460c6f48429070212146f2818d090251842ba80af082638040b08df5050e0bea0b0c2b325f2081a091d1831bd210a41c084851bca063424094610aea02bc07981611c024ba481f8dff1bea05c415980cf02460a043538def20ba21820b0d1831bd237940c68bae815f05846bc80af071647c20b0c0af23de0e6c6fd40af8e0e37b48f78dfb015e10446fe81b11bea06bc6f282b3034a37a40d5926b20ee14dc09c8405229102be8f78dfb20ee1c1c6f681890402428c6f480af036e37d40d681a9036237946f3926b1bfa14cc09c848321be41ec090816104e21aa439d87490f4210f425a84b10b8a543430a941e836f47bc6fd9077040202bc8518de90e0e37b4028818904de1a3c36182091bca06bc6fe8533080a06dc0e44405817a032417e82ff054a37c20dbc1af036e37f2104c7071bda01448f78dfb20ee02bc0c4826f211242ac1598209002604e420240afa3de37ec83b87071bda01bc0578de7034e06a40d58de51bea37f42418124a147) (ReplayFast.packedGroup 6 0x8a46fa84450d9a424c10082191bf2379c7008eb11b051116150954f1bd649140fb85ac84ef09dc88a41e1804637fc20e83a7078a08b470080af228637bc13686d1293a0f4405381e9054609e40f08df507ce0fd46fc8df7082e16bc19383c10e4a1c9c85586dd23ba21821e2c4590da211742e9922087130eb495741e1a3d237ca08fc5af0ef5029e2ba80231bfe047c0538f6b03c237eca4e8fdd083a0a84368920a83c3047c99881e086db55246f441e1804637fc08f91551c0215d40538f6b1bf2048c6bc8def02c237dc8f180cd054905862d7842f082e00ac1c888ad117e156c2d440a78716029c6f680231bfe047c8aa8e0104e202bc1d383a31bf637dc0b0914303c237bc6fe80710889078605791431bde048c6bc802b1bf641dc0538ded0aea104c0f0807b29b6033c242827924fe1c1c02b41e19bf602bc36a85270a6e07820b0c429084637f46fc80730889047e0538ded0aea008c6ff81231af2047c8e982a31c02033412f827904ea37bc8f18df7005605842d483831ed60c946fc836d1bf6527436885cf08110db620b81231af241dc1c88cb7111905860118dff024635e41c583a71bf641dc20987070412058208fc0a71bda15d40118dff024635e402680af05360f146fd9077023e0e8c6fb802b06da37bc038826903d211146fe8429019e01dc00f807b1bce0e246fc8485081e0c9c8378de4888b0e8c6fb838b024635e445e859a86db008c6ff83a3024602bc121914300960db4806411f853615d4057811f085238246fe947b23f5047e08f80ce878b15d46ff80af083a456c1d3811f803e0e0a053c5752571008e01185750afa008c0b880af0aee084c7004023878a38040b881231af202bc0118ded088a450c0678def014e09e47808df520e219c408f8123073e35e2011c507078a38040b880af22721034214837b1bfa1a3c011900c8d1f048c6bc827702e202bc8ad8dfb073a17cc83b8b8a8a0f141c2bed2b91bd9141e1e28e0102e2048c05784452286033c6f780a704f23c046fa90710ce2048c6bc90d9024635e408fd105023e49fa222c171024635e405780cd22b637ec2f9850703d237bc94681e51bd50f160b880af042709ec8b14123824638041e2821327fa37b2109c57d1bfe048c70086a71be2084c0798dfb0bf2460c6f484450e7219943cf8df52aca098caa58298888b0f142be8dff024638043538df1042603cc6fd85f92aca10ac8c18de9088a0e0caac838b2a8a1e84344d5471bc90f162be8dff024638043538df1042603cc6fd85f92aca05c42ba85811bda098c1e286e90dde42ac39d820503ca37ac01d8021088b0ca41968df71bf20e3c43943c5824638043538df10afa37fc2c08ded042603cc6fd85f9230637a43478de50a6e1112109c1231c021a9c6f8842b0afa37fc0b891831bd202bc067825f050a0a041438ded1bde37d40f482130aea081485586e9260a1e7c6f585f92aa61a22109d1831bd2048c70082871bea063c1408def00e21a9c6f8857d1bfe0a146f6805104be55941778dfb0bf21e7c37486e521561c848a2840f08220acc6fc8dfd1bca0cb473d41238afa37fc0b881230aea15dc6f682131bde0bbc6fd9077082617cc3b68deb0076083401080bf064a0ca419683c51bee37e41c5888c8edb15f46ff81230aee37b42ba954d0afa37fc091857505de37ec2f9841320ee15dc6f682131bde09b40b891831bd202bc1e2838b074a37dc29b84430daa1ce4211866522724b146f843c580c6499c45142ef81e63f62103c2751d11048e091857d1bfe10746fd85f3040e37c459e84231bf210746fd80c10afa37fc1ba8feb00d222ec20192870ade2be2103c123084637e403991831bd210a46fe8191083a37ec299857d1bfe17cc83b840d0182099c59e882306ea11040349286824715f46ff8171015e048c6f682071be203c489c4207824637b48c18de9208a37d40c782ff216637ec209857d1bfe17d46fd8825104602e2091c1231bfa47ec20c857d1bfe05c48c18de9015e42b46f882792a05048e2be8dff02e2081c8c18de9015e048c05a818f031637d46f38d7f0ed9048e2be8dff02e2081c8c18de905de37c4ab285f5078a1e7c3478df51bca413c2098dfb0752048a1e2c0510afa37fc0b886e90dca42ac90f8e191bf237ac196949485df15f46ff8171040e02bc07891432a0637bc13c8df505de0acc08f8de485df3c04366872301e20bbc17e8f010d9a424c0f482db21ca08a415042ef815e0bbc6f38159097213246fc841723ea0f12347d1831bd21e7c44c44458d1e460c6f4818d04c601442be8dff0bf255940b88399223637f40919545074a3a04209840f1c0237e48df84451bea53ac39c4e8184c601447f2468fa30637a40c6826300a255942be8dff00e602c40078df9065a108c1cc813925e21cd4a3490ab0902462c102457d8afa38041d592e9003a01922bec1b71bf6104c7408df10afa41dc5d78de5075641a46f6868f00e201cc0378def1bf2379c8028f6b090215d409290c51be91a3e1d58baf1bca1a3c0918dfc8d1f06dc6fd907708262ebc6f2804f1d0237c42be91831bd20634349875b075617dc299844107a244a46fc90050d1e3f82894c1b71bf651c494350698afe083a0dbc3b3036d3a060788e04975f02bc09343b1807a0ec25c5c0590cf61cec74048a7aaca)) (q (ReplayFast.packedGroup 6 0x37ec0918d79004655940b091051bee0e2c8844011829237ec0918d79004601646f69565015e07846fa926f1bde00442ba8f0120e219c46f09196802307846fa80b9029237ec08b81231af2008c02c8ded2aca02bc1038de50326066c6f38dfd00ee46fc93f8e01073616748828dff23c60042103c1e11bea12040a48dfb022e008cab281231af212146fe8de1073614bc44488a71bf21cd421e865f250d078605c8199033a1a2205cc1491bf6045c01180591bda098c0918d792aca02bc05c8def03c237dc015839102c21a343388073001e41c46fc8203084649bc10341e1817237bc03c81491bf6045c01180591bda098c0918d792aca0134057832903c242240398df9084649bc0678df505023804106857511564a1429c420d80e637e421180591bda478c40d85771bfd078605c8def00f205246fd8023015e0784106838324de033c1c08df5050222aa106c1231af20134011956500b237b413184231bf210a46fe92a90dca05246fd842b1c0217dc14c82fd019a02bc7f1820c817305246fd8117004601646f68263024635e4ab2804d015e01c40f48f41256642242ba86dd0cea05846fb832903c23dac45b83831bf2380406685af0172087c17e82db041b0bc46fa41e1824635e4011838b114d058601583912799052608b802300b237b413181231af2559402680af083a05241168171019e0a046f7807102c242247a086750aea4854aaf416182921074057822d02e2033c143820e829310740918d79004601646f69565015e0784107926f1bde05242ba8fdd1bee00ac0b087250cea42ac02a80a722890586106841d029215d41c1832502c237e470080af03c2083c9378def0b5e045c8a583c0829305846fc8e01083a02bc10681e1041e49bc6f785af00b237b40f481170046098c78086cd21261c8c10f845907a20f0c25c814921fd07860b08df900e6107408b802300b237b41319565015e09f47a081e1217909f601180591bda098cab281611bf201cc0918d79022e380420e8e9f04fa37fc2ba853483c3045c01180591bda098cab280af03c21eb213ec1611bf201cc700841d022e008c02c8ded04c6048c6bc9565009a02bc2bb859d1bea083c90f87ad05c21b9471d420f9bea10740578199033a063c6f28dfd1bd212142a08522841b05846fc80731c02107408b802300b237b413181231af25594057838b074e229c74f8dff0dd2167471d82e31be905867008117004601646f68263024635e4ab281611bea0834a6d8f6b07160e9c6ff86d310da12140ce8dfc841b01640118e0102c237d420e81171bda098c0918d792aca15d4106838b0a723a7c7d98cf2841b38040b08df5200a045c011956500b237b41318481024a2ebc6f24161883a045c0918d79004601646f680af24de16746f78dff074e3dac2ba83891e0237dc838802b0ce20e54a564117804601646f68263024635e4ab280af081a2ebc369927f1bea49bc6f781171bf605841068e011fba105c6fb8df900563dac02a83a70ce237fc83885771e01045e08b8dfd004601646f682632aca048c6bc8baf0da637d4209840f1c0237e403d91be841b02bc0b08e01082e37e483f840d004601646f682632aca048c6bc8baf0da637d49378def0aea5544780900520e219c47f94161822e37f401180591bda098cab281231af22ebc3698df521be46fa08bc02300b237b41319565024635e45d786d31bea02bc2088419082a37ec7008df9050e41fa053c0af022e448202cc0a700b237ec106827d1bde0a1470080cd024635e410794c10afe37dc7b581611bf1083e053820d050a380401180591bf617dc0918d791bfe0e7457740a7841a01646fd82831bea02bc107857506ee04bc6f281991b6501661068023014e0a14700844504be0a14700827d1bde0a0c6fa805907160334ab281231af2141c17586710dca44143cf915d1bd10bae0389565024635e402680af0dae1c5439094ef033a06546f482eb1bfa379c2a08521043e368425c8017263a37e2283c25f050a380413e8def050637d402c81231af2559420b84191bf237f41d383a11bfe37dc90a86710cf219943cf82991bd20bf42a091c902b647146d08de680b3048c6bc9565071616bc6fc90bb1bee00ac02c86790cca111414a8217158911162fa83a71bfd029e106827d1bde0a1470080232aca048c6bc90691bfe17d42228deb0db2029c2d786e91bf219d485d92151bed1116011820d050a38048348dff0bea048c6bc8445298e37dc1cb8aee888b008c0918d79041a097c06680c51bf243ec90a8df704ef01249e9420d841a37ec057841d019e007c0b88dff0afe0e9c8f5420d815e44546ff8171019e08340918d791bfe0e7401185f906ea2bba053c2612589008e6f880231bfe029c13b8dec840f37d40f0c2b32241029e0f08dfb20ee37c405380af088a450c103840d0852108c2158deb1bfa37e470081e500e63864138905d0afa1eba222c1e11bf641dc6f880a7004637fc0918d79009a02bc6f7807104d23c04855905d0a0e1114067840d08521a446fe857d9cc6227c6f244459bde01ec40e84451bf1141e6f7807120ee048c6bc804d04f609e47008df50dd61d22222c57b1c0216bc4104207840e37c20f0cdf1015e008c6ff841d04ee37b40f091431bde07a41d3845d0da208b4700949d014e0a94150915304f2) (ReplayFast.packedGroup 6 0x15224c8c32920c925d64ba81bb038228a24bad36f12d524e616c8f4a91b7141444c43f387e647a2463c50505d2427245fc5dd104d22f68c683b4913306fc44c48bb8cb213dc92e92328e9713740a3874a916f4a0c31548ab83722ec2453c60f2671228e27b9534913f45e485d84ca91334c5c73593909113543c22c854890f721ec6b085df1ac521ee2ed85dd1abd21ce4638dc48843108422e41ed83ca08ec01781ec90db18443098c9290bb1734a9d483b8b86176c9a68810904f1f642fd48258bba0a62411c823092e264a411c8230936129c646482392e612344ba4821a6524fba36cc6d911b6381a40ec513240a42ec24391690a95206e9ee854c8f5f09e415180bd24bd1eb67848eb5026e36da3d3cf49057e3d3a35bc2f31ee105b60a382cf03720b640b686b705851e7e9a287608f0f1554223478588f211dc3c1c04722011db627f8f748ebf00c419d94e701091d7616d90c68ca71e143294749831a0712393c13f23411c9609f91928e1f04f4a5f47078cae50b2377c6eb13d60b2c4f446eb85a20b3450a46e985aa0b4c5a946e585aa0b3c5a746dd82a6055c0d584ca80b3105c02c46db9bb60f546ec46d385ce3b3219ac6d3066a2be236cc07d11b63abc11d8eb68dab02fc8e84335866a1b4c1998ae88da74a2c19a46cda132204235dc5db26c90a0e0d6828305e11ad62ae805b1db20cfa358c4150a621442353c3950d2352d485482088d1f04fc8d0906123251a2607f86968cbf105493b421983d21b6c10c422d842e08b22cec5b325c60b022cdc03f270d16460cf81548b1f03a42c5c03f013915f60fb85638c8a51d42b8453993462e92011c0230b1e14e42cb85911aad14e62c78d5d0ab6163c2c5453580760192283c2d9037248aa223c33925a90d6e1ad916686af16841ab444583720c0c38984e90c7d0c1614883050e1e17f2215c4e714650f0696e83c1094e12b467d40b98172392c71a822b1c890f0e320831c87834b741e08d2e83c711340f143c1a5ba128468143899d823a3c0998dc886db067ca8c4309861226ec4cf848913590c261849411132d0c2624f932685d7260c4c4849f13210b8e0cf81da8533170c2c385550bf61e0c2af427d9b322d6a118c35f004108b62dd93d6843f0d3c8b3420f8ba215c2106c2b7090640e2103c101231d081619783b726ed080e10b82e9059a0b020f0c1eb0ac505f6168939e82c34f6c6858d128293184ca2341238ba61d7208ec2b1007e05f404e84f90225046e208819d0e41045e143929881f7209c17082e912a1002620880d907aa12fc0a686b50d621ca434183bf0012021205cc0b91ec208d47a140b9847608bc79f40af8c86061a053c0e323c101661939274804732bc65c8cbb198100460219458800f008c00390d11bd9001e6f98baf1bca048c6bc80591bd204dc00880d1014e37ac88186730d8e001c1378df504c637c418482a104524a92053c00704de37d41318df1061209a408b8dee80b3004407a80239be2001c1308def04ce3804131875e800f2ebc00880d1024635e4003802324f6104420980a71bfa38046f686d31be654dc6fa4023800e048c057801101f6008c6fc8de9175e379405f8d7900b237b405c86710d3e41c422390051ed612042ba95430f1d008e5d78de50246105c20a8022817337a402c8ded175e37940918d79026e02bc00880fb01a201540a48ff3000a37dc7ee92ed0aea1204a4b900f0f1d02be00380b5175e379400880d1017e048c6bc80af01f203d441d8dfb1bd2380420880a7026e37f46f68df3262a3bb46fa40a78826527c70040239c021e1c6fe4007817204745d78de5024635e40038deb023619dc3618df300460bf41858de9031a24e43d3815b00de08c2011c1231af202bc0038deb03ca004406880bf023a046c33890710406029c0118df1221637bc1028baf1bca05843dd8eb90326379a053cbaf1bca001c6f581e5023619c483882031be6047400880d1024635e40268137014e37a4390830b02c1046e0038deb024635e40148baf0022034493f8054800f2ebc0918d7924fe04745d78de5002203440918d79009a35940118df102360bf400386710cee19e410386c30cca37a41498299031a24e40e485c70e42138c16a806f0d75001e00880d1024635e402a81e10006001a103c30b1be5046e0118df1023a058400381e10cf61cec0088baf1bca06346f4927b033637f40c98de7023a02ec0918d79040e09dc6fb903f0bf217dc08d90a2840f00445d78de5031a37a493d8123073635e20f0c011175e37940c68de924f6034409191971af1001e0118df1175e379400880d10182048c6bc804d0e42422483a8f630ce242ac0038481220a08141c5910e804704746f9830900460586038806f227d008e5d78de5002203d46f4818d01f237ec06881231af2013439086710045047600880d1024635e40268baf1bca37d40cc811d211242ac35187210ce203040a48df700b237b415987ad1f7e15d4009885d090246320a4c1231af200ac00880d1024635e4057816100aa49ec1b6411d975e37946fa8fff1bda0acc3fe411784860a8205ccded00b3004405f820a80470e6c8b640118172004421488bd1bf900460918d79022e49fc02c8ded0172045c6f281991bea02bc9378def0022008c3389071228a04744884117802221ea011c0110292))) (q (q (ReplayFast.packedGroup 6 0x372206bc13d1d1e3b0402780fd04ee06cc06b807501d20cc47b982b100820a0c667822904923d047b28eff00e209840c990a71b920e2401380dd02ce086415f8f5504160a147cd814f0ce61a8434580570242105c1c58481200a3e4a0a7d0930d5a08740a785af097233cc7c9416781ba009c1308d751f0641147aa81e9213e19c433986790dae417c33290e50436041c14a8293059e16ec0b3908c8663035c09e8243a12e0ac206bc2b11d1e394c01682771d8203f409e86eb0452530c77f816504863dcc06b8330848709dc09e86eb29863bfc1148ec1048643444608f651eaa473c10c8f828dd73a3c729802d04ee3b0407e813d0dd63dcc8688f551182473c7c192070d42417c7148106918340741c446eb9d1e394c01682771d8204f414586eb262208848138f55017e03247c182b31e863bfc0b28f611182076c32c831c9ec303f48ca90729e8704f40a946eb9ca63a3c13b813d1eca1bac714c16529863bfa460d0b707111bae11780d71d1e00b476080fd0663020c3408699020e457c1c44283827a0104141809a84ef3a3c7608f21026204f415882771ca601d40208283013a3d0477f815d11c909de0c6813101fa35d4016816901aa041c8318f430d320bf434086c101060214a8481c504521bac2708f611f9d04f6747815b04ee3c841988ec1026204f472988c1005a03547a18f82827b429c09e4331827a09dc85381cb9c5205fa09ec2771e42056c7478dc9004e04f406d81cb1f063d0c1988ec09e87063c07e810720c61a5417f869f1ee6481c8688f54839709dc7908e8f1b9204f415888c103960bca460c17f030e13c4a3542779f7209da0e5c2831e863dcc8228f55008201d40e58f210646038432086430cae0604862946b03523d9417d81e9050e00847cd88c1045207dc80c8f990b5a0dc42d348c1808207f404f834b078e23027a1c24d20ad0a0e74780bf017a03ac07480e71ee63c846e48027027a0a0c0ad90ef05f63e0a141c0e91e423a3c0738dc9027a009c0758f7301a23d0c760920d1dfe03fc0ae818b020e418c34d82fd05fe19dc7c1909f05063d527a1c0e91e423a3c0738dc9027a009c0758f7301a202f405f818d1d1e03f40a98eff02ba418c17e82ff05e23e0a7a0c15709de37bc010465d804e036c09e805484ef372413b8331a4123d0213bce8f1b92009c0ad8ec1071203f413b81cb020e3bfc34a869b0d3e1aac33b83311eaa43a484f8f83239a3dca198d045265a3e0c8e18f6484ef3a3c013815b01fa041c34d86770d321a0434a804d056201dc0ba8e5300da034c6f08083010a08a47b082771ee63e3494690d106623d9432e8f5483970ac40ad8e8f0396049c76080fd1f663bfc03b81751ca600b4083869b0cee3ee46e48f431bc13ee68af82b09f670ac47d9915f1b913ece74780fd02b6009c08386950d361a7c35586771f663e0c87491c31eaa4cb47b24fb3861e3dcc84f90451ea93d067478f41257e3a3c77f80ff00de009c02682b102b6041c34a8fb301a603747298f730082434494680211eaa3d94192865c9f673a3c013815b1dfe03fc083869b0cee4afc15880571e870e547a180491f1938a67148d609ec303f406b802d020e1a5434c869f0d02020c1178f652622409c7aa92071f050196158838b03ea3d840328dc89ec30ac40fa92bf1e870e549e98f8c9e8304f479fc12703423c8279bc07104c2422278cc0f908b93c5624093d1195a12544c04f01a1164cf25c6d3d1135a328c2558d2e96e32dc467785cd17192dc62e585c916e13bb62e48a889db3109c3594ecd8c22170ca374eb98c22401a37cc2d90df117fe21c85fe994b13746524eb786525182757c01b2a013a7e0d9908c9b27364c09d8e669b1704e46c54e898606435c8674e818bb616ec9724e7b8a9a068471a4e6ba0520b0a731c0490ad244da725c2e1207527fe4ff8a0185b60ba45004e4581a6477a71dcfdb090d38d6a8781d90a99386e0d994309bf737ec7014e1989c64e4a704c4e109d229ba703c1bf272138060e08bb0984f309c78a85f51e6d309e2fc85f31e31194e2ed8652984b309424f8c26998f129c66349b7936a16f44db4c6798ce177c6344dff9bfe26fc2de89c69bff170c2dd89bc84d709bc1358f4892eb25d463c8a6d037226da6fec4cd241a121a6fdce650a264db2352c2c305822d3c3528f009bf34cb49af85829bef1b742684df585d2431a6f9c2e920712d6e0c58b5a9be3171c9f4489f89da227a387c18b0e1d1a9e01586a6918b0ae44624def878e486a6f6c5bb1c35117e2e1845e9bd70374882451589d6145201ac413006937a62e7922e829706540a54de787a6555a210c0f90841228e32c88a29033174c817453b8a76206214fc0f9053d379627c94169bc3034ca794dbb804a54426d9c41b2499366609a94bc9b070574a5b4d7f8caa4d1a6bcc4ed0995163e0bc858e9acb05cc2c84d6380da53a26b0c1a702b1357e076952e88df16f42374d5781fa43b2691c5bd2681342e1688fb89a0f16ec683405d82860172411c8231a451fb627a87ec87bf13841ef4cfb865211f265dcc9b0a0a329265cd00525da101a65bc52f1f0532be0749218991b0e848cf4baf81d24b2a5c5c04500412d6e06a8dba969f064ca7e4a2989ea154c3208400942b08bca7f49eb88364aba4f4c1a924dd265e27989938caa) (ReplayFast.packedGroup 6 0x433c337879509fe1bec1618145028e1512106c20d09da45e41978df7076e4ea43b983eb244232aa106c5c30e7e196410644bd828e1374424420d89e6186c867866f114e1e543c984ff0df63eec378854d0a920b0c10691691c7612f464d481999660bd42ed8cb08a0f18342288ab502c6052c7c985071476418462b4507a0e2170c867866f114e1e5427f86fb0586051425e94af1466313c28389768e7f19bc4538529194a5392306c45102c6052c5e08bbd2076170c306893d20d212b45dd84f30cb237ec5dc88a68c1b280c81d9071173e24f40dc8e888a8b52bc653416388a2058c2a282cf147628dc9ba860d05e915160a581630c3630748278953095a306c92a832f1f8a307a231c6592191114681b814a82c7052c81b8462829721b4228873f029632d46608bc31846326431082e90a8a1c0c0b145458f7a42aa0b1c2e90c4242fc0a2816309be32b47328ca3197e118492985570f1a1ed20b1c5c30f463eec855414b9ab225ec39f845110da18545c988bb19262ed464b8a2f05d2170c0b1814b0e061ef483b414b945e42d44c0814b09c632046488659192a206410b85449303325ca9085db1929058e5da82e9189648ac8178163130242fa5c9cc17186212342758c1916cb144c6fe497b9ab2427a45dc73f117625ea4c0d33f0df922ee237944e8e7f1cfc45d8c23059e28f245dc73f117515862ed85608e7f114439f8c23059631645b788a30a26208a39fcd590e7e417485182e92131114622889811786308c51e82e9059e422a4c0cd5913021144215886d16ca428c4bd8b93192e323c51785c3028e21225c9c4a712fe0ba421585c30f4642841618977028e4bfa4bdcc93094e25ea5b2cc1d1842170c453498188a222ee39f82cf145e129c97f473f982e129c4a9460d8bb628e2231cb93059e280a228cd5910da114484f8c99196a33045e18ca90c42170c23184d90f4618342ab8cbe8987075470988bb1145114631e9087213e326465a8cc11786308c654862105d20b342318b65215a1ed43db873f0e9a1bd415b9091098611442398135130142b631090aba4a632fa84fd09f2146453c2539464a1472ed4253893ca13f421c84cd4012123228c5b74fdb9fb619ba83bd253192910ae2159077145d422e4368c99196a33046118ca9147a10ac2e192cca10f41c41798d590b5a0aec7c3505da10e422c253905ca117257c1658952a10f305c1658c4a9d132f0c7448b9ea0ef139c26e8c8ea0e31f4c5cf87d305d2301a837c61125bd41a65e1849b176d419e51e88ef095a28d2832c4dd09d23212516c4db14594186660897f0a0e2f025dcca0309ba2ee27c9c5e1183a32d46298a3712f6141c5de4e519ca213a42718c869ca328d42708a2c8bc317848308c069c9f030406581d89b133e4c6c483d507a6393a6c4cf8b07ba394236dc6db1b120f4c1ee8d869f27394c7c983d71f193cf679e8184a0c7491c2a9505d98460b2c62c504fa09e308a42cc0c30192032c0d481a320ba21641fd8e60944303ac050444585a6111217bc2f714420b545a8506185960b3c51044cf82a6133a82ec0cb29e2216282bc5d324b110ae26c842aa09f30742c98c20a07f174c04c825a8ac319ac2e185610bf940ee5e08593178540be30d828486d70ef41b54771885e13fc3b8502981da1162803c291150d2e3678a8b8c9e7b3cf40c34fff86921bda7f9c10d0041361607a93308db71b6c6c24fe58b9e3f027f1c65921213f6e27f88a289830f4c260430d861a191a7ecc61f271d094e157825328ed3a9e30a84e9050936a66d4813b1d4d1b663eb813b0db13f3e25c814c9f9317448f94fbf8b763f227dcc0990ba609727d9c5d128993ec68338b4e9f3706440e24f7389e615227b2c4dd28dd3d862aa85870abd130e04c84fd097213fc31e84c109860edc0a2913d02453d0e30893509e830b3416789fc9e7f09fc1134eff8b4a0d4c3178ed58c8611da0b3c1670bf51f262e287c89cfb0f543be436b90220daca1d4e319c6205940af8e7c9c63001c0ae8e309d8301dc99d4d599ab250e497e8b369ab32d146ac8af09d1f104c20c84171f61388603680731c4139ee0a390cc8f63176c3d84de78b5e379a714c6110c263462704c07100da01cc7204d758522272a5e8c4f308fd295e1f2944a867f11c4019833e8da7056c98d43c1893e2c3a184c3c106110b9e17386d31c1e0f7476a41e38ba6078a46fc3c1169123062a588b7a79e276a375c2e105a64232330cb4515320a4456e45b3882617dc221442789d6195428983db9cf6121a1c4c553034a1522115c62b0f2a416445b822b0b6509a61fe9218843713849d041e983d209a410d43319b0651e432e42939c1229242718ce6850b183c86a4283884e0f2a13bc079261909260379086843b120c5a74219817a032c22e416787b60f4c2d8414f866a3e420a5c4e909ca28ba09eca5709ce139452540d781ae04f44a7848d128504f624784a717d5035e4a08bd109362f7a032c8df000d0146747813d01ae483477f80ff00de0ac495f80651ee6425c94690d11ca63d947aa81e900a2052c88f8126829700b411481f500420c943308681242e3cfa032c0d700ca42e47c1406585623a3c09e80d7241a3bfc03282831ca605940a58f6529ba0882032c2b1027a035c9068eff1d1e07d40328127017a068402f8f210f32)) (q (ReplayFast.packedGroup 6 0x290686b8a4098ef443c9bc932f18ed44e60699138a28318a40a545b381ca16ca50ac0d3142944860719120985f30bc7084f618b863d826f7c4ef1bdd38860378e209c53183c714513f8b864e3283ac6110cc5223602690748d6b103c446402980521ad289ec5bb269d44e601891d8a26f065ca664d57804e355a358c1910d611a260a08688a2530384a7740a78322029a092c26f02492e6e0708b9a8013065c00451218322544a00cc0730031447e2e194c88d2f050434b457d91a615f288dcfcd1fe5445681f943f26ed443e51388fb038229aa885c0470225312e62584a70946257a625c961095e312a4a8c95105a60b2c47546e98dd228924a8c8ed059e2542607ca25059e303a617cea128e9255e617848d094e255a617c955093630ba4d4c4af092e26a2884ca47179a440e0dc9390a1ff263427488fc994732741e580cb02a6328a87dc58f064543be30a86291c76035ca208cbd18d541de83b9254a1db025402550e99d4242aa872cd0f09c6294a691c5db1a4537966f2835aa1bf2f5c26f8bf4971f4e745c750d9a05e2fd21adcc5706b60082686cd051a192e3e5c78d0ea10f0ba47a54d5b8bb61e043da94a10bf9283e50784e717b5250e27189888c330a1430c861b279612b44a14cab9ab632ac2748ce4a0ef0d1462b8e02a04716344534e7b894e2c2a70dc9d705aa2a2a6fed087139e0b545414d2d894e2c3a5bbca6b05aa2e0a528cb7705aa2942661c8fb05aa24ba5dcc9b509c623ea2cbd4131651163673d85970b1a164c5dc9504962b126c58a4cbb937a4fac4b4458da0461632654ccbb25e62c1a4c1c9830936330a2c6ce7b0b1a165c6fe83771952386a46bcd2d09c23352153c8dd2446235a126c24d054d39ee83b8e7b2047165c2c290229cf7247473d859706ee38ea83bc91d0c52541c2cb837709362c6244fc513240a227c83b83ca8a2b45e48218515193a0d141e5474b88ca14243a5494d97ba129c4a6435783f60d5a66dc3710041298e53184e919b5251e4a3849f095a250286ac4dd1989433686690d513a9435e26b8a42a1ab136c4ec50cd89d2137457a5099a132294c2728a46a133139c2748cca994b426465250c993ba13a457c50c7859e12f25f2cbe5093625225f4cbe909362532688d0c714aa138c68850c789be139c53750bd91f613a44c550bb9d7e04ec6e24ca5999a13a452a4bd58416160a045c1f5011609724d2c589134929165228ca4928f251c2538bd4a16b2afc2c48ac09953129c48c4ca5994a29425aacca916aa289a855ce11189f0d546274ff39fe60ac2502ca0509c613a45e450919282139c474505d8c7a4e8a10dc21b15ee138c4ea4a4589ce13945224dfb894e293a502ca0509c2282a655cd5b14d92bce57984e71bf5201e8488807160d32264ef84e915f52d86289881a946732ac12b45978c5216142cb8a332a3a052a519ca33206e42aa519c5852156165c314814b20ba28cc2cb8c8916c22d8c30787a32142165c5438aed04062ad2644ca8705aa274a5b0c597153d2d666448b590b7e2d82644c5c10b9a322241ec7a31f764c5c17085312119165e2cb85852a3a42d22ccc5d3238d165e85d90ab206a16641cc83930b2e42ac3078585217a2bfc54b883d13c542f682e8b36a177166425784a9137142de1a68c56a16b16642cb8b36a167146440d4a6394c6136c5224b5585aa2d5266dc4dd19b542b630a864ea15742ac57090ab0b322c3a855c4a3094e242a84fc9e305aa2a5a65ec2e124a52d8e84f8cbd0b822d8a84fc5bb0b8e2d8284cc4e709ca2922848c4e709be276a845c4eb1bed421e16782cd139542161be8020a0ef393c2a55069869615aa832c041008a061a830c329277141761ac856aa09f1744910503ba70248127c9c9c70b8224d2744d0dd0aa6114c8404e7b894e386a71dcb0f091a2c6270dcb0b0b1a2c3a6fecdfd1606126c4874dfd891a129c4884af395e613a44eb4dfb89ca27525ccc5d117310f061e08b2e99fb2cac26f8b0a99932cbc26f8b0e997f362456f454fa3da153a64dcc9b09be13845794c9b99362c1a65dc49f27f132d60d894049967536c2014cb183524212655cccf04b1305e60b952519f932a616882d313ed313e1a2802096971724a5446ef8dde313c16782d51695329e00e81fc994b13a46644ca3a95e109464e48399072245a64ec4ed1bed326e26f84e515ed326605e93fe992f07440c04c95807211fa649c2d32a7d324662b8478991f125c257891098af04440104c4f85a61bba618d53f29222932611cb2f095a2472610c42d04f6033a60fcc1f1a5a126c4dc4c1f895a124c4d54bb986ee2ee260ec4a71611306626e8e7a982f126c246899897831714a484bb9962a126c48b4bb5965212b448b4b93940613a45d94a3b85a65432519c9d309d22b7a516d065145a28ca51bd49308c5260630a84f703aa19644c0846305164a04217855293030b5c7ed497b82624f2245dc1f5004121b68468e1b2139206e279881a90930cbc92a481989d648823b9c2d5273d1cfe27a85528c1b0b349cf45459976140c2848c9c8a0f1334904848688a3026427e81828587046417482c31e95058e1748fbb2142058c81c42c38de619a437d816389fe058c161414b82962bc2106ce4b0df213fc0b1c145295d052e6ac860d08a22ad40b1814b0a0e0ba440c820d1476) (q (ReplayFast.packedGroup 6 0xb4c30a85bd1f8a0a1419784dd221d0bd60be858d0c5212bc25382f705ea035c5d189472146125c50382d3114e0ddc2358bd885eb0bdc25684af02fa163417a84bb0c9a545c30b84f30b6a280c5c98bb305a6460a30bd51714162eec5028bc905a616fc30b464d895e126c5048bb705a60d4c8bc8be109ba2fa42dd88a689772e7c4418ba885eb0bdc25684af093605f42c684bb0c9a0bd492a832f0dd2510c5de46e9a4aa0cbc30790430c2a18ac7e28795141a324c5e542f597ea282c5dd82f50b7a0b4c26a8617850a185c1bb8bf68c9b12bc24d8a09176e19342749043178919361698be50b7a229a25dcba5173e2ea45d5925520860ddc197834517422eb444f836b174d0bde253903705ed125e2dd894c88d7433c3c98fbb0f2a41642ef93970c9a451c1db84bb240a2f4a17bc17d15450bd65fa8be3177616f41bb8477286e2fda0bec2f702fa0bd430d858d092e18ac3ca87930df63eec23586e90fef426c48346e992464d842ef83771261125e48482f78b1a0bd40be918b05ee186c315879d0e26129c24b858d0c3618ac3ce87130f263eec17087f724a606e452a4497894e440c4f8446b82fa163430d862b0f263eec87742f7894e2b340bec2f50c361634307817d0dd240dc17b88eb0c561e543cb84972a2e23c481784d508d616d423b881d11f24174a9f898891e317042df8924892f186c2c6862b0f2a23ac30788f1181654fca8b849691e31634475835311e2170481784d508ed23c68bc858d11d6239c49584dd205e16ec7c946e982fa0bd430d858d05ee18ac3ca87930ec63eec81b86e9137e1bda374c8eb0c3616345b586e9205d23ae16982d111cd1ba631587970f2a183c85e8fc5065e45e4235c46b2a7e13744c3446b91ee524447842f7921205f617a861b0b1a12bc256817d08d60b6437484f311d64954a8b85b516b240d417b881d145a0a12475c2f5093612bc256817d08d6163416c86e90c3618ac3ce871311d62d7481a8a3103720c1c65048eb85ea12bc256817d08d6163416c86e911070d4c92a46e98b1a545c5b48c1b06a616d470884d5205e0b4c16889f488d705f425684af05ea186c2c6846b09e616d45a8862b0f2a1bec1018c0688d716345a991750b82135427d86e9050905f625782f50c361634307862b0f2a1d8c81b817d08d64954197881122822d5492a9043068a2dac44f8a630ed511ae81b861b0b1a11ac315879d0e26126c17a888316fa296c0dc83071a61220e4db817d8c5240dc30d858d08d618ac3ce8713095a12bc17a817d16be458c833417d8b1a410c5b5817d16aa4a7486c417d8c3618ac3ca8fc5065e11dc26a817d205e0b4c4fa446b895a12bc17a861b0b1a183c31587950ec611ac92a832f1022220c6278c5288d73144821903718ba1ba4a9f8a2485eb186c2c6846b05ea250c47d85d103ee254431587950f3a1bec389830111d628642dd895a92a3163423582f51286186c476896109ce254414285bb12d923ee4a182f508d616344b488fb1bfe286630d858d0c561e4c7dd87951476463a47dc61b0c561e543b1879b11f623cc2de8557088e23c42e9856122b125a62c6846b05ea250c30d896112d216f447684e71431250e4a18a4f143526fe1978811137d286e30d858d0c561e4c7dd82f5137e250c4dbc61b0b1a45ba4a1c9431317234c4b3d4751cd1250e17a846b0c3616344b3894311f20b4c4c5902f0b7a4dcc4db498b89aa4eac5dc48f991f212a447749438c3618ac3ca860f2086262c50d82d3050a54fc4a14a1ba086262c47c88f109c2286a47ac8f9092623d24b3c8ed12ce25a427185bd1437186c50cc95105090bd62c682f505b2186c315879d0e26286c253846b2206286217aca1b094e18a462582f518d5286e50d8a4f0c36163451a862b0f3a1c4c881861b0b1a28d431587950ec60b6450d846b24aa0cbc4088a1c946b286c51a8a4f91a6380c85b8e68946b12bc8a0858d0c3611ac50d8a350c561e543b1860f149e54fc92a9043065e204462f4a4f8b1a28d431587950ec60b3c92a832f1022304251ad16f144d286e25684a708d6286c63284a7095a293c16981b90b1a288e170922a943712b4257846b0c3616343078a2305b218ac3ca8a1b2a2e303c6438c931469286e30d862b0f3a1c4c50d91031469286e30d8a1b20864e2481784d527564a7250dc2d31435288e25684af08d6186c2c68a2318a1303e1a98e689447410c5118c5d0b7e303c1424497930a125c4b84c0b91ea125c477498b8b7a16fc4c5446b8c3616343149037181618ac3c98fbb231611ac877918f18ce128c65e897e88d7462c605861b0b1a18ac3c98fbb0f2a40dc307918f137e155c7e2846b0f19463e65e899c98cf234c0fb8c6727d9462e30d8c0b0b1a0b64253862b0f263eec81b82e124a630da605cc0b1211319e0869148981740dc2538acc85eb163460582f506ee319a8c1c5bf114d0b6630d862b0f261bc416582d9056e04e491551758b6a31428b7c8491f8945b657e949116452cd659a85c31681458e0dc87f6a2bf234c734911b8652446a6c2cfb91b0a40fa8aece111d420d3488d5159933a28ec47f4cbb84b64dac12e49bf997626fa8aac067215e210c9284d399a724dfc708514f844e095a4e1ca792206270a884d109131945261b78020a28b1b5490e510fa2f2251286bc5c12a75) (ReplayFast.packedGroup 6 0x12a642c891f095224523eec0b915321f744b049b79e62377409b8ed090b312bc2558b30904706c442c4023a812208c01149b1a06e0d82411d0371045263e2828ae688bb107422e49879982322c21c8cac92ff13ec27e836092c337f4453493f927e247a4a6cb6315be2a1c57889d309d20b54453424f85722532011c24f12c2008a4a0c97f12e210e44bc40239282008c3f982b928ea052a4b0c0230572258231ac8f122d90f0e4f1860f164a3d94562430f89d21dca127c0230572250492a830e8047250c011411d931e26e421b898880470f0c1588941004601fc12790b7023a13cc910811100420d242ea44919b1233da1e1c0231282093c024807f28ae008c9bf824f9282495408e423784f247da08ed409061d008e4a08023023a19642798ecf0b5218d44b0814a823b50242d584908047250401182b10222047432c84f31f863b3c11b411d9282008c1588111023a19142e885d3046f440423b411da912047412b8f3f044e26dc18d411d8562044403a802105360a748688d3d023a26c491c90570b59008e4a08a23046e07dc0f585a92036008c92b824f07860b5c4c38961991e2582511c23703ee16a4248c635061f12445c64237a00a08dc0fa81f7061e288c2e99100930f261c576498f886a10ec4c74a2383ea07dc50c85ad1bf2096450dc07527a50c3e4a09021061d27ce156847c8e0b0e3c0a5430f9282495c11b8941061e11ec38284770dee190c87d470583ee28642d68d5903d6288c23b870505ae27cc1c78986861f250437b8454846f07dc4a0824f05360a7450d9257046e082c830423792823fec84b9179144611540958a2504fa36241878fdf046e12469e88490944b45e46ac851b13423e72511c4f90811286e0fb85ad1433195c3184a0b82763ad2504d55b0d1a034c72942379766305411b8c850a12320a503c04706cd24964928f208ad315a40fe4a0581aa41aa11acf3b1c6e08d47a44a038b1a2d0a4dfc9bf063527d6275852493e7362457e49f1a1a2411418e49ef803a044a134c20f0ba209a491049c38cb2154c2a6894b29e2107ca7b832084d3522402183fd04d234f405f914e936f02fc4db49bf8dce0864823845c936f03240ed49b18b060dec2f549a9a23a076a4c3caef15c63f645744975861e1eba4b6c0db039125ae6de8ddf0b5e37624b4c04700920ac24b0c91f09322c6a4a8c41f0a99253627985ad0ace48824a5c0f923f925262ea93b1080523e6421947108f90e3e47c8949073a0e3c6e349499b9a0e447c849459a6614246a348278bb6209a248c945095612444d64945937612646974943908614d41584941a812208a49fcab102322c6a49dcb01077a2c9a498c43519f11b9e06686e6925701d403d8402924b0e4478e4921808a044a47ecad928122d0a47dd01326a923e67cc8dc9072e3e32478c9e1059e2b0a475ce6903ee442c15847af86461ebc18f48e988aa014244fc4f3204a0e8c23b442b932a12bc215481d9a12137452a47df89c2136c2748a60892f18f424b90d5147d1f763ee84e909b627ca3eec9ef09ba2d9a3cec9d909b2275a374c76320b220449f8943a8c9b137426d8a428c2f276c26e8b1c8be33ee49b5903e8b7f439426f84e714d915f603c807525b1096e03c807504b5157e8578db683f307dc2e9911711a607e401044bb903a495224bc5bf186111be27685b486bb15c41a5c34b06ba0082235cd0d1a0a136469d42319ebe08c423e42f791a60d1c73442f58aae50642af42d98afa234c7348f5f046106f68348fcd2a8106d62e78ef72a2905f60be81b51296126c25784a7095a2f9c5df8bdb17f2410c279925506ee2f342da832f18064e0c5fe41b582fa163430d82d912d618ac3c9879d1f761c4c0da899b037a23f416984e726c211aca0741bd82fa0b640da899b093e186c2c6896b0c561e7438987931f761f743ef815b05c24d8498b8419037a503c91580e104ce064483641bd85b205f44b582cb12b106d617a84810c3605f42c682d912d618ac3ce87130f263eec3ee87df206e23f416982f70a4e4e449b09317281e06d40de841904ce1d5c26e846b938e17c445342f792d623f430d858d0c561e74389897527210bd630d817d0b1a0b644b5862b0f2e183ca2089a912fa0bd447e82d32086263417b89bd06a645e44d88bc1138d0bde4c685c921fe41d217ac17d206e510216cc17d0b1a129c16c82f518d2294c0dc82d314450bd616c82f5095a12bc0be861b0b1a0bdc315879d0e2611ac2379103147111be92a832f09e6186c2c6862b0f3a1c4c82183770b6a44244e19383220629ca235c61b0b1a18ac3ce871312ea4e4453642f782fa315463c904306ee13cc92a8c6118fe16d419782f685b3129c0be858d206e31a416c8c3485ef4e0c63e42f5894e126c0be861b0b1a31b467f862b0f3a1c4c81b910314b905f62c6817d05ea24ec17b846b129211bc474909105a6125a237c941094624f44a3862901ae11bc25d8497892e229a25dc4d909ca251449f8e650a2611346f481750a9511be49d82d118ce2482235c2f502fa0bdc4a0893b0b1a11ac47482d308dd11ae17a817d05ee250449d858d0c2a155c2de8fc50c5611bc7e3832f06721e5416881eb127e416488a892085ef05f417a893b0b1a0bdca8b893f0b7e40dc47482d31d4d0bde0be82f5127616344a4903711d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3e7da898687071844309899886b707741ad437985aa0b445154365837606e463d435b8c2231dc6b5434b8b8650821a4c5c50b8633ba191c9bb037e25ba18fc4e319b10c7685b8858862718449be430b924a36aa16cc87b1f3d09fe673849f1999093e2538982844f265427384d911ed075e30e88be8097190c18c81828047008c025865900ce02fc05e80ef01e239da050d0490641012e050804a822f089c12a40a18046019c05e80f101de02fc73b80230572190c47c8b6e8097250c011c0230096130c011804b0142457c0258a190142008c08b801b003e02ec0638ea1078a16b40a583670a79045e02580230142045c0a7c8bb1fe5045e0118b6f09f6043c67d40a18142195c025863081430284011804b22ba2dba05cd11f13350286050804b14322dba050c023009634e2028c5172925008e028865900964c4c05c80231f8607dc2d68d591246053a011c0b900a219640258023262601fc127831d0646075c94f8e6501421b9c67981171fca07ec9cc845904fd045e32c86e713e2329c1c181d726261b9c08b9522849f012c028865912ea01fc02580b900a2008c84b90d10cb24c4c18f80f529860a8c732827b014233cc1278fe503f6252c13fd0850b560e3c65f424faa460b620a7c361029d02e605c804b0562014432c824f1d9e23ac23a8e68849f01440258659056202e47e193130b5a3564491910b029d02e602582b100a21964011931300fe09fc18e8323253e409c82581d71cca028492a80b91fca15c42b78fe10b7216143738459049d02e62d6814b1ab202e213fc04b00a219644ba804b05624ecc868913300fe014432c802326260c7c90180f51cca0a8c050827b24aa33cc089801d0706548c2c18fe50b0a2db44a5824f8616093c13f8cbe8617513c24840518096286402842fb9e821b9450f41bd94ee351c62390c7180101465b780510096008c27c82fb061616ac7b5834b037a02848b341bd80460c2c7b58111037a22e427c8349194e0de4189920b01220f121a5c4f905f6008c1589517022202841ad8379062623ec78c89be8627100420186410ba62524860430b86fa0d6a17dc07f0ba64b22028c04b143201420dacf5b1e9e192c7ab405196de115402581b50b56014415886cb0626052c050838e80a306d42d5805105f6547495e82ad216e15ba17dc1b50b56012c22a86cb0296315c194838e85b344cc17d41b5809601440da82b106160d2c16c92bd06250d2e22a814b071e25a4880430b8562008c2d682d903f64af484241b580a2044469e804b08aa008c0da837d18ae0d94405807b1b1106d6011837d0fde315a028cb6f0096014480986e70635014622a804b036a0ac418581f7029610d4028430b80960ac403f830b0b560bec189cfcd28fa19147af430b80960ac4011845506160df40508fcd0e090c2e15880230b5a07ec84241b580960c2c0da807e86170ab422a804b0046315c1be85ab065215bc38241b580f202ec0618a3303b64f9a050c96927a5012e0258023014206d47e0834b0cb2075427e85530a9a0c2c28c83128697028402581b51f8219640118463104619640ea84fd0aa615341fd83138a26056473040a1809602841898315036a13dc2a9854d01f208c620f8458836b012c15c903716dd028602582b9206e0284a1a8b6e8143012c22a81d509ee1964231854d0362107ca7b404b81420c4c18a81b5009608c439f82ab05721b640da423187ea0fca025c1b5009615ac0da80a1062a0ae41188fc30ba6471c5b7430b87f60fe48f4423180960ae425780a1036a107418a82b9004608c432385b907ce356478c920524aa052c185827f894610ac1a54231883a028407c86d0801303fc00441b5855206d413f804b01420c5418987f3057215b43228553055608c45b7427f8096028415c827f02961ec41b08e0309511ec60a5931f0a7909fe3f9827f06c20ca462b427f80960ae425781b5a63e0282025c2a90fe60ae413f81b501420aac3f9827f0462161415c80230b5642140258567008647a4a4484d516da25341a5830a8097083c510804a8db346945b7453d944a0e7c1c983991bb512be6ac8a2502950c2e58884a5123d0bee653838281430aa4050427f857216b2134c8ad11663a6a050c96112aa3f944aa89610572008c05082ab1c0615bc134856d16da08943fa86451386530c73287dd14061634127c13d1bfa24ec5588b45158e0ba43d840a18b0a25544b086590fe60ae401185ab049e15ec2bf837f01420c2c0eb81cf22d2033c24382890a7a3b3c11240a192c2008c4aa865905720bf419082d72172121c27f851905f602fc13f826901422db44e184d5095e19bc57844af895e0d2c3eb86d911fa2d141cd894f0c42209a127c24f24a925564b082b90b5a356432c89551f863f041558e030296288c1ff83fb1449288e0a58225017302e42574955857235642d689610cb225541b08a2303ae052c9478a25944a0e541c68de2944b37741cd8fac94470d846ac85ad064242e419a814b1bba3b4409d891f0946243a4aac961124746148809254895f248c5bc84a5126d0d2e49184a3095e229c1668954836b0d2c0da49b98b7a16ec59b42318ac608c221ac9b9086a10ec57f49b9965e10dc57b496185722dbc01182ab248611e43218961064245a424381a52809258685c8cb5090d216623b86450ae1) (ReplayFast.packedGroup 6 0xc3e8288abe847b252c68a423981ae33b209ec313050901fe2c68239027a008c11e807f21560ddc1a3860f219e1e541d685cb061e54ec313430f95ee0c3c4ed43ad80460ddc24943478c2a035c307862b0f2a0d1c1d68cd310ba27721d6d29d19c62ddc1d64347970624bc24a8b7c847b04f411c8c9b01ae008c1a38589059a255209ec62900fe08f481a813c847b008c06b8b6b047214ac2c48597047a260457f423d81ae165c86787950ec62dac1f0823d0c4615921f0c4e50bfd08f606b8597219e1e543968b6b068e08f41f08623867217fe4c08b0e87c30f8421794348b2f433c3ca8af3068e1dcc70d84a711c914ae06b8a910a56035c2cb8bd70b56294452288a68b2f14ac06b85970bfe1fd42d5cfdb05d216aa2ffc52b0b2e035c45382cd0b572604622459781ae291445384a7198516261bb8b728473035c31495070b12035c2cb802300fe42ac10d8b6b219e0d1c3cd866b0b560b544ee89db13aa277c86182390bfe427a2d5c903095a2a3a2cbc5890c5240d403f813c8b13035c31495071952035c5b590cf0f3619ac2c485ab0c46165c19c84a7108e24622cbcaff0b2e2bea311cb0b0b2e2c3a2d5cb33166e165e9ae87712775162603f8629027914ae06b8b6a897b25442a944979956291ca378c2883ff00fc0ff43ad8b9a229a1abc60f0c56125c14242f7993a45e41958ca2849f260c127848d13090ad61d6854884af0ba4a43422d8a5617ea107c1ab019d035e06b951b041e05f41d1802283ff095c995858a837b035c10780d7037a0bdc01141bd8c52035c469947511d5035e0ff81bd185e18a42c6817d00460ddc06b879928824c8c4ab41ff837a30bc2c686150c561e5437d905903fe129c5518a8b1572080c58641ff9236240c48c891d045a241a0dec1bd0c5204f40be802326b216aa0dec07f02f904f609e81bd02fa183c6fe82b5068e2dac3d183570b12164c25e8ac5155e183c31f87030cda185417481ff25a512f6011860f06ee42d44ef8aab097a058c59043578c1e18fc381866d0f46185455f8aa913ba12f41749521163e058c0ff42b5804618e426a8af3219211dc1978377108e32220ffc5d70b0a120415a82b703fe15dc35285831cf50d1e30a90cf050a1e543a5939f1dd906f60be88fb00460d4c42c413d8b2e0d1c1ab862305f638a45b8813d0c7e1c0c336942f037a1ec447a82e9217e42740a284ff0c0a0c22311cc391876123c4ae460589d613321abc3470b2e0d5c011907716e20bec302861110ed181667487a30c0a06f40b186f08c0b257461d849518850d5e2cb8b9d05e604ac15d893e868f165c1a3813d05f6181401183570c4523de17492d2868f165c1a386048e972a442e68af88b2f23dc3a588f702fa008c83b859691ef05f447d834780460d1c42c47b1933e340c8438bde8e972bcc5b58dfd0f62229a378cbeb129e12545fd460585e60aec15086048b2f2dac6fe821b0b2d18163308b9d1ee106f649281bd14ee29a45098a5f149618441748c62837b50bc0de86110f461bc43028beb0e962fca302c2e9097a23dc15b41bd837a30046a389450c0a0ba40a38e6a927f24fc75f48fb96da18542c68af311f5266e54784df151526564dc8b34860b171c18246d98db2210a2d5c5cf0b5615b228ec0bd0a3907a684a81e8930f4d5c24348f991f2247c58d8495166125d648e8439121925be1698e188b574d0c2d549699a0204645ee424d821e13ec79e824d017a056464b424da56e3842020c0410499258668784391995255655c849f1579253617b85ab2a39252e25389bc929325642538c3492832d242568dfa92773104256895a925b186c9674925924a29a426d8a4a924b13a426e8ce08b431684a8e47d7a05a45e43eb9242920331041678a6e86af0d5c66d48fd8b8e170c54848f597d6123c4a746238c462d0c59f8b1b16222d142ac84610c263efa475c2bb11d5189e47a84ad0c4d1be60df86f88c4f126c52c46238c4e2fac3118c048c4f18943138d3491f737f4142449391f612b4249892891f724b424d8b7a91f3504c589849b12291e763ce84dd09ce2c1236cd0dd0db2017a283c4f10a0d22b64568a2b059e304a47bcd29023226ca45fd40b0cc522ce21488bc8b37163c2cd8552915b0b4c1658a1e90ef353c69984951381047608e8940892f426498087950f2e125a118c877284608c4368487b80ca39fa43bc889019638d2411c03f022520767ff8c568627181c18945798aaa15e2405c42f0dd1202640e84e709b2299a3facbd709ca2f2a3f7c4df18791b6e2e4863e8923202450b436586ca1b6c0e08a7086f30de42488b568fbb1844a94449186f2124236dc96f06ca28aa30ccc5917861bac51e430185961dac31f870b0e060c020f1c0990686078a173c2e7028604e46cd42e79b5a04ec75542698c8a11e2099c2690db604cc1734597983e165c2c986188faf0d1462b47b1982e164c71d47999c762722382c5db19ed1b962758b6486470c8c480456b8a8a15aa36cc4530aa51b461c481d90aa515ae74a8f2d1e0a1e646e9453d8a7a0ba41708c088a7b2e5416d8ba08a734dec2044517873a3e82257c0cd26e10fe668e8d1a86930d241fc8d5c894714e417489a31819124616989fc8857375c7d283911f510fe62e185c919f1095ea9e825687e7514416d82e1172d0f16426821710ed)) (q (ReplayFast.packedGroup 6 0x137c569444b8a721152204c5c30b962a5a032c00700ca08ec74343c1921a0ce448743ad970e24dc0dd89fc872f0d0c9bb438f8bb6193c2ca86cc86cf1774898431f8f3e3d8218cc7d91be10bae2ee92e4857b401465c840885270e3c6aa89311981094e3ef825284ff239426e891284a70af4149831e849f01e403a8258849b0d9c50386c8845702e40be41f5a1d636ea05cc58d027a07d4028822b0172073e32c84f704a6130a05cc13d206e07d402881eb04fe18548678fc70f2a155c3b181eb04fe15940e7824d1a1e258425680b8849b127c19c8ce4845707d4028813d045608f627b81d520ca19643d782af28ee027c02083ac845707d409e822b299e0932115c55b16d60bac1e0822b049d07d6314813d047a45cc0118ceb06120e5c46a83191f721ffc0fa807922910e5e04c84fd004649840c18077072e0dbc0a7423d827a008c11e83e18cb207543f6423da19e1e4c3ca813d004633ac09e8fbb0df618a4468894706122554306820305d22e3c11e90388787176c929882710161ed21d6d049277d048e88684052246048a1cbc5d309fa47a41578fb88627190419042eb8c52331c175422ba19e1e6c335879520b21854a51413d82fa163409e4163869e495209ec13d0046410c09e81630456433c3cd85d30ac20e5c86787950b7a18441898d1128de2b12189c819101251bc1894397827a058c11590cf0f36174c2b089e2845704f40b189e122e6008c82185bf219e1e545618ecd1681058e86787931f761e5409e83d10c22156c5c4839700460e2c0b1822b07862a5c2ed83ad1eca3b945a643ada6b6433c3cd866b0bb617ec20886150f263eec929819d27ea0994072879520b2488c7e28611075a44fc271872928de20cc34943c3a19e1e543b1822b1dfa155c0b18023072e156c5c487931f761e6c33590590c2a18441e18f650a162a5c2ed935b27ea37b42fd850d01ca20cc0f392c0878704f4293838b0ab62e241e88a97075b18547e290cf0f3619ac3ca90590bb64d6c9fa85fb227e03942088715225508ae54a816380460e5c2ad8b89219e1e543b1813d05aa54340b185571dfa08ac8218b0e82c70e5c86787950ee613742ad8b8905aa5434308953b00461e4c09e83ad07862994687816317f10f0e26a80230cb211341e182e90cde13fc91d43c3941e14545f743ada08630d2115c6150bb608aa1cbd0cf0f2a1bec4e7839713c2080c4e6439793f2279c99189fa85ef185c27193ac827b156c1d682f705ea07ac09e863b0ab60eb41cb86110c2a433c7e387950aae125a09ec55b05ea07ac1cb83e1078604f21f0c55b19d90f0e17a81eb266632aa1d6c58d05ea07ac2e483970c2a4b442ab89e120a230fc2568958872f0e5c17b817d00460e5c3078ced075a41dc3eb8855112a1fc4863886a875b0e5c17a81eb19da18547e385571996129c4c6439782fa16341cb861b0b920bd40f592d10c56155c3ca87630aca0cbc19c83ad027a495452982cf18690eb692a9098872f008c17a81eb0b92185486792d10f2a155c3b188630aca41dc19c8bda86af25ec15b43478bae534a0ffc1ff19750c3e19c847285ef164c57f42f580a205f213fc5c90b8609fa15ec7df14810a4e26b864c8457170411542578cb2153a11cc61f118d059e2dd93bc81430c9c35a4029872e00a203fd0c51cc101462c680230472035c02890e900fe028486787950ec620442ab8ced0f263eec3cd866b20b2185464d88a707821aec9298167057a2ada050c23900a201fc01190e9049d01fe01190e901ae33b486787950ec601fc32c81d5014220449de92fb04ae0a4ca9c849b19a90a4e61b8bdd12d20ba449642579c2650d47ed88a308960b5c28c8a368143008c87480d719da260468f84a7138d014606b823919da433c3ca90590ec61e6c03f80510526095c17a88110ac24fd435d832f0c8219141458215014211f217ac0d719da014465588f1114d095e17b8256814309542c5858f01410a4e67690cf0f263eec3cd866b0f2a41643b1861505264e5445382f50aae204492986bb02ce0af461242f5a72a433c3ca862912823b3461f849f1869093e9fb8b2c839f354424f8d1e80a3035c67680230c2a01fc32c824f0516073c279851500a20bd4940842f1ee6154c214916a85eb13cc86787950ec60bd41a340518cb242cc40d86cb00a1073e14580d719da433c3cd866b0046185414981cf26a64fd41ab85dd28820ddc4a482cf14f1093e32c80d719da433c3ca90590f2e008c03f860f049e13cc28a8e030b36095410a830f01ae33b41e14347938e126c69b424f81ae33b4867879b0cd61e5482c87630f2e008c30a86290526073c1ab834704aa0eb4a2085571022059c12743ada41e01d4676914906ee010c2d383b5085e2e14478434781ae33b482c860f042a0c3e35d8634839f1964867879520b213ac81d94410aae4ef49ad85db0b62073c27f83b7099d0a4e86787950ec6183c652830f052641446249539186d0a4e53d953914a9095e86787931f761e543078293114e240449d946f1422095c5334313986e129c4ad430f949251bc61541678bb6059a11cc58d0472035c5da423d89fe141a11cc23901ae2be211cc0d7047208f481a830f157e4144506932314e50c3e53a9051188908f611c80d7047a26042d58bfe847b08e406b823d061e283453a93231439) (ReplayFast.packedGroup 6 0x1672091c5bf04f6048a2dfd35f0ffd16f61cd8d668b434da40ac459b9ae2547a0f6c62103d915c606d906c8ad700dc8c3853e8a371324a68406580ca21ea282c0712395126635f86ad0d821a8c0808b4f029a120425c851a875b03fc1c7c4bf226d0d1e2c6914686430b0438187bd19ea167208cc1191e9619a437a84ff0e1a4d8c2a642ef89ee48142898a570a9108e60fb80d6844f0ba42ce41ed84060ba499041cb8b7616349fa41b7959222644e9409780460aea049c1cb012e537c0f681b70126025c15782bb0046089c87481b303960c84853864104ba537c32c84991c1608ec4684227836606dc04982bb03960c8432090a7012e0abc12e94df0cb2126470581ed04760eb409e81bd13ee06ec5c141ed82723af204bd0a70366025c9048e2d025606dc04982bb03960c84057865900460ea424288b6839706dc04982bb0046429c0d990cb012e072c904812b23aa38b41bb82ef118106de09f81391d1a537c75f4093812604fc7468843075618ca049c0930b0a429c0d9862f0caa195c40180af210202fc10580930b0a06dc31790a70366195432b8803015e420406080bf0bd6160a049c1b70126168c11341e583ca07b4a9941b7a14e06dc15581cb8366072c04b41b7847219543178239036606dc2a583ab108646bc04b423983661c1c401422780ce210c05e8127012f04e409f8e668127050c09f81391baa3a5ca6f8ec881170ae44828909120e024c045828b21a2438c1a38582811708e41c78093204a245448b82b91212241c165890501162444282875d1c961ed43fd849b1f722432045c23901260ae43e2911105e60ddc1be837f121600841c7862f0c82190c12e808b08f2429c0218097044d024e11c838f122e184415c8909120e0b2c48286210f8a44442ba85a30266247424085c3210a15ac1458093090e13fc98b86690f6a1edc37d86f50d4a407a049c905022a049c15b80c90de6045c3b580430126135423f85a68ad70b2c3108e7121c6159627f870d25ce121a1c7c59f2a3508e615c8909120e24143e2911105e6240c11c859f0ade0a8448e93d300860a44719903c84730ae48888907120624241658905122e18442e5838f122a25bc472856521d2243c1bb84df047224422b2c6110572444448485cb12de23944859037093b1274487438f922e0ae488889050c42509c701890b121e247419b838f1235158e0248043197515866e584bf1b49154609c813b1b5d153e2e188be8a8b2f7c26f8bfa8a7b16f43088eb9280e1e2c19781eb0eea445228bc5a1004510061a98e10870f40141c3943d0801126609c813f02863acc74194df1b6910ae2bd9292870b1284570438384fa242a1bdc40f07a61e92182c02b00ae549c06d8f0a85d722d4457934b0bd90a264f68289026a04fc6ca428993da362c6c7426985d62472099c02305760e1409982a90b3e166a099c131206e0aa4099422788b20cd47d185171b9d04ce0118545055604c4095858900460aec2c2862d026625fc4d8864711aa0ffc0c381b3044e126407d856112c6327c2a785db060904ce4108023055604c42c4812b070a0aec316944d044e13dc2bd857f118a0bcc09990ed11aa454c010822506f60a24914921104630fec2a9413389ee1754099841d0d9e2dd422c413389ee4014a718549071210a42928381113600745d7813301f610ac64f85db0ac104ce30681330a7904c61548130844f0bcc838856282630aac01182bb026218bc321865508f22082098c2ab044e04c4a38847b104104c6011822702560aec31682ab05e62084011924304d2471c28d813108aa126407d89a1023a3e9a113c023057616fc1c2857f00460aec1558e03025618b41c2859f0b0a0bcc11886ef0bfe2e24112856b0c8a17542a8842f07ce0fec84586dd09320e0c07d82270aca3a7c4b145518e7e1b442a48e4f0aa2508c6f793488ad7008c095864711b213d424c90050c2d08c601185ab0ad615c43228231200a37da2b8ccbb01da4a3a2b5d005211608c43228cbb0ad6152c214942327160e022b5c6d521b6453a2b2c60d1c5a159447f45638c1a242a2a2c571057514e6066912e870b158c00f83848263077483885e10ad61514179851b0a7248247638e9502623cb22b5d07105e615aa24cc2f30c1a1264251427f84fe21b230bc903120e241448689131d76246a306cd93028204d46cd456b83ba146c2b545ff95c2242c2478ae28b7f019c0db80bd018203bc2a589f529c516c619a8fa48b13210c85380670b1202f407784f12491158ea1e85628b5719547e145a791ca139c48745638ac60aac2d345718ae218ba2d3c47b00460aec41085a92049166e9e1856c8b2f02f40a94563a87a158a2b8c6551041158e15482ab0ac60e1c01182bb0b2e15c43228821249615222cbc6410c5a15ca2c4d0a724a2019a29cc97711de14e40a389528acb239c68588ec8ac7158c23f4561933a122c4d5454f924e122c4944539927a25e44af89530df223ba16cc5e50a36350416c452b80c63fa464a43c5878a238212cd22d21ce096228ccc271e6a3ce42fb8f168a2b24744818291121114367188edf1c62388c73a450ba15e100a283c4ef20ad133e2ee9160893f27941678ac6893718445a544979a42137c6a944939662137c588447d88fa2c1c26c8b1c88fb135ca0a42059076081489e4473959a))) (q (q (ReplayFast.packedGroup 6 0x3b9c2ce91db11260594114823b1d0a3cec0228b8b03fa0c942ad8ee08b3b02f40778db700ba160e0948a0a863702f405f80c1243a38dc0798f5507ba02ec94a8f4d01de36dc10281d10636224a294c4b90b390c6e9048a0a83a302fc205405d81e63d54240805d1ea20c6c2948db72a4e19c433b867b0d3e1c54361873b090a3ad40e88b4f1e9e3b9ca9581991d0a160c7848d65097213242ced2eb1ea5160e29b917d06f6056c2a2d31b1ea514a618d805d1ea212040798f5501a202f407380ef1c6e3c242428eb50a6e14a434086830d461b0c5a787491dce056c0a9452981e63d548d3815b02be4bbc773431b863603bc2c18f08863736dc2428a0a80bb12040798f5500ba02dc05a8413081e3d6c7a9912d090a3ad4824831b1b6e282c294431b9e9e081407880ef074a0c6c83845299eb208140798f55018202f405f80bb1b6e14a4784921d252a38dc7a680250bf23a94205c229045e102a294cdb701e63d5429b84970ce219dc34f86c3169e45f43698ee6892f36dc102910680bb412402e42dda2d23c220e8c1d11e120634240820501e63d54068878f000a0bcc17e852883a3120410280c1017a02fc90e8e371bc219c434f91d51d6a2d3c773929f03a24d9a02ec0c1017e02ec7a7805d1c6e0b7478480ef252a3d3413285450332125a2a2cdb7004a01b410280d10d190b767a781b305ba36dc078831b05ba36dc0788f4d05fe09940c7805d1c6e03cc7aa85370a8a160e09c84968a8b01b43e88a0485bb063c02e8e3700da120410280f31eaa034402680250a6e050c29482090ce219dc34f87210d860b745ad917d25463b9c0ad920d1d6901760798f5501ce03ac0748db71e9a3c2417f818f00b914a629b8143226a0822283c40f1ea5137e6db80bd1ef6282a24bc4851d69124e1e883d529ae3d4a248c1551dcd11ce77394f91ea50c8623983211ea511ce0778db7004a03cc7aa8411040a359c0798f5501820f441ee93c71ea10a0e1e883dd1ea20cac141446d8902498a220c6751b7503e610280f31eaa034421e83d507a638dc7a880eb1e9a099c97880f91eb50c866db802501e63d54208820507aa359a102c32104090f0e0278eb4864303cc7aa839b1b6e03c47a683991eb20e347a8912d1eb6099c209838b01de3c2429b80e71c6e01b42fb80d1017a480475a804f02720634220906d07aa11ac7a9420581e63d541cd8db701de3c2429b80f10a96412418d84911e9d03dea388f5081e703b40798e371b6e0c8472282051eb603cc6db80f707070e541cf8f5101f344b47ac40f7840a3d6c07b8f0901f206440c78f5707b23d3a07cc6730cfe03cc6db80f71e1203b471b80f91e9a02fc1c18e8502d2485c50a83c2881708847a4438388160e0a235c15b02be4b0c773444f912608a4117822384463d22205c2051eb602ec196840b25d218cc578814b08932e2c06b440b865a08147ad844f05050e0e339867f01e636dc0768e3701f23d347a9838307423d441eb92131dba199c114855b20563cea1c1cf530cee1b0c339867f064203cc6db80f71e1203b471b80f91e9a02f41c1852716b645f44b68aef1dce056c148815524264814a7a8f50870708147ad80f301ee102c784838315ce12142988f56881710ac57186331e290c860798db701ee050c7844205840a3d4407c8f4d04ce03cc6db804d01da38dc012806d01ee3c240688395041219c41908f5708320644390432181a203e407980ed1c6e03dc78482051ea236dc0128395041219cc33f8f4d017e0c84773815f142a020c1e1d0a51e910c86339867f0ce208147a880f91e9a099c0798db7009a03b471b802500da03dc78480d1064244a43908f4f031a3ad41e183d71ea613246b043c3810a056c94f4321817a02fc05d84171ea6223c2648449202d0816a7a83a101f23d3413380f31b6e03b471b802500da03dc7848143040a480475a8321082e3d4c1f18fd50a261152190c18d01a22232102c0f31b6e03dc7848143090203e47a68267009a03b471b806d01a23d5c2988419032241b43ab815b02be12e44c38ee683c3049c3d641618aae0264205842f040905160a283c30c7218f4664816108e6078416d82170bb60c82234c62505c2177473743c3993611a405c83c308da11ac86f446d892611b21e1c469017211b41e18493a6b2008a1e1c3c30bb61782236c4690bfe058466494cb19f911ae0a2850705d211a485687b507861bec1014469a812124a160c5db0c7218f4160859d0e06181c3de92528787352c26f8d1483c32cb426f8b0c82c32af426f8ab8828b05140f08c9b133607e423e8161017211aa0a2c47d03c211b405c84970aae0f0c23e854505d2188431b863d0b06051485f86fd0e061de43de8469207214a4689458388fa135431c8b6f061213441bb83b720b62cfa236cc9b133607e423e883908d9141e3f78c32845b18e42ed822d278911f64cd8c9b03c2141c23e446d9a32137c6a743c39872137c62141e1933611f464d81f903c20f0c26f8b08878707e459441e18bfe201c64d86390c6e18f466491110786137c55e8621165a155c2ed925306421ed410a87630f1a40fc23681e08787201c64d84d5258e444466485ff0ba618e431e8ab90c42048c58685db07860c842c28587042a33f43ff90d10b0517fe55184df154d178668b84df1a9916fe2ab86390c7a) (ReplayFast.packedGroup 6 0x3e609484831d6903d6047904301e60d4c1bb86332a0e3d62079cf5500363d441da91791fc23d4c1e989890a6e14bc7848f57034a3844a8c40f1a10236da077d0051ea503a6a9383d3064e3a8c339408f8002023c8cf80e901de3d4c1c58f51064e119c00d8477233638dc01883d706761c7c33d8de1011903be04780eb8002106c22d40e9811e000464640e7864e0cea047c0010dee0d3c22e408d875236da017c9a7134a26b200dc02f1e12006c6db91691415006e00d8f5500a70ea4029403ba1ba3c2200dc01b214e006c0178f0900763a1401f81791b6e023400080e70342044c92a81da811b006c0178f090002023c2c7817907fa0ffc96d81a11415006e046801b01cf282c6db401b80363d44060c0012301028e3258f5a811f0504742408d805e0b7201dc1411b6d006e000801b07160e440338db6803738dc1ee832f085e00bc784801b0076023c8e7808c811f36dc047822903ea47fa047c02f1e12473c7a780891b6e013406c806d0002023c0ad91a70cfa0a8c12f87210332065475a92091dcd023e0178f09239e3d3c0448db7009a0f7406c806d0002023c39987310e460a8c12f827504f61c8408d8f491eb606547ab8de70a8a3b9a047c7a50a4e26a2046cf4f00ee01e403d8ee71e92100c15f886a8077006c6db8f4d1c6e11041ee86810e6a1df401a8229045e088c7ad401b9c6e0f740188087003600ec01c8f3b1d0a02347ac855d011e3d3433381ef0d02005ca55408f87ba00c40178f090112023c38d84710681023e1ee80d9005e3c243408735234e10f40ad81650a4e0db4773408d80023812044c41308223d6ca458f56810f000402f405d87ba1d7a017c02f027e3a12029c00100cd00be0a18db72102000605e8087000238dc07381e1000238dc0738db7009a03ac7a680531eae021c784819101e63d54299805d0822081406880bd220e19c433b867b0d861cec0ac81c90f423b9c14782488003014c7ab80871e1203cc7aa853308220814068806d011a10f439987310e6e19fc361808f22420214000802f004a029c79d8db7203a3d341468088811f021c784805d017a056c0af8490811b03cc7aa83dd1ea201740798f5501820f441ea86b31ea5021e06080bd017e487407a8e371e9a102c0468681017a02fc060921d1c6e03bc6db802500ba03cc7aa80d123fe39f40438f511ea60f44359408d811a3a1405e80bf0182487471b80ef1b6e081433a81411bc1023602e80531eae35947738197055a02f405f80c1243a38dc03680ef1b6e009407a8f4d01e63d540298f57082208140688f3b1b76282411d867304ce19fc7ad8e7d010e0a0c7a9405d80a603cc7aa84b900ba023477384cd0c8a13bc0478e3702be05947848e8501ea3d340518045008e3cec12e8f5104760f7454440a3897201740468ee7011e38dc0b28e8500a652bc0ad8112811f014c25c808d099a13bc3228ee700ba056c0748f0902ba3a1405182ad03fd023602e815b0b2d01760798f5500a63d5c297808d1e1203bc02e8e3700a60c847ab408d81e63d540298f570822034405e85330322049c75a808d0a221d6c36281390389023602984831ead017605e812701e63d540298f5701d23c2429980e701a23ad43d687490d8219d424b4053840a03cc7aa80d100ba0c6c78485e100a63d440478db709be0c1401586710ce619dc355867f0d86023477380f1234e529c0e28e370a4e03ac28e8f4d09720bfc0a68f4f02021672078c05d284603c471b831b1e120234773815d1d0a00fc0298f51011e137c10280f31b6e0c1433887151eaa02ec25c92eb1ea60cb4010408d80a63d4410280f30636023c26f8db7060a19c438a808d1eaa02f40aa931b0a5103c60298f51040a03cc18d808f09be36dc18286710e2a02347848f55017a057c2358ee71ea6055425c92ea811f023418d8f09017a039c71b849301f102360298f5100ba0c6c78485e1040a03cc7aa80d102b6023407880e71e9a38dc1ee91a70d061a1c361873b006a3d6c1ec8f4f05fe14dc0e3408d811a3b9c0ad80531ea2017418d8f090bc208140798f5501a236dc26f83050056476c3388677294e38dc35586c301d607147a6852705fe14747a784b9025a05340808eb4811b056c0298f5100ba0c6c78485e1040a03cc7aa80d1017e07446db84df009a0c148ed86751c6e03ac046808f1e9a08844478f491ea6103c79b41d182b603e60298f5100ba0c6c78485e1040a03cc7aa80d1017a03c40738f4d1c6e00c41ee91a703a21a0c34286870d86199439d80351eb60f647a782ff04ca071c14b843302520f0c3d9405380a636dc0738e3706363c2405e80f902b6124e0af81531dcd03e60298db701f20ca424940f981e63d5407c831b1e1201742f0853700a636dc0738e3701e23d340e891b88bc3063c0c68f4f0b3b04b475a449381ce38dc05d802f292a3cea07cc31b1e12017405e813902523ad2029c31b1e1203cc7aa80bd00a6013426f84931d6a063429b84970ce219dc33d86c30e7645f407c8f5308d600460088e3681f303cc7aa80d100e6103c07c87208b071c3c773449380ba02f4097431b80ba02f40778db70b060c6c7a880bb018202fc94a8f4d017a487471b80ef1b6e03cc7aa8493040a02fc2058892863702ec06080bf252a3d3405e921d1c6e03bc6db820501e63d5406883dd0636)) (q (ReplayFast.packedGroup 6 0x110a023c0171ea200ee000804722ad00c67eb8f50802f005c06980d5007636da017c41d0e11005e0ad8001002e3ad401780f11dce00c4002852700360e5402291391bc20f447a986770d862d6c78493191cca3f82017c1731e12005c75a803102b60014293801b005e0f4404286830d8607140c8818f1eae3d3c242812c805f05cc78480770062056c00285270036000401780850cfa1a0c38a86c3038a02d40c8818f1eae3d3c214888f13d246fc7a987d52aa900be1ee83d71eaa00bc7a940178062056c00285270036005c24084831eae023c0b98f090e921afc33f808507a20f5c4478f52811f10a4018815b000a149c00d8ee70326040404783d10155023e7738101032610a4002803102b6149c00d808f0157021433e86830d561b0c0a68749097245ac784408f87ae02069c08f52802f00c40ad801b002e1a0c8d380851eaa0f441eb8f531fc212e40178ee70326081a017c41d02b6000444781731eae3c24353808d08b1005e0ad80050a4e006c80786c3169e1d2477381731e11001600d808f071600140558f51016e005c0ad802f07a20fa471b8031011a01166f080d323ad00be00280eb016d005e05b80050002005c1f4858a802f000407881c71eb238dc047838b0036378433986c701a602ac7a88031005e044c0228f3b11ca15740f981f10102005c77040b781563d4400090811b6e00ac047838b01ea07d471b8001016e42046db80ab1ea23d4c19386710cee1c54361815f035e06840d38f571e123b9ca5a865f02b60f442c5415f83ea38dc01788230002001405b9081015610740fa8e371b6e3d440ad81791e121a9c0af8f5683eb071c7ac8001005e4204055808f1b6e3d447a983270716006c89c80d307ae056c770855d12423cea0e3c005074e023a0aac25f019d02de002808f074e3d4c0558f51011e0e2c7ac80b7007e00e40228e371b6e3cec2ae8edc816f00bc05b84810c660c2205bc005011e0ea475a8f53005e36dc05b811281eb36dc00d805a816f02ac7a8802b011e0e2c00d815b227238dc0bc81771e123b9c7d88208815700141d0808e800b3d5400285371e1245a407a8f51011e02ac0b881de81573ad40478f5501ea3d4400285371e1202ac0e38f5708520554240944481570e2c00d80b70156104c218843301123d6c7a683a51b6e37ac33c8665089e0a548b88e36800b03d47a88f55011e00148b48eb503ea103c7a983a300f63d640448f4d0bf22cba0fac1c71eae00140fa8481085251120fac00502ab071c7ab81a501ea3d447aa808f003600041d183a508523d646db817101be033c12f8d8d24063b9a002c0f51ea2023c1d280f51ea2011c002815483df0f441f68f53081e046c21e40059b6e3d5478481c71eae03d47a8808f0716006c0ad81e11c6e05dc773818b2342001424c8eb483c3038c00d80251bc219cc33b867f0d86021493c8b5b07a211ca002c15b1b6e071c7ab8f55011e0e2c00d81771dce062c8d086c10d7e19d43568209000a053425c9014838f3d5400081e102b642046db81c71e1206448d541c7838e07468b48eb4838f07840ad8f55082214bc047838b0036066c24181ef1b6e071c34f81d102423c24002869083df03d47a883a5011d078607a8f51008e05520e3c38b0036071a0efc3a31eb10746241819b00361a7c3a9821d0a223b9c25c8d64838f037c338910482ab00bc089411ba2261cd207acf55003600040aa8f570a5e104407a8f09210236dca9386a70cf6056c39d81290f4903d6000811b02aa3d5c7aa80f51d6a120c208852f0036065c10e86a90eb6144425c84bf19e63d4a07ac0010342420407a415582aa3c2486e800102aa3c240d28f5501eb36dc07a81da82bf121429141559eaa14dc00d8914825300041e883dd0b1638da07ac01b02b605e407a411b9dce05cc17140f5a3b638da077c5ad1ab23d62047c02f16de00bc41080ef0c52023c7a8801b0002120431886571fda3d541c681291b6e549c33886770d3e1d1c25a8537090a3c2475a81a5169e077c0b98ee681df18a400080ef0c6219043218657023612047ab808f1ea2006c000802b072a03d478481550a5e3d542258219007e05e437641558036023c7a8839512f103d6298927d041103be0178820811f00bc885802f008e0ca41b190f309fa0d440178047223643ca031c7d512f900be00d808f1eaa00bc03180ef12f103ce2408483070210a47ab40ef81de0ca40478f5502aa36dc01780f31d6a018c00d80010a6e14bc7848f57085206941c0848101ea3b9c5a7900f0cee378471b817903b503d60b992ee81df05546db808f1eaa00bc0798eb500c6119c00d8f5122f2549c338869f01de14dc0738f09090203d2077c01b2a4e19ec39d86770e8e12c41bd848101dd055601781298002523a031c001071a0e6c7a88db7008e018a079c02f011e3d5400080f3071a0e641cd8f511eb236dc23a852a81e7023c7aa802f02523d5c29780f2825348048bc90148237523c6db40f5969e359477340f3803625e2073c5370a5e3c247ab84291ff900be017808f20860e2c7aa8467003600041d583a31b6e3d448bc8e110056549c7f0858b0ce63d4c6c4871901cd00be7ac808f1eaa006c82180f306a603d41d28633005e0dd408d85370a5e3c24a228f56823726d44dd8593183d00be7ac801b117a22cc01780cb1eae) (q (ReplayFast.packedGroup 6 0x38dc7a88395008a056c0b481651e123b9c99291ed06223d347a7844f014501560028e851b6e006c02a844d07c6459c7a8839508e225ca02ac52709fe00147428db7004e006c02a86710cee1a7c3a38d991d6a01a47a8839508e212c42408fe124c61812034c001074227aa00ac129015604a46db801500d201240028e851eaa00b400d804507aa51647a94069802a03040348db7003602ac3c84069845201f40008069252208d20afc3d115de01741b090050872012424080d7096904a6060801480bb0cac91b8fe0802b3d547a8838d1eaa3d4400d80051d0a469c340869901b211c48c9801500b902de03d80051d0a00b400d8de1008a0f447f0851b097202dc77340699b6e3cec00d92711e9900f61c58001007a01a4094403d87160cac000815f1fc2131c01e89eb1ea900f6217838b000a02ac23c803d06c5057e1c5800107c601a4055412d80da0014742801b000203f40cd907b28ce097c3508ec10cfe46b478441299b6e04a41c5812d07c602aa096cf6b065640140008fe11cca52bc2668c8d06c60d843228f550092538406b829282530e2c802800107363d547ea83e30992399422b40b7800a3a140b280ff0ce219cc355867f029a001474281650002065c0ca8f571e9e10943a7929b016d042e0028e8501fa05a4016801b232a526a07cc0051d0a057407f801b01f2464c6db810b1ea1046e000907f0836001474286af22f6046c7a6914304f21e9a08dc0051d0a03fc0c586af029a12e400d80e1038a149c0758531202a3d5a089c01b04f60a1c7a680cd1e9d042e195803d075e48fa07cc0051d0a062c3938f5501d6036ca5a86891eae52e47a840eb8316001474280ff1d6a03ac6db80db1aae1a243578f51029a12e47ea40eb800a3ad474280ff00363f5c7a891930d2a1a7c5a784811fa503360709150802f000400b9181002e0ca42938f55000a3a1400d8db7004e037c0758381019610340668f59073a212c07740cd9eaa005c19480eb200a3d4c07a8db701be001474280270a4e006c0668ff91dd61cd2066c0171cc63d5419480eb200a3d4c07a93b71eb650f41c08429019a00042fb8f4d01f2042c1b080d70b3e1c12085c4f51b620af207cc32900860da41b184f504ae0a9207ac3d107aa0d8c0218e3681e30ca4075838108523d5c0658f551b6e0e6c07c8ae281d73d546db80df000a3a140138527003600041c583a300ae3d6480d86710cee19ec0b8869f0d861cec07580ef081a104c0678f5b0b1a09ec7ac8f4d0bf22d12077c1710002110c97885f31e9a084c7ad40eb8a4e001474280871eae152c6cc81a11d69021e0028e85003606bc0d281ab1d6a3c24773815d0e9100eea93911906f5005e0028e85002e3ad407e8f511eaa006c01d80819b6e549c339905f021500ee7a88f55071a00147428471003625cc1d58f59203616344cf4017a6323d447aa838d000a3a1423880330a9610a40d7801709ee060429284b90992232c7a940179e123d440028e8508e20014742801b24c623cc0ae8ee6800b001400b803b1ea202047aa812924aa4bd46db8087104638da040c03b000a03ac92a803b1ea2005c97a8db7072a01840408f0881d7107401d8f51002e0014293801b0cee1d1c07580f10702120492a92f51b6e0e5425a8017000a4c4c15681bd01dd03c601d8017000a49544f740eb8ce61c6401d8f51002e0014000838b075211341d38db70b163d6480d802b1c6e03ac192832d06e23d4c1eb8cf1067903ae1d38f5902e2001480d844d00763d445c58f3b0ade0bd42ae8b38810300ec7a88017000a006c00095271bc23d5471b8547276a3f0c2c540618056082201dc061007636da030c017000a01847aa83a12626442c040951701dd02061d0841d00021162030c0611c6e021c1e883d50101021e00d839b1bc219ec39d86770d86034c00b80050a4e10f42088413081e3d5c7ad8f53263601ec2278ee71e9a2d6c0448f0880c3005c00d8d5f1eaa00ec6db80df0736046c00b8d5f1eaa00042c580050a4e037c1cd8046807f006c1c583a51b6e037c0f740258036242a00bc0050a4e006c0ad80171c6e00fc0bc81771e123b9c0c580251ea201847aa80e3038a1b0433a9527010e36da030c0251ea2005c71b81791e1205dc773818b000a056c293801b00c236dc01580db038a1b0433a839500ad018600b8e37007e00040304025802e38dc0008025010b0fdc042408f9fae36da012c001004a46046db4025802e38dc0bc8f0902ee3b9c0c580050a4e006c0ad8f5501c607143608675004a441a023c3d107da141c21e402587363d5200bc00502b6149c00b8f51008e36dc0478f09004a3d541cd80d3003637840f086771eae1b0c7cd4025811e3c240238db7002e3d44002815b0002009404240b79e9228547a6408587424a3a012c02501a60f441fa80850a7e1a0c7ab86c32969023e02380171ea2056c0028173039a0754773808f03a102ae7aa839b1b6d023e00d8193011e15047ab821d0d421ab4a7d84b9097e3f547a9408f8202064c6db80d3009a01b4293801b1eaa023c7ac80b70d3e02ac090840f09023d4c1d19004816f3d546db801b0ce20e6c6f040ab8326006c34f86ab0e4241cc939825f05ca0bc47a7408f83260094069801b073a01146f083d107aa19c433d8f530d561ceca7d84b90d663b642068f5b0be6) (ReplayFast.packedGroup 6 0x461c7ac83a91fd614ec79d857308fe1f92020c0111ea60c9c0028e8508e200cc19f833b0aba0f440208f3a802700447a98073031e09cc02c8db7064e001474284710066006c844868b243e1a6438d90930d7a0cec1e883d71c6e00dc907926502b608a406691931e9a004c95082011e910166026839501b6413403040479eae00447a980051d0a00040d88047083e49bc7a480811ea200cc238832700b236dc026839501b6018433886730cea1c5438c833b07ae38dc03a91bf1eb6141498e818b031a12e47738d611d6901660028e8501023d442388f5700223d4c00d800100b23d6c8d891bf1c6e01dc1eb8ee3010703fc7734059800a3a140408f5100663d5c0d88001008e107c9378f49036600447a9826d00b2470403b80751dce05fc16f8e370f7e0f5c3d5405980223d4c7a485af1ea200047a680830766420c79d92690dbe1ca48a5805881073d347a88f59072617d41d48aee8103011c0478f5703620004023841f24de3d240088f5300e60014742801b01b602041c18f5b29ea52e4136848128ba3ad2040c0db000a3a140138f5703620004023841f24de3d2410486730cfe020471b81690106285411482371e990206339905f0ce21b5c0028e85004e06c4000841f24de3d240088f53003601d487e8d5f237e08a40ad8f5b0402004c08340479eae00447a980051d0a006c0008f5500d2038c29b8e3700ea46fc7ad80811b6e009c01d839b041221447a886710cf617dc02186d70e763d34023809f254201041148f491e76079c100408180d238dc7aa853701c63d5c01e800100ea46fc7ad81b100223d4c2148081019e49bc12f82791e923d342d985f70e7202843ac8f510bc60ca41d291bc8103004400091b1036249bc3ea4069800a3a140b4801480bb05c400085f90be63d346108f5a808b36dc01ec38b215d005e0648f551b6e037c0268001002e3d3c0cc803d0112450ca6a8f48807b3d647aa801b1e9a17e448e40179eb23d5400d82871eb617cc48e4011800a00f471b8045006e00447a883ed074a0172008c01702b60cb4211804500d23b9c0088f57032e001474280ff007a38dc00d91930d2a1aac0a684b907920fa47aa868f014d005e01e8e37008a00dc0088f5700d23b9c0028e850036000404e83e907da459c7aa8f51071a14bc2388081096212dc24084830c52005c75a88df1fee05747844081800a3a1407f801b0e86417c8c9815d014d01160088f57007a38dc1db8045105a3d52008c0051d0a01a477380ff007a38dc000801107d20fb41f783f11eaa3d440408099013636dc06f80a30d2d029e7fa8f088137004401e8e37010202640028e8507da3d44238803307d23d541c6916707e20fbc1e880691dce03fc00d809b1e76029c8c98a2f0d3a0eac38f8f590aba0d02053c0051d0a0004051409b802200f471b80810132001474283f107de01a47738001212e41e404d80a382ba3c240d292da81373d3401e8e3700220fa47aa8f590bf2020404c80051d0a0fb47a8847122ce2952040c0051d0a00f471b801107da3d44238803307d23d541c683d100d23b9c07f801b0002020404d815b23261a7438f83410ab607f4002803d1c6e00441f68f5100023a140348ee701fe0f441f48f550102026c0ad801b232600cc1c684710d3a1c7c19d832500f63fca040c0051d0a006c01b80808023004400e93e4802300447a88425000a3a140348ee701fe00f471b801b000202740ad91930d2a1aac0518f09079a12e40a6819303a1028e0028e8500d23b9c07f801b23261a640c5868f1eaa02ac0d780ea802300f40084069825a01a47aa803d1c6e0edc0028e85003614bc05b80d302ea3c240c8832d01c6071436086a31b323ad40d380a71ea20fb405183ca814f038c297801b0322071436086990d7a01ec1db80051d0a0004392800b001a028c0aa80a681a702dc01e8e37076e01a47aa8045000a3a1490783ed1ea2459c23889d6816f00f471b83b700d23d54022852f08220014742801b02b6483c1e883ed1ea200cc238838d016e10f439a871b0e8a0d0409e84b6816f01a47aa803d1c6e056c00280e504863d32022cdb701be0112034c03d105a38da01ec00500fa00f478480691eae02dc773931b2422368205bc03d1e1201a47ab80051d0a05a400a80ff031603ac0d780ab0d321c9407c8f510d7e3f543568fce81571b0408d403d876e03640558f571b6e00f47588ee6807b0cb406980051d0a059434480b7007a3d4206cc05301823d4421180051d0a3d5400a83dd02b6059477381291d6a0364096ceb11ead036606c8411090604b20afceb1090d04a60cf931b20063fdca3f923a80d30edc05580051d0a00b400d800101aa06440b48531237600541e883a900d102ae6db80d3008901a62118458808b3d4c03d80051d0a36dc013804d003600040228f55073614bc20880570ce219dc33d869f0e8e1cec6cc843d1d6a0f4405180691ea211c425884811fc212e49218055019e097c287801711521c82051c4231ea501a60228f550a5e36dc1cd841100360014742802700ae19ec39d843d07a219dc3a386b30972490c0af8db71eaa0e6c0028e850036009c02b86710d3e366475a80550cf61cec297841101de077a02ac0051d0a06840d385831e1101166db80010836015422d80051d0a009c00d800107a20fa41f283e307ce))))) (q (q (q (ReplayFast.packedGroup 6 0x519c5a7819b1dce3d5c21480171d8100b606080531eaa00447a980051d0a006c7a88033064e0e341e984710676232c38e84b90e8e00b41d58f590b1a12dc25985270902039a016c0051d0a3d440088f5300a63d541e98471071a00b42858c80805b001423d401980163c240088f53000a3a1400d802701be00ec02b8f510cf61cec21e83d107aa32bc71b4013800201dc8df8011218a1f52005c01300d238dc0058f510086286a005c019002601a471b800b1eaa14cc0088f53003600ec2af40198016004c7aa853301c600447a98415000a3a141c580191ea200cc19383d3087a1cd438d94b080330e2c00980691c6e002c7aa8533032200147428001074a36dc01b803f02b64862009c01900223d4c0098f51001610540c8807300b236dc7e880131ea200447a980051d0a11c4005803d1dce011403984150322006402c8db7005a010425c935727aa011c1c98f5903663ef49084047803625ca022c0111ea601cc0098f51001610540c8801900b20232020c0111ea601cc0098f51001610540c8801900b236dc1d480051d0a00447a9800b00263d4401e8ee700e610540c8801900b236dc1938001005a11b435887550e460efc20e914a807b03fc0ae84bf0e4a46246c1401980020064240803d1b6e0ea48d1403d84be002c01e8045071600147428001083a0e9c7ac8d9902e23ad402080ce808b004c022404180223d4c0d394c500a900660548013003236dc0208db7008b3d4400580051d0a006c2988471072a25e45e889728083001474280131ea200cc005801b0716015c33b87470a6249b200cc3a900823ad400584ff00220014742801901fe3b9c6b08c6f241900660208eb5008a3d347f58f3b016602a40098f51001606440088f53000a3a1400d8001008e3d24135826d03ce3d3c7ad8019229a1084361807700ea149c70a81c4808f010475a80451e9a097c03c80471eb609cc7a781ad22b5011e0088f53001610540028e85080a10840d385271dce05741c740458002099413082671e9e3d247ad8079229901060028e85293600f46db810b216238da01ed00f0cee001432e8e848027001474280131d6a00f4a4d900f0cee3f5c32e8db6807b1204a7a401380263f5c6db803d1dce01dc0d3804d00223d4c0058415032201cc00d80010a6210740aa8570807b36dc0028e8500223d4c00584bf066100de0138031841242a48be4013800a3a140ad81691abe38da005c0111ea600147428f570016103c20b8f551eb6004c0188db7004e0824338869f006e3d441d0920106523ad4079949a806f3d5c0088f530016103c7aa84171eb6004c0028e85006236dc01382090cee1b0c33987190ce21b5c05a840d000211c4193833b07a20f5c1dd83b91c6e1c3c03a8ee7035609dc06784051e92044c7a6815b24d2333c79d40319eae00447a9800b081e3d541d48fd71ea24754016c0051d0a11c40088f5300363ad407e90af00c238da009c00107160e0c6db8fd71ea20e4c7ac950b25d1002e0098f5b00160e0c6db802d00d200f471b402d80263d6c00583831b6e00c40098f5b00160e0c6db838b1eae0e4c7ac803d085638dc240848502163ad2005c0131eb6011c7a7818f1eae00447a98073000a3a14000800b1b6e009c06d8209013a19cc33b826504d619fc3618f4d04ee00b404381ab1c6e14dc77382451eaa057434490fd1ea1002e0098f5b008e3d3c7ab80111ea600147428001006e002c020826504d63d3413b901d03563cec77380ff02ba01149568fd71eb23d442ae83270e4a0cfc38f869c808b00147428f5700263d6c00080471e9e00dc005804104d609dc0d58ee702ba03fc0c78f5500d21a3c04d8e3680173d5c0088f53000a3a14027800b1d6a01147aa80691c6e02247a8847107a60202022c04f1d6a001474294b907523d4423d8471111500de7ab842d03660014742801b01c603540708f551c6e3d3403a8037080a3ef48c381ab1eb245dc7eb856b1e7615cc8578f512562157410f8471133101067ab80131eb610b40238f4f031e00447a98073000a3a1400d80010d161c8433f86bd005a38dc03a804102ba3b9c0d580cf04f63d3417f81c90a4e14dc7e88f548083063c0088f5300e61a2c33f87210d7a00b471b90890e36006c83680cd2342149c7a68f5508423ef41d78f5900823d42016c18f000a3a1400d816900d2485c06681c304523d3417e829e8027011c7a7818f00223d4c03980051d0a09cc0098f51008a38dc01680d500d20214047809d809a027a042c0051d0a011471b816901aa004c7a880471e9e09cc0c78f5700223d4c039838b010a36dc02690891aae480475a40858716004c07b404580263d4404e804500020e6c0428f54813b011c7a78273031e00447a98073000a3a1404e8db7009a009c06d809fa09a082204ec01301373d44044c3a5215d004e0238f4f04e6063c0088f5300e60014742801b065e11c402c8db70026013c0058eb500c238dc01e808107a20f4c9078f5527aa0ea4445408180223d4c19380051d0a00cc00d833b0e2e1c7438a869b077e042425c815b02ba4d5c773406187ae3b8a009c0111ea601cc0238f4f031e09cc02c8db7000a3a14009803d1c6e03541eb95310d15004e0088f5300e6011c7a7818f04e601646db80051d0a11c41978f570026038c06a80e11eaa38dc7a680371f7a) (ReplayFast.packedGroup 6 0x47422a8c2f2812241447289090ff6077416982e11ada4232043c915010e12a400a85b508de191448987e11232140c04487b51eea0102044c087122a247c3078239206e239448190d71235021e654891e810b08e4481404d9236021448880410b0e0f442aa85d9010e24544ba8299227a0cbc1de804c810f0f442ad865509e6409492a8785056a0cbc289836b1225021602085870aaa021432a85dd010e244c8bc832f26160a643b0842f1f761db47b9408789b61194284845f1eea1ed43b1874d09823d82042c3d1008224544ba80851226140422f4085a2f20cbc412404da2f2244a020c04d15b60104557404d809a50245a2404d809a308a01ac19f0069020e2e7835c81031394187406985a201a203ac5bb1ab500e601c86d880d3171c1204063855a0c7202ec5bb104d013e0248568809b2abc0268adb0083010448e404d809a130c0278b45009a075432c80b9012e2cdc3f680d7047208f2027c04d0572130a026c91d28122d146968b45009a04f459b404d968a01342c690ce809b08e454b81bd0c1e278c3cb802715fe13e41ac89f2808301040278b0e808301040264055894a0052027c04f0372278c0e09035165d013e02a8b2f009e2c3c5628063059608342818b2480ab015427f8e4b05962b1202ac05d163201545878041894e2d1425280410029015617e881b0caa0152031c899206e278a02ecac500b72ec4819893880ab05f45a2404f89422cba026c48f1631004e1668012808300140208b2f113e509c587804d00164d82026d427167a40942c28005166e0b843da87bd0ec61c4c3c38aff09ea1134a1281b32512002c5a08a970ba61ba2020c91d05c2010444c89e3206e12845874041923a2cdc30884ff0a062c942439209099a4aac2788aff19da11144f1401580aa008c564804115d201340f58aef153e1f4c3108015204a16149c78aec802b016c81b801512150136577804f15be01340208ae90b862a7c310802315921f4c02e8aed0bb64b4c1658ab4809f013c543804100b62a7c310802315921f4c574903f042a348c576404f953e008c56482d105224e6c576404d80b6139481b8ae08083008c564805515de2a7c0278aeb009a2a1c020806185a211a2026c05b009a2a7c5778c2f15c2008c564805d03f2174456f84e50b8a0c0455a405d80b618443098ae9185e2b8202dca9f00462b244e9805b15ce06fc31082e100ba2b8c0db8565272101764e9805b15ce008c564898f1131016e48580550caa008c56489d305a6016c57084f300ba2b8c54f87d30231017602d8ae109e6015401189d3159206e432a82d3216638d427f8e4b153d016e01189d315920154082848f15c6109c5728a9f02da2ad202bc4790c8618ba02acaf100a7008c0be404f8b3e01349e194e0809b2a7c3108aef009a008c0fb8ac900822a1c170946c809b176c57640478c4a17741708318808b0ba400c404195de401c564402785aa009a01fc59f2a3900f67b087630f021d847dd85c30bba4cf44128f75211e0bb42fe403b8bfa51243bf403582ea4512002c5a5000900ce2cf862e805b1f0c7b140298b82229a013c4e90b9a198a012cfff1921006e2ed84fd0ba6058200cc21705824ad200bc2170b7d002e005913a802715642ef8012802b0e1457340138b82085c113401186de3f32005c5dd0bb62cea002c62f0c8215b41548632800300447a9801300023d441d0832907463d547ac8171000a0f5471b80430041001600d802d1b6e004c1c580051d0a009c0008f5107423d5406f80570cf61cec0088f53081e0e8c7ac800b1e1210f421f852f1eae069402e400180260e2c0028e85005a36dc013801b000219cc02d4001800a3a14238801b005a36dc0088f53064e004c013838b01d23d541d38f5900523cec0058f0900021c6482f833b07a20f5c71b8ccf02b605d40419192802700b46db80131ea20e540124013805a36dc00d832900261204a7a83811eaa10a47ab80f107360062009c015002e3d540168db700360e6c0098f57003314bc4bc4013802e3d540168db70736004c00a832900163c240088f53000a006c00081a512e2076ca0d80f4802700b46db80171eaa037c0088f53002644b47ad8417000a3a14013800b1e12006c00083d10736015c33d873b006a10f47a6852f1eae0694214914300c5005600b802d01e2005c0058f09002200147429205003238dc00a815b02ca16447734019800a00cc29380171eaa00447a98013225a3d6c20b800b1e123a141ff801902b605ec0ba85431dce0eb47ab40198a4e00b46db839b003100ce00b8f55002644b47ad832900223d4c0028e03262603d4731836101ae1c1467c40178002107422c8001083a002c78483f5244d004e0168db700023d6400b8f5500663ad401d8e37073e001474280fd005a36dc00d8de10ce21a7c0908b4f2a56066c7738f4f1eae004c576403b87ee4a3a019c41d1eb205c40028e85005a36dc013800b1e1200447a98073003600040d09201073e45947ab825f082a00cc7a7819d036a10147a680dd111900ce20e8f5902e2002c7848011000245343a787d515d9005e7ac80051d0a00b46db802700163c240088f530036103c06f839d00ae19ec39d80171d6a068490080ef0a5e3d5a00bc01b005a36dc7ac839d000a3a1401380df00ae19c434f8675085e05c40058f090002)) (q (ReplayFast.packedGroup 6 0x3ac420140b78bca01cc03683eb07fe460472c8e5f000e361c72485f702822712018d44d0caa00c405b80d501ba1fb41f581731c4102de018810f289a01cc0368071011a0d841f583ff044a3902046c567204900c608780b70062005404684a5101900c627b80b722aa513432a84f70a4e056c039806d01ba036c0b9855307ce00c472b83951b0d037627b81790461036e037806d1c3e35ec06cc395002902de27b8655284e035422687ed1afe40941c4817320aa02dc2148e2105de0dbc1e740d58caa13dc744838b021a149c0ad80d901aa05cc2a68eb1006103662c7906281ab4e047104031800602b4039806d1c5e00c46c340d3905e188432840cfa81220aa048c07300da01c41ef92312469021e7db877b294900960129255069a17448c2857d0041009625d8cf300be0024701802505e6052c048925507ee05f45ce82bb291e37141cd8f82804b00242e984f3080e14fc2798487257e0094004c00900be1e0c043903724aa0772043c2bb0012017c3c18087206e49540674087801240dc02f8d69010e4e9c92a80d515d23944069813d0b92186206ac05f274e495422a80d8810f021c7158009206e017c78f80d51e420f5406980d99e421e0c1c68f1c81ab017c491845481a72ba409e8c8a8013034c243805f08f640dc92180871c06034c09380cb27f61acc2439209019e068415d82df1cf23c847918e2b1db6002478f40d39c06021c81b848101a606bc0d281ab03620aec16f80cf1cf238ac76d8f1b1d5204d450090f481a7380c9219402810f40dc90780d30b1e162c05e82bb024e021a069c2bb1c0640dc02f920f03ba034c067814b061603b48cf40d383ba483c90c80bd024e034a02ec62100b9034e6c8804c819f033409e8c7680bf033c1aa8353206e1f5c06a80bb0186017c09386cb01a602ec06181d9024e0aec13e87e7027a1f6a06acc4f019d034e44f9404819f11ec15684770c8a11ec12d8111229102ce059804c819b0d9419140b38aa202ca060c1a5200102d605a91a8816f0e9c65940b5a0824792059cd9f02863ab200ec0b3003a516a059c47b1d6e121a00ec01d28aa049a03fc25d00fe0952055c32f09aa11dc0a240a99da6377c09b8f32814701043fd851881432a241488aca806b00d40ba8e4e811f18448bf408b8b4a5472044c4e51899021e13e804c810b10bc27f8996809b023c48f9409009a241404580890082023404289170b86021c30889091236155c29e863f12061c0c3fb408b81422454026814509ae022a044c041010a245c2c9891f281224242ca8015014202342e1804d010e184448d8089045233ac23e876b0165022648d907d0082021448b8593123e502448486111206241c16d80170111028605080ab00820284a048909011a021448b804d120e246c83e801b05b6240c00b8232811b0104026890d0146246c0548915011a40dc0438085122e170c30886630eca243c1e0883f1e860054a13891881532434054891b008224240438085122e126c059c7b527d62412054d40901450236046804c8147021448b80410b8601340438611123e164c867879509361dac48a84e5206a243a046c4e509b6243c045d4cf1225013602080a32812022c3fd89090082021448b85c3009a169c47286110dd62412045c0410146022c04640a3810a245c2e1804d0b4e021c051891e8117021448b80410b8601342d3890f010e02a448f80b3284e005419b9313015618443d48741201241bc0f5860b0f82022a059c04d0b4e010404289170b86021c308891928422412055c585204902a604289170b86021c051c593114d01360428917027a247c051804d004624244828041002a021448b859505c218843188655122a10ec02e891a814724140268133004624244728087010a245c30880410b860b84310896f122a13cc32a8b6104fd0136051804d0152247c15c89050082021448b85c312122394043861106961bac48c94270ff502a6042813d122d029e2e18040809b021448b804d027a247a026c085122e18cc2d189192086013448640a391ca13a4821890c810f021c050c91f011f02141158916810f50240474085810e0214011808f92120b2c4834087810a021c020808f123e08e448182d505a2239448481d50cb2246c2c68166813f13dc767408f8b4a0282042c09f010a2444047891f010e1234441890e813f023c48f80410472008c28a81cb1235023e047890d0b9e021c27a809f010a02842cf838681434094043409f8b4a4092047c0870caa0214488808f121e122c00a809d8b4a18ba047c087008217141e8861f0caa3bfc00a8437011e133c48c859f2049023e04384f309fe14247b988891226106c6bc4085810e010404288832a2e005448684370b8a023c48f90250b0a167c48c81d70137241c1748904811f021c92a834d1c061f142244085811e243c042809b121a1394811891e8137246c047891f0b1a021c042804120fa229c0e583470b4e0a2c16b81f908c61452042c91f0082171c042408f921e184c020809b011e16ec48d409b810e195448784e50b4e136448682ef1225023e04390250b3e246400280150082023c2178437121a13d44c984ff0c3a0d9a047c087204a167c48c858504d10226481891b256a241a043c915010e001400a808909390236a0489088113021c77f89152a2e243402085c509c2) (ReplayFast.packedGroup 6 0x3562c3804681a710d400a405983d22182001c00300b1033e0018766816f000c83d40b1809a365c6d440ad89ee1522052c2890099024625791f8811b244c2558b1c80e701cc0dd81b918e101ce4b281bf135d01c657a8339160901be6a194271a7501b69f98a8c806f171c0df953b006d01ae20f820e8023303c2008011205a1f2c42687f9118622941e287ce802348f41a9917906a601ac008885880d70d4c0358fcd10b101ae1a9925506e20aac16c406994fe176c53e403d800600f201bc70b060d00be30991b68007000c01780370c56163400140378c2a000a017c79520b200bc1538795000608e437d887500d200dc417406980de01c416682c6806f01bc03882c8805f1e5482c807300e248d440f4003819e2014001802f03721f0a017c00305a601bc036802f02de05ac26e84e702062054921880c805f1ae438887fd2722000e00187e8801f06e4026400d8c221b6a003c611266d000e41580cf000e003c006807300da01c4179806b000620d442782e11ece395443a82911ef209d48784003801a003c03582f300de01cc036807124820b6c37f87031e0639546bb86e30f7a05dc0ba8e911e52000c6f98037005d000e037807124821c043a8807309fe000c42f84c518de216a001c4ff00de01c492087010ea21bfc37186fd0dea0b6c0ad80730c42000c42284c518de2102001c0a5000601b40388069011a0514296846706ad023695a88dc80d701bc039883710ce220442982cd05d242fc38087030ea21ef4262903910fe13fc637400f801a01bc00784ff00d620dc4338853059a42fc8708df280d7003c27f800d00de01b4038802f1002490432886ff0c421b8c01bc06910c900be037807101a620d2007c00d001e01c401b806b005e01b472181751e1e023443381c10f990236038806b006e0234179885305d23da2046c00d00d600bc0368071006e390c0ba8f0f011a0b6c058408d908a20dc0e087c680d70034037807100d6211441b883524821bec3858e010f8d01ae035807300da01c4046886710ea01a43708fbb0ede341c438408d801a003c035806f00e20b3416286fb0e161bfc3ba86e30e06024404680ac816301bc03882cd058a1bfc371806d00d20102056c06d00e223740348884812301cc038852d0606221c91a8884811b01cc03885c10b6e180c31f406b80d60b8487b406b90a60b6c4274037801a0892018c5dd008100be006822500de01c477a8d63001a36cc779852f001f01bc036807111022af442292410dfe1b8c03488cc801b01ac01780311c4201b403980711c82003472a919d13d10036039803100da00bc006800f1cbd0036035800d005e00c4710807300da32c472a8037090201cc0368e211ac2383c0388e410bde0294058807300da15d42c081251c7100de017806d00e600c47108cb11caa00346b08e0f006e396c241808c801f00dc007406b801a00bc0188e2101960562018c00d005e00c46b18fe10ffe43e40ac4031801a4d7c9b4922d0b4200dc017806f00da38940188e26806f003401780370356069471084511fc100de00694028063192c70e400f8c96396a006c00d005e003c278806b08a206147108d85078e00da007c06b0246174c0a88259001e0f1c45d85f0801f01cc0368e551cbe192c324800f0bb602b4443400f80de01c443886511109003681b84f1005e01bc0368071006202440078e1727b2003470e400fa06e00c4048802f00e601b40388151270239049168e55001b003400780ad85b621d2048c14500de01c444b8abd160e23342e282cb2482184c8cc4031910e00c4440408d90fa0b6c4374037855e053a018c00f10f100be037807300e200bc44088c9119a2af491a92e3248100be04c800d001e221c43a806f00e2490437f872f005e489481b88b109421f8a017c0990019003e037807300da01c41ef872b21420244438924111090036037807300e221e4450889d246a1ddc381924110d1001e0ad80cf014a0034056806f00e601c4293865509ee001c46a944d001e092c0188ef102ee05d47458f0d01b6154c1c5813f006e07146df86c1075e1a643928f6c801f195446a800f27023822007c03100e601b4a2682471c92195446a84f7045202342a685492a1e0734a468e5f014a003c039806d083a00bca5d8e5d203238e2046c06d00e600c4710944d048e3924114852702b606ac3dd8e55173638bc0e9854104ee396472f80338bee0102018c65511aa4e02003c65502b6513401880b70066089400383f107f642bc1ff809501aa2244514400789ee056c0368187000e391c704929701b900cea2680310baa40dc046865500663dac0ad80df24ca036c06a40df8bca01cc03680071cae397c23883f881b713dc32a817529c612f4814408d811a0d8205bc0cf006213dc32a80b701b64f8c06f80e321fa50ca071c4f700e601b40c3800703a646046c381410f85037e32a94f906564e142a440db819e02dc81b8031289a13dc03680db030a001c904806d01be383409a87c281bf11c440640dd814a003403680711b021a5c71f40db82b60294006806f00e2499406d817501aa4c3c7368eef0d2e368a06dc4f729c60e9c81240d5814a0034037807301b502dea138031289a13dc32a815b014a00340378073089a1fb46bf915303a602dc06a817507e2429c06dcda71ce61a5c78340d5830a))) (q (q (ReplayFast.packedGroup 6 0x6ac02880ff089a499407580b9025e029207fc4c32812025a07ac1031c050176059805c802b0e6c00a40f18b2a0052077c4b90a4103ae25c815881cf12e40ab400d89a2003206dc4d3001903561e3800c819b132400640b98a260032059c4ed001902c6275800c80233bfc00840a9a0ba20f2038c6110a9d01a612683608033036c16d86010031016e28b811c802f016c00b80ed09d203bc08c80b90c7a013407882c30165016e05c90430046005c026809f01da022c041805b00fd005e05c80710976003426e80d5007e02a403580cd004a02c407382db00d2005a066c0b9019a410c01140cd819a01c206ac0b900e249541ac80cd8dca0462059c0b309d202a205cc0ed09ce01b2038c0d500d6176c07a81452086008c06680ff285201c405c40d581d6138c06a407189c601c2066c023019900fe01f8b38802300fc0084069807e01a2066c03f0199047601f8b3e823700fc24f4119807e2492089c03f1159043601f8378821700fc1494109807e2e42083c03f069103fe01f93a481fb00fc17d40f9807e198207bc03f173903d601f8ce881e700fc47140f1807e2f3a077c03f19ad03b601f89e481d700fc53f40e7807e27f2072c03f17bd038e01f8b3081bf00fc41440d7807e2de206ac03f1aa902e601f8bfa816700fc61640b1807e28aa054c03f143d027e01f8ac6811b00fc580408b807e2c6a042c03f1531020e01f8adc80ff00fc5584071807e284a036c03f162101ae01f8b4280a73f2404f8b06807f00fc256804c807f05f4029822b008201ac59482390c2a2a3c2e3806d007e276c10d82d50b1a0a1201fc06b04562ca401f8ca880db410c654406b809a08ac0358239162a08ac11c8053009a017c60e406b8b1a014c020804d045601ac54888fd219e1e543cb806d13ba40d460e406d8456183c16a80272a1a2be48218b0880d7035c0fd8fe500d6130c0ea9435055e5072035c61500a6220c0268b6d15e60a142538e1a80bb132c00640518cb213dc02890a7007251da028c05100d6075423190b901610146035846328120b5c8b9806d0b0a073c0289435085e0104558805d168501b603884f700d60754a048463217245cc059858d206a01b2038c06b08c6228c27b802303aa0f649108fe321720134a1a845305120abc81a807f06d201044db85f5015101ae14d829d1c26075427b922104a2060ca1a806b114501b682780de80c3196c2cc40459f1e3e2c25f8efa807f1004029403d89de0032014c0931e3500360148083001a2c7c0228029007a00fc54682d101cd01160028028807b2a9401e82fd1642010484785dd0f7219ac022806d00c22a32022c02903f254740458af50b0a1f2400a403d963e0036552800d0c2201045468abb008a2c8a006c041001a170c17086210c222c8c2ed92d305962aea006c00d206e135401e8029028a19547f88af4807b003401e84e5160a0f442ad8e1121d226c201ec813008217241e8800d0452188481b8071010a00f455d861105961dac3d18eb90de642840434085960a00a42c29025163a01f6250804c80e712ac00a4029964e05f459380b9163e2aec0148b270b1a433c3ca86fb00e62e046a4820317e100a6593858d001a01f45918b270b1a433c3c98fbb0f3619ac0398b1d151a08b4014407d8cb207540b38b2280e708e4593406f886e0052023c337002900de308834a801b03c4a04807d006e03c44ec804700de1844a13800d154a2b445468b1d05c2172c4b7406f80de2fb2023c0f1001a01f4039862f0b0a011c0208ad1154a2c8406a8a8c808f2dfc6398d451a86011c5f6407381e2195403e80e3163e0bdc042400d81e200dc0729427281200342e9857d00e6299c5f88c751a7e236c1bb8d2680e700dc0068073103a087a039c08d0b8603c40729409006e509c308814513b201cc56886eb15490396078940901e2023400680e3010a16ac17b408d80fa2c7a006c07d001a2c7a037c575281201bc63988db06ee3492006c00d01e2502407190cd010b18440208ad1154a0d2c590400d81e200dca13825315ea03c401b942701c60034389808313b22c747038aa481075024568403781ca2c9c01b8015160a12940264037806e1614041802300fa27645468b1f15a22a9402685cb0c2206e499a902505ed00de041802300fa038c150804d00da02346b789d9151a010458f8ad108122a9401b81b90f1239c40428b1c811b005404680e98556380a036c06d1649022615580568107205c03e80830c8a174c3c2408380fa020c156807d010611e432182a90c61020e04182b1022200847ff82b10f063b543184083855611ec1948563004101f607488d312ce010407481f711a6020c07480eb01de0054011808901da01f458240898b0a547203ec61301c61dac3da80e901e200fc03e8cdd178e423c62d407d8c2610dc199808910620a2c03e8b9881e3039459340ef81ca001459340ed8b76171466f40e981ca2c9c00280e881d74c0466284e9149903a607180e7804601045528ad100da4e6c59140e581ce03940718041151a171c81140e781ce0bdc3ce816300a5039e86680e701c6408a073cb6d01cb08e409e8b1e81c727641678aba80531634166802881bf2ce458883391601016e0dc805a81bb3b5c17340cf8bba187433192d3011e4b9489887690f0206742bc85fd04de033a06dc2912909) (ReplayFast.packedGroup 6 0xa42ba803d224e002c7c44003800e00a42ba8211000200f400f80030902502431886330c860074818802b249e3e2413883730756478c1d3848501de1fac6e290bb1efe3e0c75f80d12a4e104c6c686711df21c5406692eb1f0100ae2ba803d019606240d581af034a43e42f68ef91d7e3c6c7b88f89020204e40708263074e02dc2098f82803b001ca0482f3000e15d400185e50c660014004803d003e3e247c283730756478c1d384191b8a3dfc7c1802b0a5e2c1c59483390b79000e2ba8029224a001ca0480290aea0844000803d003e536c00e80910852148ca228f891f0246340c48f1b04e215dc20b8f7f00063e1c1d58dc4803b001c2ba94db281200a401e801d24c6179c77c8f811f0a12fc06d401d805a00a42ba8211000200f40218577003a3afc2418f84803b001c0148211000209c4a6d9409003e12bc17c918d031206a40d180db008a00747ce8f951e460eac20b80030ac1010e76184831f3d00b62ba802d000e00a401e801f281217b458985e9095e10b4028402d825600b400380290aea0844000803d003e50240488b131f1215dc2148f87288a0e9c9ef402d805215d41088001003e536c589802d008615dc2988f9d0a6e0e9c7cb40438a623e7a016c007281200a401e802d1f12010c793402d800e502401485750422000401e857700960eac1d38e8f005a014665b8f84805b001ca048029233a0be4152818903463c447548dab04fa00b2025c029007a3e1c792804383460be201fc02305e500a602680072812007c9d780c905e600f40148042807b444401cd409000d009e00386550071007e9898006803b14242818b12802f250c857802305e604cc29a85891086019c723823f001202fc05e8153022e08840098e2d1c7a272a009c0fb07e627fc5a3810500c9003e00386430c5e001c3218631055611ec27d84f3001211d41d880072812077409580a4801b18bc003c0070026262c00680f905420aec00786b68027007400b8012803b007c00e8007208600240078d590b5a04c47c3401f801a0bca00ec0071d42043c6f24017a06e001a009c01301da027c0068113020e00fc30880170c7e1c4c02f4013801a020a007c0f7001b003400e8006801b001c011806b20ee19640038009285e008c008803f02e203cc3f980750ec621244084007808201ac2ed8013000e008c067861d013e003c0068057010a01b403f82cd0c2623da009c06b009a004c02085db013e003406b81ed01c9003e003814500c6008c1f08016801b0034003802300fa038c1bb8026801b001c045800f007e00340758308801f01b4003800f0912038a006c06d08c201fc006808d00c603d4003805701021cf43a08fbb0f52046c04f80511bea038a006c0f500960edc00f805b007a003202dc00722e6007c02b809f01da01b40a382cf01c6140c0a4404b8082007c00b800700ae012c03585db013e0b3c3c588570eea00fc407805a809703b400fc5d3000e008c020805111aa026427e801f0096053c030834326ee0edc035860901c5012e03b804b049d018606a8396803f0c3418b8315015e0abc00f400f8a2e009a003c06d000e03b4041805714761c2c07b82d3001e0c0a003c09f010601fc003806100c70234272806c80c30b2c17980f700ae013415d8d730ed6423437981b30126188476b8872800f0bcc07b805700c2001c07c82a10b35001e1658057045207e401f8e290c420104047800725a6508437987030bb6021a030c2f301ee051403085d303f215f415d814f03c616b46ac8f8680c303e402082cb273601aa02fc8ab0099015e02085bb00d5003636e800c804b0774051401f8626097200ec00911f1004e247808a8013007400f803f0026002407880408013015c004801f0026007401185ad01f20a8404b8f768013007c00e8009004a0182021c12710e5007e00e8013012e004c00e801f1c063ba408588e8803f015c00f804280af004c0114043803a013400982bb05e603dc75f90bb202204e478d401f803e4afc85b401f855a2162009c01d003e220c1bb8013023a00fc92a832f00be410c0849507206e005c08687dc803f0ddc00e805f2086042408e80112a0e40dc00b80fd0c3a00fc30887dd065e11dc059803101be44c200ec01d2812018c821801f206e0444021889f00be0a8402b940903ba26441d180410ff6179428c40638086018c19481030a3d018e021801f08ee190c2d4862e80870074021805788ee190c1558630808700741bf811108ea4f4c03b807b01864afc243905301d24c4a00ed037003e5024701847900ae11ec8d281dd0c8a13540598585065e0ec40318eaf003a0df401082f301ce010c22a856316d603fc37789ff06b6278475c8a0d14d602a4513406388f60e8c02b401d803a11ea00fc089003e015c23d91e306be0d34806401f81123bfc0888063003e22e2081c0cb024e5202044d3c10b3e022207fcd7d002a143207ac61300d9037e28180e2819f0ddc08e407d80fa01b2013c94d0027009c8b9811d00d601fc0428013013d009e083803f2a0e009c028804101be005c1148611023a0bf408d80ce804f541c083811d007e155430880410062023404280271ec2111c197925500d9009e3b087630eca3eec3c080271eea17ec3b880ec81d7502407a806d281203ac026810501d903ae451810328ee50d427b81d50302)) (q (ReplayFast.packedGroup 6 0x1406185a900aa01cc029805e80030024007800305c20104002804d0002056c01181b905a6139c3098f01211a16ec4ca807f16750006026800f00b6000c170862100820014008801900020074018933d24b61edc00986f50366024c06e401d85c201f4310858516664e3c59d40018012001400b80430b520df400380690002034200cc2e10c4216144ee938f13c10046004804d000a01b4008805500bd0046004800f00060b84002806d00fe188402080c30b0a4aec0088b0b15822bec30982cb09ca1714017806f119e19b43818e81010d004600280c325760134007800305c20104008863b0b721714780809d03822bda008c031000a01b4007800305c201042c281d70076034c03780a90141000e0078041000a030c2c280190106027c008800300da01fc03a81d7257601bc042400380120134044800300fa015200cc0090112139c02686130c42027c03382cf002218fc84e848f0cda13fc04582b7022a121a008c009009a02242e180110119003e020801f001e18f40158a811536007400c8aac803f002400280c3001e135455184e51fe22a82007c009008200140268aa3001e2aa4008c06d00a9003e015800f05962a6a007c00915461614038900b155601f40234005809a003c03180090022001455e8041003e0024583848f1625007e00482cb028a12045538065006e0182002c009028a01040e084a1000a002400f82cb17621c2c0478b08803f002455c40118112128403b400f8012018c025400d852235c446740098022149c014803d00120044293800d0256326402d804d001e11dc8c082e6801b0114008805b0012007c0958021279e003417340218012007c00884950161007e022801100b6026c01693ce801b007c1d9800c802300f4004804300120094045801f002202648218b17005a00cc0108abd1a562f8c66882cb0c221724310803125a602ac46b4033801200cc5894025804a0114016c3a7003e0032012c025005a00ce00380a6805b0094014c007014600e2012c021003e00240218abd009240dc60c89da804353b400fc0210072031c00f4021808a410c061809106ea007c05d80c51d4202fc22d85eb0049007e0228643189e11da00ec0410bb62ab200ac079000e22bc14085ef016a03042f480af012202b2009c08d28562afa000c2a90001001e05e807d008a000400380d9017a01f4723807f0aea0d842bd857f0026007c00e802100f63f9c05f80b9253609d41149381002a373c6de896b00b20acc8b48d9c802b00547d78f6f023e3eaa010cdc3002a3df200fcf5d002a36e200ec013017a01f472380d900fe001c1b0857b003a376c0198dde803b02f403e80d9002a015a009c0bd00fe01f419a8007800200b406c80bd00fa391c04b8007008600fc04080af005202941be801f09ea0e2405b921d044201f474e8403009e442c06b8057002600546e04007800202f403e802122d2025c02888d5009e01ec72385850556010c01f8fcb044a16e424384ff007a183471e80070039008606c80d506fa24ac8b4803501b6025401040db800213f41558184806b036401a815f0805036605e807d1fde4f7402140d7800e015406640d5817a01f402140bd801a024405e80a30bd62f52066c089019a2a2a068cdb501b23d1a067ca9300ea0336148804081670d84059806881570c7c05580368187025c00040a7814e10a401cc00f0012463423b40038072000a009c0390025009601c8024817f00e496b40bd80724eba050c039014100d601c8034800f00e428a4005800a001a05cc0390a7102de2d58006816b00e417540b380723612058c039094502be01c8e4e81533ecc00340a7932e001a052c0390da9028e01c88b4813f00e4a29409da89a001a04cd041000d025e316800681231954003408d80722b52045c039159d022601c8acc810b00e4565408380722742040c03903b901fe2cf800680fb168c003407b80720a8203bc03915a501d601c8ad680db1694003406b80722a12033c039156501960038005204a2ca2031d025000d01865898377165500a601c802880bf008c4eb405d8556000202dc03905e5015e01c804d05e6444402b8f2b0286024c6e8405780ae45a47624057826a04ec09c8e931ba24374795405187fe05ea025c05500e62c1a024c007016611dc1a28009208202d4a6d805c808b0024021c133000100b60008009208604ca015c0391539008e01c8acd004600ac58388db154500ae5518039000e00ac3088acd05c2008c24082d3000204cc02681b9014e392c84684ff1afe2bca015c02309022c2400386550002027409940298daa436a011c023028a137400f8b0280472a8c0268023161201045818039000e2b340dc82d305c23c04585859f204a2c1c1bb8072804700e45668611009a2a8c0dc80a70dd5007e00380390caa02c405c83da803b24cc329893480072b5c92d8ad480030004001801f16560074026800909422c2a00ec01f0002000c0268b17092a2caa000c007281a000401f803d005a3dfca7a803d002e00746e24001807e00f400b8dc5003a001c014802b007a00fc0168f7f041600040118003003e479c22a83f700864f04024800921e5010e01e8e4d1ee207947a2402d807e00f400b80d91b8900ae01f803d002e371401580d91efd00ae01e803f002e37147ee801d802a3e0a001c003007e) (q (ReplayFast.packedGroup 3 0x2c02d80110062000c03d804100ea033c5858a931d7a1284006813b165613540138dc080030014000803f0dce0a1c03e85ec8003002c009804d00020b9a009c005002e420403e88ae8003175c001807b000207ac0d98015209638f40358a8115061884a15400b809a001402d803d0c1a0eac00b4003809a0014001807d00161794007805d00b600f476581351d310046765813902763cbc86e8dd6801f013402d803d001e049c86991691bae050c797400f80b63a648b4813f1e5d000e00280030af6013402a8009000a010c001837d00fe00f401f8041000207ac2c2805f16122c3400d80b30bb616c2001c009009a) (ReplayFast.packedGroup 2 0x820134001807b0002482402d803d000a429c049916929be38b40bf8f131aea020a002c04d00b600f4003800300f6001478981431b8100160048001024e032c0648003009a0014066805500fa17b40678031001d001e8b48001807a0134002805b0002001c03e801705cd0006004804d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31733 : (runProg 6 (evenMask 217) (s31733,get4 s31733 0) p31733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h89 h90 h94 h99 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R Z4953 u91 91),Z935,Z935⟩,⟨Z1971,(R Z5497 u91 91),Z1971,Z1971⟩,⟨(R u57 Z2933 57),Z6900,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z267,Z4443,Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z5653,Z2189,Z2189⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4749 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5146 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2402,(R Z5758 u120 120),Z2402,Z2402⟩,⟨Z3595,(R Z7359 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z701 u94 94),(R Z4847 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5289 u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z6719,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3827,(R Z7735 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1070 u81 81) u93 93),Z4979,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R u71 Z2013 71),(R (R Z5529 u93 93) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6926,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z297,(R Z4543 u120 120),Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2255 44),(R Z5677 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3424,Z7173,Z3424,Z3424⟩⟩,⟨⟨Z515,(R (R Z4769 u76 76) u91 91),Z515,Z515⟩,⟨(R Z1656 u94 94),(R (R Z5167 u20 20) u84 84),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2451 u127 127),(R Z5784 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,(R Z7448 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z736 71),(R Z4868 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1845 99),(R Z5432 u91 91),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2695,Z6764,Z2695,Z2695⟩,⟨Z3868,Z7771,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4223,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,Z5004,Z1100,Z1100⟩,⟨Z2054,(R (R Z5569 u93 93) u120 120),Z2054,Z2054⟩,⟨(R u126 Z3201 126),Z6976,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4640 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R Z2316 u61 61),(R Z5705 u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3471,(R Z7252 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4803 u76 76) u91 91),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1738,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1738,Z1738⟩,⟨Z2489,Z5821,Z2489,Z2489⟩,⟨Z3713,Z7513,Z3713,Z3713⟩⟩,⟨⟨Z777,(R Z4892 u76 76),Z777,Z777⟩,⟨Z1894,(R (R Z5451 u91 91) u120 120),Z1894,Z1894⟩,⟨(R u62 Z2781 62),Z6830,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4344 u91 91),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1132 7),Z5029,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5604 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),(R Z4716 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1560 63),(R (R Z5128 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2362 62),Z5730,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3527,Z7308,Z3527,Z3527⟩⟩,⟨⟨Z655,(R Z4828 u76 76),Z655,Z655⟩,⟨Z1759,(R Z5254 u117 117),Z1759,Z1759⟩,⟨Z2582,(R Z5866 u120 120),Z2582,Z2582⟩,⟨Z3775,Z7641,Z3775,Z3775⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1950,(R Z5473 u91 91),Z1950,Z1950⟩,⟨(R u63 Z2839 63),Z6869,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4144 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z4957 u91 91),Z943,Z943⟩,⟨Z1975,(R Z5510 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6906,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z271,Z4469,Z271,Z271⟩,⟨Z1177,(R (R Z5062 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u44 Z2243 44),(R Z5659 u117 117),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3382,(R Z7108 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z462,(R (R (R Z4755 u20 20) u76 76) u84 84),Z462,Z462⟩,⟨Z1637,(R (R Z5151 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u63 Z2413 63),(R Z5765 u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3614,(R Z7413 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z705,(R Z4852 u76 76),Z705,Z705⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5299 u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2668,Z6726,Z2668,Z2668⟩,⟨Z3832,(R Z7740 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4181 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z4987 u117 117),Z1076,Z1076⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5538 u93 93) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),Z4563,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u90 (R u89 Z1316 89) 90),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,⟨(R u44 Z2259 44),Z5685,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3430,(R Z7192 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R Z4775 u76 76),(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5172 u20 20) u84 84),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u44 Z2455 44),Z5794,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3670,Z7455,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4872 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1851 99),(R Z5436 u91 91),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6782,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3876,Z7790,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5009 u120 120),Z1108,Z1108⟩,⟨Z2058,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2058,Z2058⟩,⟨(R u63 Z3229 63),Z6986,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4659 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1473 u25 25) u61 61),(R (R Z5115 u20 20) u84 84),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2336,Z5711,Z2336,Z2336⟩,⟨Z3491,Z7263,Z3491,Z3491⟩⟩,⟨⟨Z615,(R (R Z4807 u76 76) u91 91),Z615,Z615⟩,⟨Z1743,(R Z5209 u91 91),Z1743,Z1743⟩,⟨(R Z2501 u108 108),(R (R Z5832 u117 117) u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3732,(R Z7568 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z783,(R (R Z4901 u76 76) u120 120),Z783,Z783⟩,⟨Z1919,(R Z5457 u91 91),Z1919,Z1919⟩,⟨(R u62 Z2789 62),(R Z6843 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4379 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2137 44),(R Z5613 u117 117),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3333,Z7053,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4736 u76 76) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 Z1566 63),(R (R Z5132 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2368 62),Z5736,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3547,Z7332,Z3547,Z3547⟩⟩,⟨⟨Z663,(R Z4832 u76 76),Z663,Z663⟩,⟨Z1763,Z5261,Z1763,Z1763⟩,⟨Z2602,(R Z6309 u28 28),Z2602,Z2602⟩,⟨Z3787,Z7657,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z823 1),(R Z4923 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R (R Z5478 u91 91) u120 120),Z1954,Z1954⟩,⟨(R (R Z2874 u117 117) u120 120),Z6886,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4156 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z4963 u91 91) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1986 7),(R Z5515 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6912,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z289,(R Z4500 u117 117),Z289,Z289⟩,⟨Z1197,(R (R Z5067 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u44 Z2247 44),Z5665,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3388,Z7139,Z3388,Z3388⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1642,(R (R Z5155 u20 20) u84 84),Z1642,Z1642⟩,⟨Z2423,(R Z5771 u120 120),Z2423,Z2423⟩,⟨Z3618,(R Z7434 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z714 7),(R Z4857 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R Z5308 u117 117),Z1831,Z1831⟩,⟨Z2674,(R Z6738 u28 28),Z2674,Z2674⟩,⟨Z3854,(R Z7746 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4196 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1080,Z4993,Z1080,Z1080⟩,⟨Z2032,(R Z5544 u93 93),Z2032,Z2032⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),Z6941,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4579 u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 Z2264 44),(R Z5694 u117 117),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3446,Z7204,Z3446,Z3446⟩⟩,⟨⟨Z547,(R Z4779 u76 76),Z547,Z547⟩,⟨Z1713,(R (R Z5176 u20 20) u84 84),Z1713,Z1713⟩,⟨(R u44 Z2461 44),(R Z5804 u120 120),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3689,Z7466,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4879 u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1860,(R Z5441 u91 91),Z1860,Z1860⟩,⟨(R Z2740 u61 61),Z6794,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3880,Z7834,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4316 u91 91) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z5015,Z1118,Z1118⟩,⟨Z2071,Z5591,Z2071,Z2071⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6995 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,Z4668,Z334,Z334⟩,⟨(R u62 Z1515 62),(R (R Z5119 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2346 u105 105) u125 125),Z5718,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3503,Z7270,Z3503,Z3503⟩⟩,⟨⟨Z629,(R (R Z4813 u76 76) u93 93),Z629,Z629⟩,⟨Z1750,Z5235,Z1750,Z1750⟩,⟨(R Z2505 u108 108),(R (R Z5847 u117 117) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3739,(R Z7589 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z798,(R (R Z4908 u20 20) u84 84),Z798,Z798⟩,⟨Z1924,(R Z5464 u91 91),Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6851,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4407 u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2151 44),Z5625,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R Z4740 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5136 u20 20) u84 84),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u126 Z2384 126),(R Z5744 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3572,Z7337,Z3572,Z3572⟩⟩,⟨⟨Z677,(R Z4838 u76 76),Z677,Z677⟩,⟨(R u99 Z1794 99),Z5266,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2611 u113 113) u122 122),Z6497,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3803,(R Z7688 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4927,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1960,(R (R Z5485 u91 91) u120 120),Z1960,Z1960⟩,⟨Z2882,Z6890,Z2882,Z2882⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4168 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z4969 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5523 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6921,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z293,Z4532,Z293,Z293⟩,⟨(R Z1207 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 Z2251 44),Z5670,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3415,Z7144,Z3415,Z3415⟩⟩,⟨⟨Z503,(R (R (R Z4763 u20 20) u76 76) u84 84),Z503,Z503⟩,⟨Z1652,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1652,Z1652⟩,⟨Z2434,Z5777,Z2434,Z2434⟩,⟨Z3633,Z7443,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),(R Z4862 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1835 44),(R (R Z5422 u91 91) u93 93),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2683,(R Z6754 u28 28),Z2683,Z2683⟩,⟨Z3861,(R Z7761 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4208,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1087,(R Z4998 u117 117),Z1087,Z1087⟩,⟨Z2044,(R Z5549 u93 93),Z2044,Z2044⟩,⟨(R u62 Z3191 62),Z6965,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4624,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1433 90),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2295,(R Z5699 u120 120),Z2295,Z2295⟩,⟨Z3456,(R Z7228 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4799 u76 76) u91 91) u93 93),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1729,(R (R Z5181 u20 20) u84 84),Z1729,Z1729⟩,⟨(R Z2478 u64 64),(R Z5814 u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3694,Z7488,Z3694,Z3694⟩⟩,⟨⟨Z770,(R (R Z4886 u76 76) u120 120),Z770,Z770⟩,⟨Z1873,(R Z5446 u91 91),Z1873,Z1873⟩,⟨Z2772,Z6810,Z2772,Z2772⟩,Z3884⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4336 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u94 94),Z5022,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u120 120),Z5596,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3306 126),Z7022,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4696 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1554,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1554,Z1554⟩,⟨(R u62 Z2354 62),Z5725,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,Z7295,Z3519,Z3519⟩⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1755,Z5247,Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z7595 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4913 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1935,(R Z5468 u91 91),Z1935,Z1935⟩,⟨Z2826,Z6857,Z2826,Z2826⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4427,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5047 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),(R Z5634 u117 117),(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,⟨Z3357,(R Z7072 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),(R Z4744 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5142 u20 20) u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u126 Z2391 126),(R Z5750 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3589,(R Z7353 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z689,(R Z4842 u76 76),Z689,Z689⟩,⟨(R u99 Z1802 99),Z5275,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2635,Z6713,Z2635,Z2635⟩,⟨Z3823,Z7699,Z3823,Z3823⟩⟩,⟨⟨Z909,(R Z4933 u117 117),Z909,Z909⟩,⟨Z1965,(R (R Z5490 u91 91) u117 117),Z1965,Z1965⟩,⟨Z2897,Z6895,Z2897,Z2897⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z4954 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1972,(R (R Z5499 u91 91) u117 117),Z1972,Z1972⟩,⟨(R u57 Z2935 57),Z6901,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z268,Z4448,Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2196 44),Z5654,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3376,Z7086,Z3376,Z3376⟩⟩,⟨⟨Z440,(R (R (R Z4751 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5148 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u63 Z2404 63),Z5759,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3596,Z7364,Z3596,Z3596⟩⟩,⟨⟨(R Z702 u94 94),(R Z4849 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5292,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2661 u113 113) u123 123),Z6720,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,⟨Z3828,(R Z7736 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4177 u20 20) u84 84) u120 120),Z35,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),Z4980,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5530 u93 93),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3032 57),Z6927,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,(R Z4544 u120 120),Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5092 u20 20) u84 84) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2256 44),Z5678,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3425,Z7176,Z3425,Z3425⟩⟩,⟨⟨Z518,(R Z4772 u76 76),Z518,Z518⟩,⟨(R Z1658 u94 94),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2452 u127 127),(R Z5786 u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3663,(R Z7450 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z739 71),(R Z4869 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1847 99),(R Z5433 u91 91),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2700,Z6767,Z2700,Z2700⟩,⟨Z3873,Z7774,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z5005,Z1103,Z1103⟩,⟨Z2055,(R Z5570 u93 93),Z2055,Z2055⟩,⟨(R u126 Z3202 126),Z6979,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1470 u25 25) u61 61),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R Z2318 u61 61),Z5708,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3472,(R Z7256 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4804 u76 76) u91 91),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1739,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1739,Z1739⟩,⟨Z2490,Z5823,Z2490,Z2490⟩,⟨Z3726,Z7520,Z3726,Z3726⟩⟩,⟨⟨Z779,(R (R Z4894 u76 76) u117 117),Z779,Z779⟩,⟨Z1895,(R Z5452 u91 91),Z1895,Z1895⟩,⟨(R u62 Z2783 62),Z6831,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4356 u91 91) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1135 7),Z5030,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),(R Z4724 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 Z1563 63),(R (R Z5129 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2364 62),Z5732,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3531,Z7309,Z3531,Z3531⟩⟩,⟨⟨Z656,(R Z4829 u76 76),Z656,Z656⟩,⟨Z1760,(R Z5255 u120 120),Z1760,Z1760⟩,⟨Z2585,(R (R Z5869 u117 117) u120 120),Z2585,Z2585⟩,⟨Z3776,(R Z7646 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1951,(R Z5474 u91 91),Z1951,Z1951⟩,⟨Z2848,Z6876,Z2848,Z2848⟩,(R (R Z4039 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4148 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R Z4959 u91 91),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z1976,(R Z5511 u93 93),Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z6908,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z285,Z4473,Z285,Z285⟩,⟨Z1182,(R (R Z5063 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u44 Z2244 44),Z5661,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3384,Z7112,Z3384,Z3384⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1638,(R (R Z5152 u20 20) u84 84),Z1638,Z1638⟩,⟨(R u63 Z2415 63),Z5766,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3615,Z7418,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),(R Z4853 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z5300 u120 120),Z1818,Z1818⟩,⟨Z2669,Z6731,Z2669,Z2669⟩,⟨Z3833,(R Z7742 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4183 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z4989,Z1077,Z1077⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5539 u93 93) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4564,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 (R u89 Z1317 89) 90),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,⟨(R u44 Z2260 44),(R Z5689 u117 117),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3441,Z7193,Z3441,Z3441⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91),(R Z4776 u76 76),(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91),(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2456,Z5796,Z2456,Z2456⟩,⟨Z3671,Z7456,Z3671,Z3671⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4873 u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1854 99),(R Z5437 u91 91),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6783 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3877,Z7803,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z87,(R Z4244 u120 120),Z87,Z87⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨Z2061,Z5588,Z2061,Z2061⟩,⟨(R u63 Z3231 63),Z6990,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4660 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1504 62),(R (R Z5116 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z5713 u117 117),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3498,Z7264,Z3498,Z3498⟩⟩,⟨⟨Z620,(R (R (R Z4809 u76 76) u91 91) u117 117),Z620,Z620⟩,⟨Z1744,(R Z5222 u93 93),Z1744,Z1744⟩,⟨(R Z2502 u108 108),(R Z5839 u117 117),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3733,Z7572,Z3733,Z3733⟩⟩,⟨⟨Z787,(R (R Z4904 u20 20) u84 84),Z787,Z787⟩,⟨(R Z1920 u117 117),(R Z5458 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2790 62),(R Z6845 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨⟨Z194,(R Z4380 u93 93),Z194,Z194⟩,⟨(R u7 Z1143 7),Z5036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2138 44),Z5615,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3335,Z7055,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4737 u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1569 63),(R (R Z5133 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2377 126),(R Z5739 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3548,(R Z7333 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z673,(R (R Z4834 u76 76) u117 117),Z673,Z673⟩,⟨Z1764,Z5262,Z1764,Z1764⟩,⟨(R (R Z2607 u113 113) u122 122),Z6313,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3795,Z7659,Z3795,Z3795⟩⟩,⟨⟨Z864,Z4924,Z864,Z864⟩,⟨Z1956,(R Z5479 u91 91),Z1956,Z1956⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6887,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4157 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R Z4964 u91 91),(R (R (R Z969 u67 67) u81 81) u91 91),(R (R (R Z969 u67 67) u81 81) u91 91)⟩,⟨(R u7 Z1987 7),(R Z5519 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6918,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,Z4516,Z290,Z290⟩,⟨(R Z1203 u20 20),(R (R Z5068 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2248 44),Z5666,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3390,Z7140,Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R (R (R Z4760 u20 20) u76 76) u84 84),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1649,(R (R Z5158 u20 20) u84 84),Z1649,Z1649⟩,⟨Z2428,Z5772,Z2428,Z2428⟩,⟨Z3619,Z7435,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),(R Z4859 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1832 44),(R (R Z5419 u91 91) u93 93),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2677,Z6739,Z2677,Z2677⟩,⟨Z3858,(R Z7754 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4197 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,Z4994,Z1081,Z1081⟩,⟨Z2038,(R Z5545 u93 93),Z2038,Z2038⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z6950,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4580 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1358,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1358,Z1358⟩,⟨(R u44 Z2266 44),(R Z5695 u120 120),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3447,Z7206,Z3447,Z3447⟩⟩,⟨⟨Z548,(R (R Z4780 u76 76) u117 117),Z548,Z548⟩,⟨Z1723,(R (R Z5178 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2463,Z5805,Z2463,Z2463⟩,⟨Z3690,Z7467,Z3690,Z3690⟩⟩,⟨⟨Z758,(R Z4881 u76 76),Z758,Z758⟩,⟨Z1863,(R Z5443 u91 91),Z1863,Z1863⟩,⟨(R Z2741 u61 61),Z6795,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3881,Z7841,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R Z4319 u91 91),Z141,Z141⟩,⟨Z1121,(R Z5017 u117 117),Z1121,Z1121⟩,⟨Z2074,Z5592,Z2074,Z2074⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6996 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4676,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1516 62),(R (R Z5120 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2347 u105 105) u125 125),Z5719,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3505,Z7271,Z3505,Z3505⟩⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R (R Z4814 u76 76) u93 93),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1752,Z5240,Z1752,Z1752⟩,⟨(R Z2506 u108 108),(R Z5848 u117 117),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3750,(R Z7591 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z799,(R (R Z4909 u20 20) u84 84),Z799,Z799⟩,⟨Z1925,(R Z5465 u91 91),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6853,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5043 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z5626,Z2161,Z2161⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),(R Z4741 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5138 u20 20) u84 84),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u126 Z2386 126),Z5745,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3574,Z7338,Z3574,Z3574⟩⟩,⟨⟨Z679,(R Z4839 u76 76),Z679,Z679⟩,⟨(R u99 Z1796 99),Z5268,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2612 u122 122),(R Z6533 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3805,(R Z7692 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R (R Z890 u20 20) u26 26),Z4929,(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1961,(R Z5486 u91 91),Z1961,Z1961⟩,⟨Z2884,(R Z6891 u28 28),Z2884,Z2884⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4171 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z4972 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z5525 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,Z4536,Z294,Z294⟩,⟨Z1210,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),Z1210,Z1210⟩,⟨(R u44 Z2252 44),Z5672,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3417,Z7146,Z3417,Z3417⟩⟩,⟨⟨Z505,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z505,Z505⟩,⟨(R Z1653 u94 94),(R (R Z5163 u20 20) u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2448 u127 127),(R Z5779 u117 117),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3635,(R Z7444 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4864 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1836 44),(R (R Z5424 u91 91) u93 93),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2689 u20 20),Z6755,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3862,(R Z7762 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z4999 u120 120),Z1088,Z1088⟩,⟨Z2047,(R Z5557 u93 93),Z2047,Z2047⟩,⟨(R u62 Z3192 62),(R Z6972 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4628,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5107 u20 20) u84 84) u93 93),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2297,Z5700,Z2297,Z2297⟩,⟨Z3458,Z7232,Z3458,Z3458⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4800 u76 76) u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1734,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1734,Z1734⟩,⟨Z2482,Z5817,Z2482,Z2482⟩,⟨Z3696,(R Z7491 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z771,(R Z4887 u76 76),Z771,Z771⟩,⟨Z1874,(R Z5447 u91 91),Z1874,Z1874⟩,⟨(R u62 Z2774 62),Z6818,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3885⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4339 u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1127 u94 94),Z5023,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2080 u120 120),Z5600,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7024,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4700 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 Z1557 63),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2356 62),Z5726,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,(R Z7297 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z652,(R (R (R Z4823 u76 76) u93 93) u120 120),Z652,Z652⟩,⟨Z1756,Z5248,Z1756,Z1756⟩,⟨Z2560,(R (R Z5857 u117 117) u120 120),Z2560,Z2560⟩,⟨Z3757,(R Z7596 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4914 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1936,(R (R Z5469 u91 91) u117 117),Z1936,Z1936⟩,⟨(R u63 Z2827 63),Z6858,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4432,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5051 u117 117) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5636,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩,⟨⟨Z386,(R Z4745 u76 76),Z386,Z386⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R Z5143 u20 20) u84 84),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z5754,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,(R Z7354 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z693,(R Z4843 u76 76),Z693,Z693⟩,⟨(R u99 Z1803 99),Z5278,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2645 99),Z6715,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3824,Z7702,Z3824,Z3824⟩⟩,⟨⟨(R u90 Z910 90),(R Z4934 u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1966,(R Z5492 u91 91),Z1966,Z1966⟩,⟨(R Z2899 u64 64),Z6896,(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4139 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z4955 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1973,(R Z5501 u91 91),Z1973,Z1973⟩,⟨(R u57 Z2936 57),Z6903,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z269,(R Z4455 u117 117),Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 Z2233 99),Z5655,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3378,(R Z7097 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z453,(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),Z453,Z453⟩,⟨(R Z1630 u64 64),(R (R Z5149 u20 20) u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2407 63),Z5762,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3609,Z7367,Z3609,Z3609⟩⟩,⟨⟨(R Z703 u94 94),(R Z4850 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5294 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2666,Z6723,Z2666,Z2666⟩,⟨Z3829,(R Z7738 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z4984,(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5532 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6929,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4548,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5094 u20 20) u84 84) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2257 44),Z5680,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3427,(R Z7178 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z519,(R Z4773 u76 76),Z519,Z519⟩,⟨Z1659,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1659,Z1659⟩,⟨(R Z2453 u127 127),Z5790,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3665,(R Z7451 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z740 71),(R Z4870 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1848 99),(R Z5434 u91 91),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2706,(R Z6769 u28 28),Z2706,Z2706⟩,⟨Z3874,Z7775,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5006,Z1105,Z1105⟩,⟨Z2056,(R (R Z5574 u93 93) u120 120),Z2056,Z2056⟩,⟨(R u126 Z3207 126),Z6980,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4652,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1471 u61 61),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2319 u61 61),Z5709,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3475,Z7260,Z3475,Z3475⟩⟩,⟨⟨Z599,(R (R Z4805 u76 76) u91 91),Z599,Z599⟩,⟨Z1740,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1740,Z1740⟩,⟨Z2495,(R Z5825 u120 120),Z2495,Z2495⟩,⟨Z3727,(R Z7522 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z780,(R (R Z4895 u76 76) u120 120),Z780,Z780⟩,⟨Z1897,(R Z5455 u91 91),Z1897,Z1897⟩,⟨(R u62 Z2786 62),(R Z6839 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4359 u91 91) u120 120),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5032 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z5610,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z7043 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1564,(R (R Z5130 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u62 Z2365 62),(R Z5734 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3545,Z7320,Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z4830 u76 76),Z657,Z657⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨Z2586,Z6029,Z2586,Z2586⟩,⟨Z3778,(R Z7647 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4919 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,(R Z5475 u91 91),Z1952,Z1952⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6884,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4040 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4151 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z4960 u91 91),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1977,(R Z5512 u93 93),Z1977,Z1977⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u61 61),Z6909,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R u57 (R Z2948 u25 25) 57) u61 61)⟩⟩,⟨⟨Z287,Z4484,Z287,Z287⟩,⟨Z1184,(R (R Z5065 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u44 Z2245 44),Z5663,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3385,(R Z7128 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1639,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1639,Z1639⟩,⟨(R u63 Z2417 63),Z5768,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3616,Z7428,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4855 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1829 44),Z5301,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2671,Z6732,Z2671,Z2671⟩,⟨Z3835,(R Z7743 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4184 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1078,Z4991,Z1078,Z1078⟩,⟨(R u71 Z2023 71),(R Z5540 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z6937,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z308 7),Z4568,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u90 (R u89 Z1322 89) 90),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,⟨(R u44 Z2261 44),Z5691,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3443,Z7200,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z4777 u76 76),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2458,(R Z5799 u120 120),Z2458,Z2458⟩,⟨Z3672,Z7458,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z748 71),(R Z4874 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1856,(R Z5438 u91 91),Z1856,Z1856⟩,⟨(R (R Z2718 u84 84) u120 120),Z6784,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3878,Z7810,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5013,Z1114,Z1114⟩,⟨Z2067,Z5589,Z2067,Z2067⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6992 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4663 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1509 62),(R (R Z5117 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z5714 u120 120),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨Z621,(R (R (R Z4810 u76 76) u91 91) u120 120),Z621,Z621⟩,⟨Z1746,(R Z5228 u93 93),Z1746,Z1746⟩,⟨(R Z2503 u108 108),(R Z5840 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3735,(R Z7578 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z788,(R (R (R Z4906 u20 20) u84 84) u91 91),Z788,Z788⟩,⟨(R Z1921 u117 117),(R (R Z5460 u91 91) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6846 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5038 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,(R Z5621 u117 117),Z2141,Z2141⟩,⟨Z3339,Z7056,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z364 71),(R Z4738 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1571 63),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2380 126),(R Z5740 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,Z7334,Z3550,Z3550⟩⟩,⟨⟨Z675,(R (R Z4835 u76 76) u120 120),Z675,Z675⟩,⟨(R u99 Z1792 99),(R Z5264 u117 117),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2608 u113 113) u122 122),Z6329,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3800,Z7661,Z3800,Z3800⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4925,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1957,(R Z5482 u91 91),Z1957,Z1957⟩,⟨(R (R Z2876 u120 120) u127 127),Z6888,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4159 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z4966 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5521 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6919,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z291,Z4524,Z291,Z291⟩,⟨(R Z1205 u20 20),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2249 44),(R Z5668 u117 117),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3412,Z7142,Z3412,Z3412⟩⟩,⟨⟨Z493,(R (R (R Z4761 u20 20) u76 76) u84 84),Z493,Z493⟩,⟨Z1650,(R (R Z5159 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2429,(R Z5775 u117 117),Z2429,Z2429⟩,⟨Z3620,Z7439,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R Z4860 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1833 44),(R (R Z5420 u91 91) u93 93),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2678,Z6749,Z2678,Z2678⟩,⟨Z3859,(R Z7756 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4199 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z4995,Z1082,Z1082⟩,⟨Z2041,(R (R Z5547 u93 93) u117 117),Z2041,Z2041⟩,⟨(R (R Z3123 u108 108) u122 122),Z6957,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z4584,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u44 Z2267 44),Z5696,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3449,(R Z7217 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4781 u76 76) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1724,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1724,Z1724⟩,⟨(R u44 Z2467 44),Z5809,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3691,Z7481,Z3691,Z3691⟩⟩,⟨⟨Z761,(R Z4883 u76 76),Z761,Z761⟩,⟨(R Z1870 u108 108),(R Z5444 u91 91),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2743 u61 61),Z6797,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4328 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1123 u94 94),(R Z5018 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u120 120),(R Z5594 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3302 126),Z7003,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4680 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1520 62),(R (R Z5121 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,(R Z5722 u120 120),Z2348,Z2348⟩,⟨Z3506,Z7278,Z3506,Z3506⟩⟩,⟨⟨(R Z647 u73 73),(R (R Z4816 u76 76) u93 93),(R Z647 u73 73),(R Z647 u73 73)⟩,⟨Z1753,Z5241,Z1753,Z1753⟩,⟨(R u57 Z2509 57),(R Z5850 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3752,(R Z7592 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z800,(R (R Z4910 u20 20) u84 84),Z800,Z800⟩,⟨Z1928,(R Z5466 u91 91),Z1928,Z1928⟩,⟨(R (R Z2821 u117 117) u120 120),Z6854,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4411 u93 93) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5044 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z5629 u120 120),Z2180,Z2180⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),(R Z4742 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5140 u20 20) u84 84),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u126 Z2388 126),(R (R Z5747 u117 117) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3575,Z7340,Z3575,Z3575⟩⟩,⟨⟨Z680,(R Z4840 u76 76),Z680,Z680⟩,⟨(R u99 Z1797 99),Z5270,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2613,(R Z6549 u28 28),Z2613,Z2613⟩,⟨Z3806,(R Z7694 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u90 Z907 90),Z4930,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1962,(R Z5488 u91 91),Z1962,Z1962⟩,⟨Z2885,Z6892,Z2885,Z2885⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4172 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R Z4973 u93 93),Z1047,Z1047⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5526 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6923,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z295,(R Z4539 u117 117),Z295,Z295⟩,⟨Z1222,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1222,Z1222⟩,⟨(R u44 Z2253 44),Z5673,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3420,Z7147,Z3420,Z3420⟩⟩,⟨⟨Z512,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z512,Z512⟩,⟨(R Z1654 u94 94),(R (R Z5165 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2449,(R Z5780 u120 120),Z2449,Z2449⟩,⟨Z3637,(R Z7445 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4865 u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1837,(R (R Z5429 u91 91) u93 93),Z1837,Z1837⟩,⟨(R Z2691 u20 20),Z6756,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3864,(R Z7766 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,Z5000,Z1093,Z1093⟩,⟨Z2052,(R Z5566 u93 93),Z2052,Z2052⟩,⟨(R u62 Z3193 62),Z6973,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4632,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1449,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1449,Z1449⟩,⟨Z2299,(R (R Z5702 u117 117) u120 120),Z2299,Z2299⟩,⟨Z3469,Z7239,Z3469,Z3469⟩⟩,⟨⟨Z557,(R (R Z4801 u76 76) u91 91),Z557,Z557⟩,⟨Z1735,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1735,Z1735⟩,⟨Z2484,(R Z5819 u117 117),Z2484,Z2484⟩,⟨Z3707,Z7503,Z3707,Z3707⟩⟩,⟨⟨Z772,(R (R Z4890 u76 76) u117 117),Z772,Z772⟩,⟨Z1879,(R Z5448 u91 91),Z1879,Z1879⟩,⟨(R u62 Z2777 62),Z6821,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4340 u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1128 u94 94),(R Z5025 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2081 u120 120),Z5601,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3317,Z7025,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4711 u117 117) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1558,(R (R Z5125 u20 20) u84 84),Z1558,Z1558⟩,⟨(R u62 Z2358 62),Z5727,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3524,Z7298,Z3524,Z3524⟩⟩,⟨⟨Z653,(R (R Z4824 u76 76) u93 93),Z653,Z653⟩,⟨Z1757,Z5249,Z1757,Z1757⟩,⟨Z2576,(R Z5860 u120 120),Z2576,Z2576⟩,⟨Z3762,Z7607,Z3762,Z3762⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4915 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1937,(R (R Z5470 u91 91) u120 120),Z1937,Z1937⟩,⟨(R u63 Z2830 63),Z6861,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4033 u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,Z4435,Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5052 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z5639 u117 117),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3372,Z7077,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4747 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z5755,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3593,(R Z7356 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z696,(R (R Z4845 u76 76) u117 117),Z696,Z696⟩,⟨(R u99 Z1805 99),Z5279,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2646,Z6716,Z2646,Z2646⟩,⟨Z3825,Z7707,Z3825,Z3825⟩⟩,⟨⟨(R (R Z913 u81 81) u84 84),Z4935,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z1968,(R (R Z5495 u91 91) u117 117),Z1968,Z1968⟩,⟨(R Z2900 u64 64),Z6898,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4140 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z4956 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1974,(R Z5509 u93 93),Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z6905,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R Z4459 u120 120),Z270,Z270⟩,⟨(R u71 Z1175 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2238 u105 105) u108 108) u123 123),Z5656,(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R (R Z2238 u105 105) u108 108) u123 123)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5150 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R Z5764 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3613,Z7371,Z3613,Z3613⟩⟩,⟨⟨(R Z704 u94 94),(R Z4851 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5296,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2667,Z6725,Z2667,Z2667⟩,⟨Z3830,(R Z7739 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z4985,(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5535 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6931,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4560,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2258 44),(R Z5684 u120 120),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3428,Z7191,Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91),(R Z4774 u76 76),(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91),(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91)⟩,⟨(R u1 Z1666 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z5793 u120 120),Z2454,Z2454⟩,⟨Z3668,(R Z7452 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R Z4871 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1850 99),(R Z5435 u91 91),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6773,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3875,Z7788,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R Z5008 u117 117),Z1106,Z1106⟩,⟨Z2057,(R Z5575 u93 93),Z2057,Z2057⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z6983,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4656,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1472 u25 25) u61 61),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2330,Z5710,Z2330,Z2330⟩,⟨Z3489,Z7262,Z3489,Z3489⟩⟩,⟨⟨Z609,(R (R Z4806 u76 76) u91 91),Z609,Z609⟩,⟨Z1741,(R (R Z5208 u91 91) u93 93),Z1741,Z1741⟩,⟨Z2500,Z5826,Z2500,Z2500⟩,⟨Z3729,Z7531,Z3729,Z3729⟩⟩,⟨⟨Z782,(R (R (R Z4898 u76 76) u117 117) u120 120),Z782,Z782⟩,⟨Z1902,(R Z5456 u91 91),Z1902,Z1902⟩,⟨(R u62 Z2787 62),(R Z6840 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4371 u93 93),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5033 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨Z3328,Z7044,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z361 71),(R Z4734 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1565,(R (R Z5131 u20 20) u84 84),Z1565,Z1565⟩,⟨(R u62 Z2367 62),(R Z5735 u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3546,(R Z7322 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z659,(R Z4831 u76 76),Z659,Z659⟩,⟨Z1762,Z5260,Z1762,Z1762⟩,⟨Z2598,Z6245,Z2598,Z2598⟩,⟨Z3780,Z7654,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z817 1),(R Z4922 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,(R (R Z5477 u91 91) u117 117),Z1953,Z1953⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6885,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4152 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),(R (R Z4962 u91 91) u117 117),(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5514 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6911,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z288,Z4492,Z288,Z288⟩,⟨Z1191,(R (R Z5066 u20 20) u84 84),Z1191,Z1191⟩,⟨(R u44 Z2246 44),Z5664,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3386,(R Z7132 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1640,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1640,Z1640⟩,⟨(R u63 Z2420 63),(R Z5770 u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3617,Z7431,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4856 u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1830,(R (R Z5307 u117 117) u120 120),Z1830,Z1830⟩,⟨Z2672,Z6733,Z2672,Z2672⟩,⟨Z3837,(R Z7745 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4195 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z4992,Z1079,Z1079⟩,⟨Z2030,(R Z5542 u93 93),Z2030,Z2030⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),Z6940,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4576 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 Z1328 90),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2262 44),Z5693,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3445,Z7203,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u91 91),(R Z4778 u76 76),(R (R (R Z545 u67 67) u73 73) u91 91),(R (R (R Z545 u67 67) u73 73) u91 91)⟩,⟨Z1712,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1712,Z1712⟩,⟨(R u44 Z2459 44),Z5800,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3675,Z7460,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z749 71),(R Z4876 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1857,(R (R Z5439 u91 91) u117 117),Z1857,Z1857⟩,⟨Z2735,Z6791,Z2735,Z2735⟩,⟨Z3879,Z7811,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4315 u91 91) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,Z5014,Z1115,Z1115⟩,⟨Z2069,Z5590,Z2069,Z2069⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6993 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4664 u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u62 Z1510 62),(R (R Z5118 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2345 u125 125),Z5715,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩,⟨⟨Z625,(R (R Z4811 u76 76) u91 91),Z625,Z625⟩,⟨Z1749,(R Z5233 u93 93),Z1749,Z1749⟩,⟨Z2504,Z5841,Z2504,Z2504⟩,⟨Z3738,(R Z7588 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z794,(R (R (R Z4907 u20 20) u84 84) u93 93),Z794,Z794⟩,⟨(R Z1923 u117 117),(R Z5462 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2815 126),Z6848,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4387 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5039 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2147 44),Z5623,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3341,(R Z7058 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z365 71),(R Z4739 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1574,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1574,Z1574⟩,⟨(R u126 Z2382 126),Z5741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3551,Z7335,Z3551,Z3551⟩⟩,⟨⟨Z676,(R Z4836 u76 76),Z676,Z676⟩,⟨(R u99 Z1793 99),(R Z5265 u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z6493 u28 28),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3801,Z7662,Z3801,Z3801⟩⟩,⟨⟨(R Z887 u20 20),Z4926,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1959,(R (R Z5484 u91 91) u117 117),Z1959,Z1959⟩,⟨(R (R Z2877 u117 117) u127 127),Z6889,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4160 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z4967 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5522 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,Z4527,Z292,Z292⟩,⟨Z1206,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1206,Z1206⟩,⟨(R u44 Z2250 44),(R Z5669 u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3413,Z7143,Z3413,Z3413⟩⟩,⟨⟨Z499,(R (R (R Z4762 u20 20) u76 76) u84 84),Z499,Z499⟩,⟨Z1651,(R (R Z5160 u20 20) u84 84),Z1651,Z1651⟩,⟨Z2432,(R Z5776 u120 120),Z2432,Z2432⟩,⟨Z3632,Z7442,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z720 7),(R Z4861 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,(R (R Z5421 u91 91) u93 93),Z1834,Z1834⟩,⟨Z2680,Z6753,Z2680,Z2680⟩,⟨Z3860,(R Z7760 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4203,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,Z4996,Z1086,Z1086⟩,⟨Z2042,(R (R Z5548 u93 93) u120 120),Z2042,Z2042⟩,⟨(R u62 Z3189 62),(R Z6961 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4600,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u44 Z2268 44),(R Z5698 u117 117),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3451,Z7227,Z3451,Z3451⟩⟩,⟨⟨Z551,(R Z4782 u76 76),Z551,Z551⟩,⟨Z1726,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1726,Z1726⟩,⟨(R u44 Z2472 44),(R (R Z5811 u117 117) u120 120),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3692,Z7482,Z3692,Z3692⟩⟩,⟨⟨Z769,(R (R Z4885 u76 76) u117 117),Z769,Z769⟩,⟨Z1871,(R Z5445 u91 91),Z1871,Z1871⟩,⟨(R Z2744 u61 61),(R Z6808 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3883⟩⟩,⟨⟨⟨Z163,(R Z4332 u91 91),Z163,Z163⟩,⟨(R Z1124 u94 94),Z5019,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2078,(R Z5595 u120 120),Z2078,Z2078⟩,⟨(R u126 Z3303 126),Z7010,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4683 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,(R (R Z5122 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z5723,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩,⟨⟨(R (R Z650 u73 73) u93 93),(R (R Z4817 u76 76) u93 93),(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1754,Z5245,Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z5854 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,(R Z7594 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z804,(R (R Z4911 u20 20) u84 84),Z804,Z804⟩,⟨Z1931,(R Z5467 u91 91),Z1931,Z1931⟩,⟨Z2825,Z6855,Z2825,Z2825⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z5045,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),Z5632,(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,⟨Z3355,Z7070,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),(R Z4743 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5141 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),(R Z5748 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3579,(R Z7343 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z683,(R Z4841 u76 76),Z683,Z683⟩,⟨(R u99 Z1799 99),Z5271,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2620,Z6577,Z2620,Z2620⟩,⟨Z3809,(R Z7695 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u90 Z908 90),Z4931,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1963,(R Z5489 u91 91),Z1963,Z1963⟩,⟨Z2888,Z6893,Z2888,Z2888⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R Z4977 u93 93),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6924,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z296,(R Z4540 u117 117),Z296,Z296⟩,⟨(R Z1229 u84 84),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2254 44),(R Z5676 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨Z514,(R (R (R Z4766 u20 20) u76 76) u84 84),Z514,Z514⟩,⟨(R Z1655 u94 94),(R (R Z5166 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2450 u127 127),(R (R Z5783 u117 117) u120 120),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3641,(R Z7447 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z733 71),(R Z4866 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1838 44),(R Z5431 u91 91),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2694,Z6762,Z2694,Z2694⟩,⟨Z3866,(R Z7767 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4220,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,Z5002,Z1098,Z1098⟩,⟨Z2053,(R (R Z5568 u93 93) u117 117),Z2053,Z2053⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6974,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4636 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1461,Z1461⟩,⟨Z2310,(R Z5703 u117 117),Z2310,Z2310⟩,⟨Z3470,(R Z7248 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4802 u76 76) u91 91),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1736,(R (R Z5185 u20 20) u84 84),Z1736,Z1736⟩,⟨Z2488,(R Z5820 u120 120),Z2488,Z2488⟩,⟨Z3708,Z7510,Z3708,Z3708⟩⟩,⟨⟨Z774,(R (R Z4891 u76 76) u120 120),Z774,Z774⟩,⟨Z1893,(R (R Z5450 u91 91) u117 117),Z1893,Z1893⟩,⟨(R u62 Z2780 62),Z6823,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3898⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4343 u91 91),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1129,Z5027,Z1129,Z1129⟩,⟨(R Z2082 u120 120),Z5602,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4712 u117 117) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1559,(R (R Z5127 u20 20) u84 84),Z1559,Z1559⟩,⟨(R u62 Z2360 62),(R Z5728 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3525,Z7302,Z3525,Z3525⟩⟩,⟨⟨Z654,(R Z4826 u76 76),Z654,Z654⟩,⟨Z1758,Z5251,Z1758,Z1758⟩,⟨Z2581,(R Z5864 u117 117),Z2581,Z2581⟩,⟨Z3763,Z7634,Z3763,Z3763⟩⟩,⟨⟨Z808,(R (R Z4916 u20 20) u84 84),Z808,Z808⟩,⟨Z1948,(R Z5471 u91 91),Z1948,Z1948⟩,⟨(R u63 Z2836 63),Z6862,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨Z261,Z4439,Z261,Z261⟩,⟨(R u71 Z1169 71),(R Z5054 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5643 u117 117),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3373,Z7083,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4748 u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1614,Z1614⟩,⟨Z2401,(R Z5757 u117 117),Z2401,Z2401⟩,⟨Z3594,(R Z7357 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4846 u76 76) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u99 Z1808 99),Z5286,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2649 99),Z6717,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3826,(R Z7733 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z917,(R (R Z4952 u91 91) u93 93),Z917,Z917⟩,⟨Z1969,(R (R Z5496 u91 91) u120 120),Z1969,Z1969⟩,⟨(R Z2904 u64 64),Z6899,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31733 ok31733)
