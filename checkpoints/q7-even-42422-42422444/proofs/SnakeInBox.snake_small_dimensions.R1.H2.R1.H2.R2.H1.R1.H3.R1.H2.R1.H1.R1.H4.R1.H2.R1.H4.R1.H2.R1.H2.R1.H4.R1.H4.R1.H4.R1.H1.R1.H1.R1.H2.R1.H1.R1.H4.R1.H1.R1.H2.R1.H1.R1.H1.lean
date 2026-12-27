import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 127555698114586) (lf 90117)) (node (lf 12953329823) (lf 8634103132980131954716) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768226848774) (lf 1117010363385823290) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110461640) (lf 138004279803930) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 221195) (lf 963856091224653852) (lf 11140644902) (lf 221195)) (node (lf 1400875) (lf 1080983764853276712) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 136352864600136) (lf 117112149942421) (lf 117112149942421)) (node (lf 202317723713644) (lf 1130525565414785092) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 12013756563) (lf 14228185172) (lf 1044953873959813188) (lf 12013756563)) (node (lf 91882494649641645491191824) (lf 8486457131592242069548) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12765570287955625000986) (lf 8855401042256591503444) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1153058410315055288) (lf 127552476200968) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738707987) (lf 7822239228152575868956) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575917) (lf 8265105215404137693238) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214430691488) (lf 1130491476527284232) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326231) (lf 87970862596116) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3457383) (lf 12349341728) (lf 1204359)) (node (lf 2886000675) (lf 100059450884136) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 131407546245347) (lf 1130496975964553252) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 774704907479523466) (lf 94561892663303) (lf 118758665027626) (lf 774704907479523466)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151174) (lf 8634085142770878251080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 16846274670) (lf 974947) (lf 974947))) (node (node (lf 1220741) (lf 1008922873824018516) (lf 15973810286) (lf 1220741)) (node (lf 1499315) (lf 8855464070661142249516) (lf 1499315) (lf 1499315)) (node (lf 6241869909) (lf 9150621005030519259220) (lf 6241869909) (lf 6241869909)) (node (lf 140754267504860) (lf 828747003226963980) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 18143888236557) (lf 105563585773596) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 8634103147273783115830) (lf 4362477601) (lf 4362477601)) (node (lf 15772442787) (lf 1130493675819008012) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 5903651740395191353366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 8781415881189735350308) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 900825483422728232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302214727) (lf 136352327729216) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 16845684774) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302663) (lf 1035927978913873974) (lf 1044953872617635888) (lf 1302663)) (node (lf 130303739076749) (lf 1116987273641410604) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 119861129461846) (lf 66526426882121) (lf 66526426882121)) (node (lf 991349) (lf 84671522357256) (lf 991349) (lf 991349))) (node (node (lf 14429905047) (lf 1026940568519524363) (lf 14429905047) (lf 14429905047)) (node (lf 3691307031) (lf 7822284278442500816950) (lf 3691307031) (lf 3691307031)) (node (lf 6510338135) (lf 8412724223781565628506) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 828755799320117260) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 116558702215196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 1080969471201902650) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 1130511268542185492) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359031) (lf 96767089967126) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3408255) (lf 8781623046772594769956) (lf 319495)) (node (lf 88859811120682653817520134) (lf 15033172008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916739) (lf 9150566950839874437184) (lf 14295916739) (lf 14295916739)) (node (lf 7449927759) (lf 1130514568956166192) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 128652189450298) (lf 14899675230) (lf 11879456909)) (node (lf 11879702695) (lf 8412616112101741101100) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 131956428636256) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 828759097586614280) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416360585) (lf 774704901707366428) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 116560447045686) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348696) (lf 9150666047623862812768) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162383) (lf 15570403340) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 8043744272225569259548) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276696404162) (lf 15435874362) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266394278) (lf 1130522263792844822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 1071984264730230806) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 118757591285786) (lf 155659)) (node (lf 12953329821) (lf 819749693805658152) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 1053962166686400570) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1130496975696117792) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 1026906486276390940) (lf 122056931524646) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1117015860944044072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990910679573217476) (lf 8634031099575349706824) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192107185) (lf 138003205521478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243008891726479364) (lf 14630871130) (lf 1900614) (lf 1243008891726479364)) (node (lf 132504104607919) (lf 8043744281021662281772) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510733439179) (lf 8486484175180238897236) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056411) (lf 15570370568) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897410068490) (lf 8486322014807327686684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362559535) (lf 9150548930943806783542) (lf 4362559535) (lf 4362559535)) (node (lf 6778806307) (lf 1130500272620437512) (lf 6778806307) (lf 6778806307)) (node (lf 3277083) (lf 1044926382947483668) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3211631) (lf 882793492593016864) (lf 1335435)) (node (lf 12013838499) (lf 981884780365135912) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 8486403099391829803072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 137999715713060) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 1026915279751708683) (lf 12349472816) (lf 647185)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621101266) (lf 8634112164368642523208) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13651122103079349665842) (lf 5460866824533992112136) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 900819985864540214) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 8412697199984778100822) (lf 6241820701) (lf 6241820701)) (node (lf 210014640652382) (lf 7969687071156861091852) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 8855473083357955145782) (lf 141300197695649) (lf 141300197695649)) (node (lf 13134604253569890156580) (lf 1130511268005314572) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457321) (lf 828750302432985110) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 7969786163542802956324) (lf 10000343173)) (node (lf 11611185285) (lf 1008911876090232872) (lf 11611185285) (lf 11611185285)) (node (lf 7449731143) (lf 8412670166292385923136) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 1130534359494672422) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695903) (lf 109960223064122) (lf 909834889216999492) (lf 1695903)) (node (lf 1062946280693858444) (lf 7896071249239915102252) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769417) (lf 128657222615126) (lf 66526963769417) (lf 66526963769417)) (node (lf 991351) (lf 1044923083607244808) (lf 991351) (lf 991351))) (node (node (lf 10134659209) (lf 1117015861950873696) (lf 10134659209) (lf 10134659209)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 8634112174264247173210) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 96766418878476) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489035404) (lf 125354795368476) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 963880277192015930) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 1130525562193559572) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244351) (lf 972878684648833046) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 85770966892555) (lf 828759099599880230) (lf 1368199)) (node (lf 127005875298467) (lf 16643981352) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 8855464081656258527296) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090831) (lf 138004279984176) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 792721505079361672) (lf 12886007872) (lf 127557845844056) (lf 792721505079361672)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 131956697071716) (lf 136904298930377) (lf 136904298930377)) (node (lf 1117028512710705334) (lf 882806691161735176) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14563942537) (lf 7895981168451274506268) (lf 14563942537) (lf 14563942537)) (node (lf 2039993) (lf 125356540198966) (lf 2039993) (lf 2039993)) (node (lf 123710025212121) (lf 9150666053121420951658) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293455) (lf 6493929535256949604372) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 8855401011470265925660) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 963886874261880890) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846502) (lf 1130491477735243802) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 720660607472500762) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 90170691190816) (lf 548883)) (node (lf 123708011454621) (lf 11543085096) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502109321) (lf 1117015860944044090) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076801099) (lf 137999447277600) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 1105960) (lf 1044957170481479718) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 819749694074175532) (lf 129204227498147) (lf 129204227498147)) (node (lf 990910679573102740) (lf 8265105225299742343240) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507057856689) (lf 16845979722) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220755) (lf 15435874315) (lf 118760812511306) (lf 1220755)) (node (lf 132504104607889) (lf 8855401020266358947884) (lf 132504104607889) (lf 132504104607889)) (node (lf 120410684874907) (lf 8634085149367948017748) (lf 120410684874907) (lf 120410684874907)) (node (lf 761917) (lf 828743704692031500) (lf 761917) (lf 761917))) (node (node (lf 120407194820755) (lf 963856087936090140) (lf 120407194820755) (lf 120407194820755)) (node (lf 532527) (lf 8634058111277509328950) (lf 532527) (lf 532527)) (node (lf 15504023779) (lf 16845438984) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 107762072190996) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3441009) (lf 118757993938976) (lf 1597603)) (node (lf 15235080355) (lf 109955995090984) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 116561118134336) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224435015574619766954) (lf 138004279885860) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187979) (lf 864791188308672523) (lf 1071957878195994672) (lf 1187979)) (node (lf 90673421238057828838834188) (lf 954857684640153644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1108007568621101206) (lf 117661971955796) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2023603) (lf 5682263782215928414216) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856606773254) (lf 1008923973604081750) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416491669) (lf 981884780365168694) (lf 12416491669) (lf 12416491669)) (node (lf 15101305045) (lf 8634085150467459645526) (lf 15101305045) (lf 15101305045)) (node (lf 17248952545) (lf 720652910891106316) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223397517) (lf 8855301932278463594524) (lf 88521223397517) (lf 88521223397517)) (node (lf 140750441873568) (lf 12885426234) (lf 140750441873568) (lf 140750441873568)) (node (lf 125909316706469) (lf 1130525561656688652) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309867) (lf 1044923084546768918) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 127555698196516) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1080969471201902632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 8412679173491640680512) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929895) (lf 1130514568553513002) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 116557292929082) (lf 1507398) (lf 1140957193)) (node (lf 401455) (lf 8486367059599694495788) (lf 401455) (lf 401455)) (node (lf 123709622509769) (lf 125358956118106) (lf 123709622509769) (lf 123709622509769)) (node (lf 974951) (lf 7969732104954111623176) (lf 974951) (lf 974951))) (node (node (lf 12416458903) (lf 774704900767809564) (lf 12416458903) (lf 12416458903)) (node (lf 1107986675685277846) (lf 109963377180726) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1008928926708973774) (lf 9150666044325327929434) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260681) (lf 972878683977744396) (lf 3260681) (lf 3260681))) (node (node (lf 270367) (lf 136349911810076) (lf 270367) (lf 270367)) (node (lf 11953940559313576148996) (lf 1053952271081603130) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012120989734) (lf 1130493676490096662) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408193) (lf 1044942875756363798) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 117656804573195) (lf 101166210400294) (lf 9740061023700435124228)) (node (lf 1035927981531652230) (lf 1026937269984591912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 8855491103254022799424) (lf 1744981) (lf 1744981)) (node (lf 131407411994831) (lf 118759604789336) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 130857454469230) (lf 1812127763)) (node (lf 62125695688745) (lf 126455380754476) (lf 62125695688745) (lf 62125695688745)) (node (lf 9150593986187843240136) (lf 136354877866086) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1693419988264583256) (lf 972878683709308936) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972865490509791368) (lf 8486276978811053899804) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4094124059) (lf 136351656640566) (lf 4094124059) (lf 4094124059)) (node (lf 141302345490593) (lf 138000118751274) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227925) (lf 828747003763834900) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293661) (lf 8486484144393913319452) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 1035944469373550650) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 1130500273828397082) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 828755800259641370) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 792721500045443104) (lf 1138821)) (node (lf 8265006124671624773776) (lf 1008900880973791272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118760746287240) (lf 1080990361923141690) (lf 118760746287240) (lf 118760746287240)) (node (lf 13355938164705535475786) (lf 1130525562998865952) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 95118293049477) (lf 125351036780555) (lf 127555698245674) (lf 95118293049477)) (node (lf 1053937981860438154) (lf 7822239236948668891180) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48934106488855) (lf 9150548940839411433544) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 1130534361910591562) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408787) (lf 16643981323) (lf 1044957172897398858) (lf 14295408787)) (node (lf 1080969475564880016) (lf 8486484153190006341676) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9224362949183415074970) (lf 8855464092651374805076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056413) (lf 6493929530858903093260) (lf 2056413) (lf 2056413))) (node (node (lf 981870491076804746) (lf 1035913683047759900) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 483359) (lf 8486511180285328752694) (lf 483359) (lf 483359)) (node (lf 15772475619) (lf 1130484879725854732) (lf 15772475619) (lf 15772475619)) (node (lf 3195173) (lf 122055723565076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 747687702794911780) (lf 1409359877)) (node (lf 1351717) (lf 123151745237032) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 125357211287616) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742821) (lf 138001058676774) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 954863185621057590) (lf 118759067680816) (lf 1695889)) (node (lf 95119232770189) (lf 1026915279751823404) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 126458065109076) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 675614715594063880) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 1035945568885194763) (lf 12282159251) (lf 12282159251)) (node (lf 11946721428) (lf 1053942375476838454) (lf 11946721428) (lf 11946721428)) (node (lf 1826911) (lf 9150611998930776129622) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1044925282898968588) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 7896107269240841109532) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1008911876090232890) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 1130491477332590612) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 1044926383081701398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 118758262374436) (lf 13221798021)) (node (lf 56628540153895) (lf 963880277192015912) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107603027) (lf 8412697187890150195264) (lf 6107603027) (lf 6107603027)) (node (lf 7584211023) (lf 1130534359763107882) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473609) (lf 119856096297018) (lf 130854232637510) (lf 3288473609)) (node (lf 385063) (lf 109962706092076) (lf 385063) (lf 385063)) (node (lf 14564384969) (lf 136354072559706) (lf 14564384969) (lf 14564384969)) (node (lf 7986798647) (lf 7969741112153366380552) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139159) (lf 981870486713860124) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 8412616117599299239990) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926440472734) (lf 8634112177562782056544) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244301) (lf 882782497476739084) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 14362001466) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 138001058545686) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 122055857782806) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490069641) (lf 900805696441352220) (lf 127555698212902) (lf 13490069641)) (node (lf 26940786647049) (lf 1026938369496236072) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400632852) (lf 123158724870216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913600174) (lf 130854232694894) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161191059) (lf 981894678989979720) (lf 118760409858116) (lf 14161191059)) (node (lf 62126769446953) (lf 7896161321232462676012) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909905995) (lf 8265105231896812109908) (lf 52232909905995) (lf 52232909905995)) (node (lf 141303956185273) (lf 107761266884616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972878685320413320) (lf 819740897981153308) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11584825526706189451290) (lf 8486457137089800208438) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1013431976714764448) (lf 1130480481410842632) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211543) (lf 6051252713483388846100) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 8412724189696705167388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687948871) (lf 981902372551442490) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 1130514567479771162) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359063) (lf 909828290133966874) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 107762474844186) (lf 155653)) (node (lf 15100813471) (lf 8855464061865049227292) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 1008926169741606970) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 1130534358689366042) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 352267) (lf 981870490002604060) (lf 999890383050162214) (lf 352267)) (node (lf 58827026571307) (lf 1117012562409111592) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510599237829) (lf 7896161336625625464904) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662171696) (lf 1130534361507938372) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161240211) (lf 14228217940) (lf 13556596806) (lf 14161240211)) (node (lf 91882494649641645491159056) (lf 8634031084182186917932) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12765570287955624935450) (lf 9150548947436481200212) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1121531562716496056) (lf 111059801817096) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85231410240267290920763402) (lf 7896026204447548293148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575901) (lf 8486466144289054965814) (lf 4362575901) (lf 4362575901)) (node (lf 1859683) (lf 1130493675550572552) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 7969714097152671875092) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3359083) (lf 972878685319921696) (lf 1335431)) (node (lf 3422904355) (lf 864791188308672552) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 7896107289032050409536) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 1130500274499485732) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 774704907278172292) (lf 900814492534374444) (lf 15570649130) (lf 774704907278172292)) (node (lf 33538393350187) (lf 8486322023603420708908) (lf 33538393350187) (lf 33538393350187)) (node (lf 103367511432038939215151126) (lf 8855446071655795523656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 1130525566756962392) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 1008922874092453972) (lf 1044957173836922968) (lf 14295408773)) (node (lf 1466531) (lf 8634112148975479734316) (lf 1466531) (lf 1466531)) (node (lf 6241869853) (lf 8855491114249139077204) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 693631313126834188) (lf 974959) (lf 974959))) (node (node (lf 33537319477275) (lf 7822284264148849655836) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187618913386528) (lf 8855464076158700388406) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 6493947550754970746902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 828759099465662500) (lf 4630618117)) (node (lf 11611185315) (lf 12885426216) (lf 11611185315) (lf 11611185315)) (node (lf 6375989323) (lf 7896161332227578953792) (lf 6375989323) (lf 6375989323)) (node (lf 16175177963) (lf 1130522264866586662) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433735) (lf 1053942377691824182) (lf 8781623053369664536624) (lf 1433735)) (node (lf 1062946280693907620) (lf 7379562415175108132908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287332425) (lf 123159664394326) (lf 53332287332425) (lf 53332287332425)) (node (lf 958565) (lf 828750301493461000) (lf 958565) (lf 958565))) (node (node (lf 118209782145171) (lf 1026940571136852058) (lf 118209782145171) (lf 118209782145171)) (node (lf 7986405399) (lf 7896071254737473241142) (lf 7986405399) (lf 7986405399)) (node (lf 6510338127) (lf 8486511200076538052698) (lf 6510338127) (lf 6510338127)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084564) (lf 117658213859356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 1116998268757737530) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070777794724) (lf 137998641971220) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391803) (lf 1044931880639922198) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3441023) (lf 828755801064947750) (lf 581639)) (node (lf 88859811120685952419553286) (lf 15301640232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14295916691) (lf 8486511185782886891584) (lf 14295916691) (lf 14295916691)) (node (lf 7449927727) (lf 16845766704) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715081) (lf 136348502523962) (lf 1900728) (lf 10805715081)) (node (lf 16040468655) (lf 8633977040986658373676) (lf 16040468655) (lf 16040468655)) (node (lf 136903762026697) (lf 136354475212896) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577781975) (lf 792708305905909768) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563844233) (lf 7084324429206577840156) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 117659958689846) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 9150666049822886068324) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211535) (lf 8191327223218675843084) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 8265105201110486532124) (lf 10805829783) (lf 10805829783)) (node (lf 954873085387358340) (lf 15704342586) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071984270166999206) (lf 1130525562327777302) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260743) (lf 6051252716781923729434) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 122056126218266) (lf 286731)) (node (lf 15100813469) (lf 94561892663336) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964745) (lf 1080983764853276730) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 1130500274231050272) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1400971) (lf 1116978478555529244) (lf 15570616358) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 1080989262411497512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990910679573217428) (lf 8855392028460266979400) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303419363561) (lf 138003608223814) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981046450943836164) (lf 15033491552) (lf 15972810822) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 8265105209906579554348) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733373595) (lf 8855419056655101018196) (lf 121510733373595) (lf 121510733373595)) (node (lf 958525) (lf 130851011411976) (lf 958525) (lf 958525))) (node (node (lf 87421711769747) (lf 864776894657544220) (lf 87421711769747) (lf 87421711769747)) (node (lf 532539) (lf 8265123229802647207990) (lf 532539) (lf 532539)) (node (lf 7181492323) (lf 138001058430984) (lf 7181492323) (lf 7181492323)) (node (lf 3293467) (lf 96766955749396) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3285391) (lf 107762877497376) (lf 1597579)) (node (lf 15235063971) (lf 1026920777309929512) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 8633977051981774651456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498250) (lf 1130514568150859812) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385055) (lf 1053936877918584843) (lf 972878686393663536) (lf 385055)) (node (lf 59926672416781) (lf 864785690750566444) (lf 59926672416781) (lf 59926672416781)) (node (lf 999917878962176150) (lf 8855473093253559795784) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056439) (lf 5682227753418909384712) (lf 2056439) (lf 2056439))) (node (node (lf 14295474325) (lf 1117009265149542484) (lf 14295474325) (lf 14295474325)) (node (lf 12416606373) (lf 12214288438) (lf 12416606373) (lf 12416606373)) (node (lf 15101305051) (lf 8634058128869695373398) (lf 15101305051) (lf 15101305051)) (node (lf 17249018097) (lf 6051252709085342334988) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129505521677) (lf 8412580074508629049372) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197630113) (lf 8855491097756464660534) (lf 141300197630113) (lf 141300197630113)) (node (lf 13134604257418382180388) (lf 137998105100300) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195179) (lf 720658408449245206) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1044931881579446308) (lf 11074084997)) (node (lf 15369347237) (lf 1026926274868150312) (lf 15369347237) (lf 15369347237)) (node (lf 7449862223) (lf 9150539929242110165056) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 1130500274902138922) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 109960491499578) (lf 13154844740) (lf 1695919)) (node (lf 1433647) (lf 8043645201829859950636) (lf 1433647) (lf 1433647)) (node (lf 123709622509781) (lf 131955757547606) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147495) (lf 828752500516749320) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 1117015862219309152) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669463) (lf 8486367065097252634678) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025162959) (lf 8855473103149164445786) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178761) (lf 1044931879968833548) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 1017928978064244931) (lf 981894675969933370) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13208400242012121219142) (lf 1130534358286712852) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277119) (lf 999900282413105174) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 9060024331) (lf 792724798580326438) (lf 1122313)) (node (lf 819750800901554310) (lf 963886874261880872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569923) (lf 9150611986836148224064) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090799) (lf 1130534360165761072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 12885426187) (lf 1071975470918910040) (lf 1204243)) (node (lf 1071953480082866342) (lf 119858310889516) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101272265) (lf 136354743648356) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 101164197134344) (lf 2039929) (lf 2039929))) (node (node (lf 14564139169) (lf 8043555121041219354652) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 126456051843126) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 137997837049864) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326223) (lf 82473304375316) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 9150548916650155622428) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276696404100) (lf 981901273039798330) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132506789404901) (lf 1130493676758532122) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244363) (lf 87971265249306) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 747685503771656224) (lf 548899)) (node (lf 12953329809) (lf 954857684640038952) (lf 12953329809) (lf 12953329809)) (node (lf 128106595131529) (lf 1080989262411497530) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801067) (lf 1130514567882424352) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9887580933094851559428) (lf 327691) (lf 1044931881982099498) (lf 9887580933094851559428)) (node (lf 129204361715875) (lf 7084369473998944649260) (lf 129204361715875) (lf 129204361715875)) (node (lf 1761367) (lf 8412679177889687191624) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 1130522267282505802) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408787) (lf 15704612970) (lf 122059347443786) (lf 14295408787)) (node (lf 864788446912544912) (lf 9150548925446248644652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675210) (lf 8855446078252865290324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711431637323710524) (lf 666609715362562060) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 711654513434574986) (lf 981870486714007580) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3959873583) (lf 8855419040162426601526) (lf 3959873583) (lf 3959873583)) (node (lf 15772459235) (lf 1130525561388253192) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 8191237155624174780436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 15570567200) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 475176) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 117660629778496) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444022773874507946) (lf 1130534359360454692) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187975) (lf 900819990092513334) (lf 882802288686039088) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 963864884029112364) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1108007568553951382) (lf 119860995244116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 5903624711100845686792) (lf 2056419) (lf 2056419))) (node (node (lf 10256777031044682629126) (lf 1026938369496236043) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12349489316) (lf 1008906378532044854) (lf 12349489316) (lf 12349489316)) (node (lf 15101304989) (lf 8855446079352376918102) (lf 15101304989) (lf 15101304989)) (node (lf 17248952513) (lf 87970325725196) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682651) (lf 9150449837458353291292) (lf 121506840682651) (lf 121506840682651)) (node (lf 140750441808032) (lf 954868679756480570) (lf 140750441808032) (lf 140750441808032)) (node (lf 130307766132933) (lf 1130534357749841932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326251) (lf 90170020102166) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 107763145932836) (lf 13221601413)) (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 130856783569098) (lf 8855401031261475225664) (lf 130856783569098) (lf 130856783569098)) (node (lf 7584211051) (lf 16845717546) (lf 7584211051) (lf 7584211051))) (node (node (lf 2214731789) (lf 117656804573242) (lf 118759604551750) (lf 2214731789)) (node (lf 7449485359) (lf 8633941012189639344172) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930391) (lf 126458467762266) (lf 136904298930391) (lf 136904298930391)) (node (lf 974935) (lf 828753600028393480) (lf 974935) (lf 974935))) (node (node (lf 14563942551) (lf 85765799608348) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265145767599913156766) (lf 8634103170363527299168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293449) (lf 999900281742016524) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 7896161312436369653788) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 1080973869248479290) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777123) (lf 1130494776001740822) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440961) (lf 10066903062) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 819740903148535836) (lf 12349390886) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 1117009263874179112) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995625029) (lf 9150639008433912496192) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407411994799) (lf 138003608961118) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 909834881834991684) (lf 10134659219)) (node (lf 35737416605737) (lf 128654404042796) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 131957099724906) (lf 1794139) (lf 1794139)) (node (lf 206716307144792) (lf 999900281473581064) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 972878685320429716) (lf 8633850931400998748188) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3959840811) (lf 7896161326730020814902) (lf 3959840811) (lf 3959840811)) (node (lf 123709890961569) (lf 138000521404464) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277077) (lf 693635711173345300) (lf 3277077) (lf 3277077))) (node (node (lf 10625612834976808796176) (lf 8634058096983858167836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 1053958868151468090) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404873) (lf 138001058578458) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 93468823470106) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 96767761055776) (lf 1204357)) (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 127556839309448) (lf 1080992560946430010) (lf 127556839309448) (lf 127556839309448)) (node (lf 13355938164705535475754) (lf 138004279853088) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 6346382602072256233604) (lf 126452897726504) (lf 1071957877793341482) (lf 6346382602072256233604)) (node (lf 1053936882281627786) (lf 7896026213243641315372) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 47834326425623) (lf 8265123239698251857992) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837104) (lf 16846094424) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537312389) (lf 16644137080) (lf 122060286967896) (lf 10537312389)) (node (lf 1080969475564863632) (lf 8634058105779951190060) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9224371956382669815962) (lf 9150611997831264501844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105581) (lf 82472767504396) (lf 2105581) (lf 2105581))) (node (node (lf 981871590588432522) (lf 1053928081825677340) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 450607) (lf 8634085132875273601078) (lf 450607) (lf 450607)) (node (lf 15504007363) (lf 1130485979237498892) (lf 15504007363) (lf 15504007363)) (node (lf 3309861) (lf 15570468884) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 91270471270436) (lf 2483101701)) (node (lf 55528357437477) (lf 125351036928040) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173196812426) (lf 126456722931776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742765) (lf 1130511269750145062) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 963870384875814966) (lf 15570698288) (lf 1302667)) (node (lf 130303739125925) (lf 1035922479140782124) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882133) (lf 128657088397396) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 82472499068936) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1080981567373705302) (lf 14429642899) (lf 14429642899)) (node (lf 12349374612) (lf 1080963973643714614) (lf 12349374612) (lf 12349374612)) (node (lf 53332690034775) (lf 8855491115348650704982) (lf 53332690034775) (lf 53332690034775)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 8265042150715703230492) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730115) (lf 1026926274868150330) (lf 5033730115) (lf 5033730115)) (node (lf 1062977070778040516) (lf 1130494775867523092) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244337) (lf 93468555034646) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3539325) (lf 15570599972) (lf 1105927)) (node (lf 56628003266595) (lf 1117002666804314152) (lf 56628003266595) (lf 56628003266595)) (node (lf 6107619411) (lf 8486484164185122619456) (lf 6107619411) (lf 6107619411)) (node (lf 7449960551) (lf 101166881873968) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288604689) (lf 125351036928007) (lf 13557497930) (lf 3288604689)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 16711885015) (lf 125359358771296) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 1044926382142177288) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805747849) (lf 1008892084880736284) (lf 10805747849) (lf 10805747849)) (node (lf 1515703) (lf 8486403093894271664182) (lf 1515703) (lf 1515703)) (node (lf 1004422578034032798) (lf 8855473106447699329120) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260685) (lf 107761535320076) (lf 3260685) (lf 3260685))) (node (node (lf 253975) (lf 8486457122796149047324) (lf 253975) (lf 253975)) (node (lf 117111478853765) (lf 14630469690) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288167) (lf 137998776188950) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 15570485270) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900799099506311300) (lf 10470088732) (lf 1071957877524906022) (lf 900799099506311300)) (node (lf 1333091880732508196) (lf 1117010363385823272) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 102762974726246480931749908) (lf 125357748158536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317645164718) (lf 138004682702958) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 122058944790596) (lf 10403111059)) (node (lf 62125695639569) (lf 8043735273822407524396) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411)) (node (lf 136904835801273) (lf 1044942874816839688) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 7084369465202851627036) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 8855392018564662329398) (lf 4362575931) (lf 4362575931)) (node (lf 9445746397716005191840) (lf 1130484879457419272) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227927) (lf 6125039689778361270292) (lf 3227927) (lf 3227927))) (node (node (lf 10805829789) (lf 8634085118581622439964) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 1008923970718318650) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 16845586458) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424599) (lf 12349292570) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 10335338522) (lf 286725)) (node (lf 123708011454623) (lf 9150611967044938924060) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 1026940568519524410) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 1130493677161185312) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 614411) (lf 1008892087498440732) (lf 127554489466918) (lf 614411)) (node (lf 58827831877675) (lf 1026943867054456872) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307415701) (lf 8265096218100487585864) (lf 119311307415701) (lf 119311307415701)) (node (lf 202317723697200) (lf 138002265882694) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 14496235590) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 8855392013067104190508) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287405265141786) (lf 8265123246295321624660) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153058409375531192) (lf 118756383326216) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85232590831888008332066826) (lf 8043600157037493141532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 8634040096878999814198) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 1130494775062216712) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 90169885884436) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3391851) (lf 999900283084193824) (lf 1597575)) (node (lf 11208532131) (lf 12214255656) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 8043681241621995257920) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 138001058660388) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139275) (lf 11543085067) (lf 1044953872214982698) (lf 139275)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748119) (lf 9150593976835685220424) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 138004280361054) (lf 811091) (lf 811091))) (node (node (lf 1745045) (lf 1026937269984591883) (lf 1071984269562069086) (lf 1745045)) (node (lf 1466515) (lf 9150666019036560490540) (lf 1466515) (lf 1466515)) (node (lf 6510321749) (lf 9150639019429028773972) (lf 6510321749) (lf 6510321749)) (node (lf 974943) (lf 7453178237092054122508) (lf 974943) (lf 974943))) (node (node (lf 15944730714125) (lf 7896071240443822080028) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 9150611981338590085174) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426180) (lf 1130496974353940492) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309863) (lf 84672461881366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 792723699068698660) (lf 4630683653)) (node (lf 125905692565667) (lf 963875879145439272) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 8043735284817523802176) (lf 7449731147) (lf 7449731147)) (node (lf 15906726117) (lf 1130525563401519142) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1071984266475061296) (lf 1695879)) (node (lf 1062946280693907596) (lf 105564659515436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769429) (lf 125358687682646) (lf 66526963769429) (lf 66526963769429)) (node (lf 958549) (lf 720650711867850760) (lf 958549) (lf 958549))) (node (node (lf 7896026205551422750854) (lf 1035947770123173978) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 8043645207327418089526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 8855446081551400173658) (lf 6376087639) (lf 6376087639)) (node (lf 3318163) (lf 1044928581433901068) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084556) (lf 119857237147676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 13422362682) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1130514567077117972) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 101165136658454) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1044928583178731558) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 15704342568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698602707) (lf 8634085138372831739968) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 1130522265537675312) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 900825487650652224) (lf 15973417070) (lf 11879456905)) (node (lf 11745452199) (lf 9150485875051465343020) (lf 11745452199) (lf 11745452199)) (node (lf 14564368585) (lf 126459138850916) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 96766150443016) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139157) (lf 94568469331996) (lf 14564139157) (lf 14564139157)) (node (lf 1581241) (lf 119858981978166) (lf 1581241) (lf 1581241)) (node (lf 1585320401457315872) (lf 9150639029324633423974) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244303) (lf 1044953870201716748) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 8412679153700431380508) (lf 14966595743) (lf 14966595743)) (node (lf 1026930679425286276) (lf 16107044922) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108013067185963174) (lf 138004279771158) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293511) (lf 6125039693076896153626) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 8781623041275036631066) (lf 548875)) (node (lf 106113677893777) (lf 864785690750451752) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166948361) (lf 1117012562409111610) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 138001058627616) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1663115) (lf 3892641799) (lf 8191327237512327004198) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 1117018059967332392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972894631594852500) (lf 9150539933640156676168) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192074417) (lf 16846225478) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243039678052057092) (lf 15033524320) (lf 127557845057606) (lf 1243039678052057092)) (node (lf 132504104607917) (lf 8412679162496524402732) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066955) (lf 9150566961834990714964) (lf 122610245066955) (lf 122610245066955)) (node (lf 893021) (lf 6051198665889813790732) (lf 893021) (lf 893021))) (node (node (lf 120407194837147) (lf 10469457948) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362526767) (lf 8412697182392592056374) (lf 4362526767) (lf 4362526767)) (node (lf 6913024067) (lf 137997836664840) (lf 6913024067) (lf 6913024067)) (node (lf 3391773) (lf 12349243412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3375473) (lf 10737991712) (lf 1335443)) (node (lf 11476983971) (lf 1116992771199516712) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 8855337980866691924032) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444023324234498218) (lf 16845668388) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647199) (lf 1116987274916986924) (lf 999900284157935664) (lf 647199)) (node (lf 90673421238059478307651620) (lf 900814488306401324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061571222) (lf 9150620998433449492552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 5903588682303826657288) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 981902375571374166) (lf 14295408773) (lf 14295408773)) (node (lf 12416606357) (lf 954863182198292534) (lf 12416606357) (lf 12416606357)) (node (lf 14832853205) (lf 9150566962934502342742) (lf 14832853205) (lf 14832853205)) (node (lf 17249018081) (lf 6125039685380314759180) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663780156267462668) (lf 8486367050803601473564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115221553312) (lf 9150639002936354357302) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108474425541) (lf 1130514566540247052) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244331) (lf 87970996813846) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 12349374500) (lf 13221568645)) (node (lf 125905692565637) (lf 1035933474257109032) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 8043744292016778559552) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 138001058709546) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 475147) (lf 972885284000301124) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 8265006130714777223212) (lf 3288719403) (lf 3288719403)) (node (lf 119311441764553) (lf 136353804124246) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121147479) (lf 738665110377365512) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 1053967664244621323) (lf 14563860629) (lf 14563860629)) (node (lf 828762948696850582) (lf 8633941017687197483062) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025162911) (lf 8855491117547673960538) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211529) (lf 909828289194442764) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 128653330300956) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1008916274136809530) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 1130488178931875862) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309887) (lf 1071957876451164182) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40134925950981) (lf 9328607239) (lf 96768163708966) (lf 40134925950981)) (node (lf 1035923583015338118) (lf 981901273039798312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 8634112159970596012096) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058063) (lf 138002266783818) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 12886040640) (lf 127558248497246) (lf 1543675923)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 128658296356966) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583256) (lf 909828288926007304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14564139145) (lf 8264916049926136627228) (lf 14564139145) (lf 14564139145)) (node (lf 4094124083) (lf 128655075131446) (lf 4094124083) (lf 4094124083)) (node (lf 141302345490649) (lf 137999045009434) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178773) (lf 6051225691885624573972) (lf 3178773) (lf 3178773))) (node (node (lf 999887088878043286) (lf 8265123215508996046876) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 47833655337027) (lf 1008922871206674490) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 1130494776270176282) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293515) (lf 7969714100451206758426) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 91270202834976) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 963864884028997672) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906121) (lf 1117018059967332410) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076604459) (lf 16845635616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887652990688889487364) (lf 117656804573224) (lf 12349423658) (lf 9887652990688889487364)) (node (lf 783720904639398026) (lf 7379517379178834346028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232775721031) (lf 8634040106774604464200) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837160) (lf 1130525565817438282) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312403) (lf 16107044875) (lf 130855440597066) (lf 10537312403)) (node (lf 1080969475564880044) (lf 8265123224305089069100) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9224371956933029675162) (lf 9150593983432754987092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 81373255860236) (lf 2105595) (lf 2105595))) (node (node (lf 8043492070650799079562) (lf 1008892084880883740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 483383) (lf 9150566945342316298294) (lf 483383) (lf 483383)) (node (lf 15369789635) (lf 138004279656456) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 9932685332) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3482023) (lf 130852622024736) (lf 1089541)) (node (lf 15235113123) (lf 117653516009512) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 119859653066816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1130496976098770982) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 12214255627) (lf 107763951239216) (lf 1302673)) (node (lf 97318390292645) (lf 981879282807029804) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 123159530176596) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 666607516339306504) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044239291965446) (lf 1026938372113596502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12349489300) (lf 1026920777309962294) (lf 12349489300) (lf 12349489300)) (node (lf 14832803997) (lf 9150593984532266614870) (lf 14832803997) (lf 14832803997)) (node (lf 17248821441) (lf 7969714092754625363980) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 963875879145439290) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 130307766132901) (lf 1130485979774369812) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391789) (lf 828753600967917590) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11006427172) (lf 11074183301)) (node (lf 30239321546787) (lf 13422362664) (lf 30239321546787) (lf 30239321546787)) (node (lf 1728595) (lf 9150548936441364922432) (lf 1728595) (lf 1728595)) (node (lf 62129856929871) (lf 1130525563669954602) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 119855827861562) (lf 122058139484230) (lf 3288473613)) (node (lf 3154468903) (lf 8855301941074556616748) (lf 3154468903) (lf 3154468903)) (node (lf 15101272279) (lf 128657491050586) (lf 15101272279) (lf 15101272279)) (node (lf 974903) (lf 747672309632122888) (lf 974903) (lf 974903))) (node (node (lf 12416376969) (lf 864776894657396764) (lf 12416376969) (lf 12416376969)) (node (lf 1107986675685179542) (lf 7896107283534492270646) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1008928926708973726) (lf 8855464099248444571744) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178765) (lf 127555697999884) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 8043735265026314502172) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1117002666804314170) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 1130496975025029142) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 127553415725078) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 85770967138332) (lf 972878685722574886) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 981902372551442472) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 9150666030031676768320) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796814) (lf 15570763893) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403094675) (lf 954873081225707592) (lf 13153910852) (lf 10403094675)) (node (lf 62125695672361) (lf 131952938975276) (lf 62125695672361) (lf 62125695672361)) (node (lf 52233044189259) (lf 136355146301546) (lf 52233044189259) (lf 52233044189259)) (node (lf 141303956300009) (lf 127555697967112) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 972878684649324680) (lf 8855211860285916020764) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 3959840795) (lf 8043735279319965663286) (lf 3959840795) (lf 3959840795)) (node (lf 141302345441441) (lf 2056309) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293461) (lf 84672327663636) (lf 3293461) (lf 3293461))) (node (node (lf 10625756950164884652048) (lf 8855419025868775440412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 1080980466318344250) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 1130511268944838682) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 1044928582373425178) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1044931881311010848) (lf 1335429)) (node (lf 2617548835) (lf 1035922479140667432) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874296242312) (lf 1117021358502264890) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13355938164705535279146) (lf 1130534359092019232) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 702640716170477700) (lf 136348502523944) (lf 11409080362) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 8043600165833586163756) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 52232641372183) (lf 8412724213885960978504) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731804336) (lf 16846143582) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1286293) (lf 963886877550231636) (lf 15571026008) (lf 1286293)) (node (lf 1466419) (lf 8855419034664868462636) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 8634112170965712289876) (lf 1810525) (lf 1810525)) (node (lf 2105565) (lf 6051225687487578062860) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 1080949679992553500) (lf 1286173) (lf 1286173)) (node (lf 11732417493144888000542) (lf 8855446061760190873654) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15504007331) (lf 1130488178260787212) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 8191327227616722354196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 128649974464552) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478159274122) (lf 128655746220096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194661) (lf 137999849930790) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433739) (lf 1008906381149601846) (lf 130853695766576) (lf 1433739)) (node (lf 97318390243469) (lf 1053936877918699564) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 131955623329876) (lf 53332287348809) (lf 53332287348809)) (node (lf 1728691) (lf 5903651732698609958920) (lf 1728691) (lf 1728691))) (node (node (lf 12282224791) (lf 1117010364392734806) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 1116992771199549494) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 9150639020528540401750) (lf 6510338139) (lf 6510338139)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 8633977032190565351452) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1035933474257109050) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070778040484) (lf 1130496974890811412) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260721) (lf 1044928582104989718) (lf 3260721) (lf 3260721)))) (node (node (node (lf 73735) (lf 3359103) (lf 8191327236412815376420) (lf 73735)) (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430150867) (lf 8634058116775067467840) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833871) (lf 138001058758704) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 125351036928011) (lf 999910180299456586) (lf 9731940489)) (node (lf 909359) (lf 7896107278036934131756) (lf 909359) (lf 909359)) (node (lf 123709622493385) (lf 126458870415456) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130791) (lf 93467615510536) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 1116978477548240924) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 8633977046484216512566) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8855491120846208843872) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 118756651761676) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 8634031075386093895708) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 15033172026) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1130514567211335702) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 130851950936086) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 10470121500) (lf 882796791127900198) (lf 1138699)) (node (lf 1333088032240467976) (lf 1008926169741606952) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 102762974726248130400518164) (lf 126457259802696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1076488969238724782) (lf 1130514570298343492) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 15570862148) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 8265096202707324796972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 50033349713947) (lf 8486466160781729382484) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315186392) (lf 9127378952) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50029725442067) (lf 7379517370382741323804) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124077) (lf 9150539923744552026166) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564941984) (lf 1130485978969063432) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277079) (lf 828750302298767380) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 8855446047466539712540) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 1026938369496236090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 1130522264061280282) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490135) (lf 972878684917268506) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 111061009776666) (lf 548869)) (node (lf 10805813393) (lf 9150638988642703196188) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 1035947767908483130) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621449416) (lf 1130494776672829472) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1155211) (lf 1026906483658555403) (lf 118758396592166) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1035951066443415592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330671253) (lf 8412670170690432434248) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 2056262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 14362435670) (lf 14898937926) (lf 1220629)) (node (lf 132503030849709) (lf 9150539918246993887276) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610379350219) (lf 8412697198885266473044) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056427) (lf 122054918258696) (lf 2056427) (lf 2056427))) (node (node (lf 85232590957989897477251082) (lf 8412535038512355262492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362559543) (lf 8855401025763917086774) (lf 4362559543) (lf 4362559543)) (node (lf 7181475939) (lf 1130496974085505032) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 91269397528596) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3441003) (lf 127555698163744) (lf 1204363)) (node (lf 11476967587) (lf 963870381587218472) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 8265042170506912530496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 1130511269615927332) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 11543863340) (lf 1044957170749915178) (lf 253969)) (node (lf 24741897609229) (lf 8855256905078282829868) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881943) (lf 8634103157169387765832) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 1130534363252768862) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 1026937272601968724) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 864791188308705334) (lf 12282388643) (lf 12282388643)) (node (lf 6510321693) (lf 9150666041026793046100) (lf 6510321693) (lf 6510321693)) (node (lf 909407) (lf 84671790792716) (lf 909407) (lf 909407))) (node (node (lf 33537051025429) (lf 8043645193033766928412) (lf 33537051025429) (lf 33537051025429)) (node (lf 141300197695665) (lf 8634112154473037873206) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382426148) (lf 1130500272888872972) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408169) (lf 1044919786011836438) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 96768029491236) (lf 9463472261)) (node (lf 15369281699) (lf 981890277923356712) (lf 15369281699) (lf 15369281699)) (node (lf 6375989319) (lf 8265096213702441074752) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 138004279902246) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433759) (lf 105557411708939) (lf 107764488126532) (lf 1433759)) (node (lf 1062944631225090188) (lf 7822284272944942678060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426865737) (lf 126458199326806) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 87970057289736) (lf 2023543) (lf 2023543))) (node (node (lf 10805764245) (lf 1026943867054456843) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195735) (lf 9150612001129799385178) (lf 123710025195735) (lf 123710025195735)) (node (lf 3482023) (lf 828759097855049740) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 954873077803057210) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 16845537300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211583) (lf 12349259798) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1237127) (lf 3506559) (lf 8781415882289246978086) (lf 1237127)) (node (lf 100617059360931) (lf 16107044904) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430134467) (lf 9150593972437638709312) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090855) (lf 1130525564072607792) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879587985) (lf 900825487919087680) (lf 999917876880851032) (lf 11879587985)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 128658162139236) (lf 16711885013) (lf 16711885013)) (node (lf 16577650871) (lf 7969786148149640167432) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458889) (lf 7822194192156302082076) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 123157516910646) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401323098144) (lf 9150666050922397696102) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260687) (lf 8781623033578455236620) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 8634040082585348653084) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 16643981370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365787996326) (lf 1130534358420930582) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342663) (lf 828750302701420570) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 738678304516898848) (lf 286739)) (node (lf 123705863938193) (lf 900814488306286632) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906181) (lf 1026943867054456890) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930564976683) (lf 1130511269347491872) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155085) (lf 3892641803) (lf 1044953871946547238) (lf 1155085)) (node (lf 129204361732267) (lf 1117024657037197352) (lf 129204361732267) (lf 129204361732267)) (node (lf 990909030104334484) (lf 8043744296414825070664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363505) (lf 138004682096710) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243039678521843716) (lf 15301959780) (lf 127558247759942) (lf 1243039678521843716)) (node (lf 132503030833297) (lf 8486466138791496826924) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371)) (node (lf 892989) (lf 6124985642184786214924) (lf 892989) (lf 892989))) (node (node (lf 120407060603027) (lf 954848888547131420) (lf 120407060603027) (lf 120407060603027)) (node (lf 532535) (lf 8486484158687564480566) (lf 532535) (lf 532535)) (node (lf 6913024035) (lf 1130514566271811592) (lf 6913024035) (lf 6913024035)) (node (lf 3178785) (lf 972878684514615316) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3408241) (lf 127554086813728) (lf 1597587)) (node (lf 12013854883) (lf 105557411708968) (lf 12013854883) (lf 12013854883)) (node (lf 129206509461699) (lf 9150485886046581620800) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234301610) (lf 1130525563267301412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370723245044590002182) (lf 100064618299446) (lf 127555698294832) (lf 81605370723245044590002182)) (node (lf 90673421184014633310388236) (lf 11543199788) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1108004270019068054) (lf 9150639012831959007304) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023635) (lf 76974940848136) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1008923973335646294) (lf 1237015) (lf 1237015)) (node (lf 12013838485) (lf 963870381587251254) (lf 12013838485) (lf 12013838485)) (node (lf 14832853149) (lf 8412724221582542372950) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 828750301761896460) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223397525) (lf 8633941003393546321948) (lf 88521223397525) (lf 88521223397525)) (node (lf 140750441873584) (lf 900825483422728250) (lf 140750441873584) (lf 140750441873584)) (node (lf 128108474425509) (lf 16845471756) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260715) (lf 8191075027137100775446) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 999900283352629284) (lf 10000375941)) (node (lf 15369281669) (lf 1053947873035026472) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 8265105220901695832128) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 138000118366250) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1138746) (lf 999906881764573252) (lf 1187857)) (node (lf 3288719399) (lf 8412580083304722071596) (lf 3288719399) (lf 3288719399)) (node (lf 14564384981) (lf 123159932829786) (lf 14564384981) (lf 14564384981)) (node (lf 8121147447) (lf 90169080578056) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764233) (lf 1117018061242564708) (lf 10805764233) (lf 10805764233)) (node (lf 1107986675685277862) (lf 9150449851752004452406) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245099727) (lf 9150639022727563657306) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 12349177868) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 131951865233436) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1035937872303685690) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 1130491477466808342) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3350935) (lf 107762206408726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 105562176487435) (lf 7969786164642314584102) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 1008922871206674472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043744303020015894674) (lf 9150620994035402981440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058031) (lf 2056376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 954868683179196480) (lf 1071978769453793374) (lf 1812111379)) (node (lf 35737416622121) (lf 125355869110316) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711885001) (lf 131956831289446) (lf 16711885001) (lf 16711885001)) (node (lf 206716307161204) (lf 12349145096) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 828750302433935496) (lf 8412490002516081475612) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4094124075) (lf 131953610063926) (lf 4094124075) (lf 4094124075)) (node (lf 123710025179297) (lf 137999447662624) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 6125012668180596998164) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 8412697168098940895260) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 1026937269984591930) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608659657) (lf 1130496975293464602) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342667) (lf 8191075029336124031002) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1044926383752790048) (lf 1106053)) (node (lf 15101075617) (lf 981879282806915112) (lf 15101075617) (lf 15101075617)) (node (lf 127557845983428) (lf 1053968763756265530) (lf 127557845983428) (lf 127557845983428)) (node (lf 58830516477995) (lf 1130522264463933472) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 123154362794024) (lf 999900283755282474) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 100067101294636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232775720983) (lf 8855401035659521736776) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014896) (lf 138004280197194) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108525670547) (lf 16644104312) (lf 1044953874362466378) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 8412697176895033917484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956933029609626) (lf 8634103163766457532500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056429) (lf 7969660049559096819724) (lf 2056429) (lf 2056429))) (node (node (lf 981871590655615114) (lf 1026906483658801180) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 483375) (lf 8412724203990356328502) (lf 483375) (lf 483375)) (node (lf 15369789603) (lf 1130534357481406472) (lf 15369789603) (lf 15369789603)) (node (lf 3178789) (lf 118757188632596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3359091) (lf 828753601907441700) (lf 872488965)) (node (lf 8338730055520019054755) (lf 119852807700520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576127045770) (lf 123158187999296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194667) (lf 1130500274633703462) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433745) (lf 12214951990) (lf 11811733552) (lf 1433745)) (node (lf 97318390292621) (lf 1008900880973905964) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 125358553464916) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 81372987424776) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279781031942) (lf 1035945571099918422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101167016476820) (lf 1035927976698921014) (lf 101167016476820) (lf 101167016476820)) (node (lf 1008927827197329564) (lf 8634103164865969160278) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1157561459784024256) (lf 90169349013516) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 121506572230797) (lf 7822320292945868685340) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 981890277923356730) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1130488178797658132) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 91269531746326) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 999889283538534436) (lf 13221666949)) (node (lf 30239724216359) (lf 954873077803057192) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839167571) (lf 8265123235300205346880) (lf 5839167571) (lf 5839167571)) (node (lf 7584211047) (lf 138004279935018) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 119852807700491) (lf 15570763846) (lf 2214731785)) (node (lf 385067) (lf 9150449846254446313516) (lf 385067) (lf 385067)) (node (lf 136903762043081) (lf 131956025983066) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 91268592222216) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563860617) (lf 10469310492) (lf 14563860617) (lf 14563860617)) (node (lf 1107986125593821334) (lf 8265042165009354391606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926708908190) (lf 9150612004428334268512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 1071957875780075532) (lf 3195149) (lf 3195149))) (node (node (lf 253979) (lf 8265096193911231774748) (lf 253979) (lf 253979)) (node (lf 125908377182403) (lf 14227767354) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726957799) (lf 1130500273559961622) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 118757322850326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490004101) (lf 864776894657298439) (lf 999900283486847014) (lf 13490004101)) (node (lf 26940786663433) (lf 1008923970718318632) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400632900) (lf 119860189937736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796782) (lf 16846225592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 963880280480464968) (lf 111063828348996) (lf 12013707411)) (node (lf 62126769446957) (lf 136350985551916) (lf 62126769446957) (lf 62126769446957)) (node (lf 51133398212635) (lf 136355548954736) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185305) (lf 1071957875511640072) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972878685320429704) (lf 9150359765465805717532) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3959775259) (lf 8265096208204882935862) (lf 3959775259) (lf 3959775259)) (node (lf 1153045214564942040) (lf 138003608412254) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162391) (lf 7969687075554907602964) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919820304) (lf 9150566931048665137180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687883331) (lf 1117009263874179130) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803301) (lf 137999044624410) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490133) (lf 882806692369694746) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 101165807747104) (lf 1597573)) (node (lf 2885984291) (lf 1116987273641295912) (lf 2885984291) (lf 2885984291)) (node (lf 127557845983368) (lf 109964048269376) (lf 127557845983368) (lf 127557845983368)) (node (lf 13355938164155175485482) (lf 1130494776941264932) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 774698310208405636) (lf 819749693805658123) (lf 1071950177185087530) (lf 774698310208405636)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 8486511190180933402696) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011597586608) (lf 2056424) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295474325) (lf 963886877818667092) (lf 130856380121176) (lf 14295474325)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 8855473099850629562452) (lf 6510321755) (lf 6510321755)) (node (lf 1941725) (lf 6125012663782550487052) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 1116978477548388380) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 1130491476795719692) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 1044953870738587668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1044928583044513828) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 136347495383080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 131954281152576) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1130514568285077542) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695883) (lf 1026920777309929483) (lf 8191327243009885143088) (lf 1695883)) (node (lf 130304007577765) (lf 1080958476085575724) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769431) (lf 136353669906516) (lf 66526963769431) (lf 66526963769431)) (node (lf 1126035161941164210) (lf 828747002958528520) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14429708439) (lf 1117010364661170262) (lf 14429708439) (lf 14429708439)) (node (lf 3691405335) (lf 105565330604086) (lf 3691405335) (lf 3691405335)) (node (lf 53332690001999) (lf 9150666042126304673878) (lf 53332690001999) (lf 53332690001999)) (node (lf 3252619) (lf 91268860657676) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 9150485866255372320796) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 1053947873035026490) (lf 6644359235) (lf 6644359235)) (node (lf 1044961022799544484) (lf 1130500273425743892) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309873) (lf 828759098526138390) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3383707) (lf 1044953871812329508) (lf 188423)) (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698586323) (lf 8855419045659984740416) (lf 14698586323) (lf 14698586323)) (node (lf 7449960527) (lf 138000521019440) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 128649974464519) (lf 14497022040) (lf 10805715085)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930389) (lf 128657893703776) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130775) (lf 8781415865796572561416) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942549) (lf 6715389547731715719196) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 9150485880549023481910) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018337) (lf 9150639026026098540640) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 122055186694156) (lf 3326221) (lf 3326221))) (node (node (lf 778271) (lf 8855392004271011168284) (lf 778271) (lf 778271)) (node (lf 125908377182341) (lf 15301640250) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996386) (lf 16845553686) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3211591) (lf 1044953870872805398) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 954848891969896476) (lf 107763280150566) (lf 106507)) (node (lf 1333091880732491784) (lf 1035947767908483112) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530437) (lf 128656283091016) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 1130522266879852612) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1117002667811340360) (lf 130855037943876) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 8412670155297269645356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765570287955625001034) (lf 8634040113371674230868) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1153058410315186360) (lf 972852292208869384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738724379) (lf 100066027552796) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 8043744286519220420662) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564909216) (lf 1130488177992351752) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293463) (lf 720657308937617428) (lf 3293463) (lf 3293463))) (node (node (lf 123705863954589) (lf 8486529180390187106332) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821732469624815622) (lf 1080981565829988410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 1130525562596212762) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359067) (lf 999900282681540634) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d76402875ca55b37ac955c0e1057a0c4a954c8c306b637ca953c08701c20af491847d390821f4a952c22d05ca0a72951d1c30e0e03240f486792543378c94fc7271bcd4a76170826aa5371bbc470c713107e214c42847a9906a1ea2461c8c3072a238294cc6ab0d6a4a5625981530951230e93992790e121c1c4619295041208040cb8dfaa37702bc8dd8072a52f006c02381c903314a5693992790e2a49d28f0d1e103ed4a4e4158766a5230ebc0ae83b2a51f1c540ad816107614a0e0a383b091c31c1c470927324f20d9438487151be64a0c1d847498e921fda946c2e1106545e68bc8562a5131c6406380b503c24a24189528b8d921bba944c2bd03914a1e1b28332a50b2184400c85310014a0e0f08209032d210642188408ed31da40575281820e0cd23fec7fd101e219a3f9c8530fe549fe08e8334a4fb13542bd527586ca0ec2939c39f0e0e49d493952798e0e49e293dc707157a0e2c5695279a4ea2efa93bc0610e0e471412e921f1bdd49d61ca870707162d32939c38f167149c633f8676a4df0224383829b053200b406391b0a4db49646e6526b83c247ca8e1c1e7238549a6044870901ea06d40cc520181be48023b7c76f109a1d32933cdef0c2a37e22aac5551afd499638a87170e0e114434f8678a4c70b341678e34a4c3111c71e51b784f2387a6dbc0b5017646da6ccd2611b6e36640cf8d9c9b6f06a40d08db6a4c336e46f481a51b3d497e1988d7aa4bb1c1c33b867d0cfe10fc180525b9c26073c6ee523ba47637340e68dcea4b304c407880ed1b6d495e03087670f4602bc3308264a4ab0a2405791e70f55494e21f92430e8949460988dd49b0709cc13b8d82a49f1e4c926c83b0e9d48e603082772471491e06d92471c0d492e2248e3ca493017c0579209026d491e06c81671b0949163848493093a156c72252438e124906383923f811a10e291ec0db01b2360291dc1cf03aa37a291cc03900e148de71f85c71d0948d64268756a37f46fc17f52339bda171c6fb51478d521c4c8a38836a39b169c35491cd102148c6028809aa45348a4916479f8f3e21343d547bf8f7e1e82917c76110961d52916c087008e026a915c7070ca6305a914c719029e05240e152078e32011c02481c68e8b11142248e848e771e743d2873b0e8a1d2c3f29206a44f1d940575207a40e01d2912c0af07fa1d94911c83b0fc1488603080631c79487e10d829ca43b088412f521b8b8e0ef420152199cbe485e1de849d08054856016829ca42747cc70552118892397a8e1c0892385483e038800302610c0618080aea41b482405747438e8602ba905c83b0ef529463838a4f0ca62942904c77b0f7f20ec3b247438e861d9a180c76906021d143df5207800e0ff2902c081010637ba901c0d91b21480604381b9236d47fe4258776a3fb01c48fdc0af237746ec3a5478990561e22713ce271b06102471451f9873e07ca8fbc7a30e871d0c3be8130a3a7474c3ce51f583aa04c28f9c1b123b947c60ad8334a3df212c3ce51ed909a1e128f5c2c923d3089c14e47dd90961f728f3c84d0ec547963c781f4a3c707cc8f0c0af23bf46ec3c751dd8e12476e0448196a37346e40d080871b65476605a8312a3af1df441587a2a3ab04c4038877723a7212c3a551d183e604243c891cf909a1dba8e6c85f106d472e4298824a3931e9405787450ed1470e38491c28e7f1d6439f87710211471e04491c2a38b088412e51c381f6066a8e0c2fd237f02bc8dec7b92377212c3b051b9833a067c0d08dcb1b6646de027809aa36b111c74751b39c6620ce112826a8e8f1d1c41951b18e1246be044819aa35b08bc11886bea35717d437e47498e92211a8d4c14106a5469e10381c8a34b1b5c1fa84a0a3470c8419a51a18dc20d74380519f8dc21cbc1b08700a32346442b151818e5646028cec141095d466e1158032a333158c362845710161fd423c4b2185f22c828cbc22700a209423e0c85f0f8146560658558a3270da419a51918fe6214c404518f88ba133c8c6c535023e122a8c5c1250669462636f84db230f1cbc8c2c3670e011fd642187f48fff217c3ff51838ffe217c41e51818be21bf28bfc0e7062521762fe86fc8ff3217c3fc430986220c2406646878d0e1c82416c7290d02217442f882ca2fb1bb48bdc56122f32104421880aa2ef16ec38f8488a2eb1b1425c845708ed45ce00d802f07c545c63968704a2df1cb43988606a2db1e7442587b8a2d71f8c8b4c82b0ef9459e05f80c50065459636185ab22c71c4c40a884310a908ae114822b0d7d458634a869f05c61144066515f8e5e1c128aec6dd0e05456e1e183c5065e1afa8acc4e90e09455e0638218a2ab0194072807aa2a70194209807aa2a3039c1d28318a29f04441218032a29b0b8c33d44b189621abc25545559b1e13ec6c945518aaa03242a8514b88ce11a435e83332293093c1238032a28f217c427514585ce0a628a1c22d0529450636086ef0b4e44fe41f881390a6204a89ec6bd0d5e079c1a8513b8a3e140289cc0f90206070a89bc83d226b217c42e51338e5a0d8c898c4ed0e0144be8978d13097634ca897c4bf098a3402378c6c10d9e1bc24d8c9b106f60e0c4ce49b193620dfc5e04ad587060e1456a512d93620e044ba512b88c2118c019512988b613fa893c2f70c7e0ab2376c6c10dd9) (ReplayFast.packedGroup 6 0x31c05d805d0e121c1c951926b1c0e49849918e3b1c6a49bc14e829f005a00c41138199087a387c0ce8e3f010a0e3442687570122368c9738e3707420b4413c91c0871b1d8c3c880af071a07ca71dc8b124c247dc935817b256e072c06480c700ba1c1c04182d7015e1d9441d87e11c7638fc30a8e490cfa171490b8e3ca64700dc01c8da324d236ea71dc8b124c247dc06480bb00ba1c24383843d1c7a0edc1e0849d07f6102471d52a3819202ec384870725464c5e2218447260710e474252a3a5461f8441d8765254a07840e5805d262e382406b93031cae021446380af26370b7472c5317a5461f8441d876503c2072c02e808305ae4c2c057530787420c0a713c0c90176017403587090e0e38ac21e8e29076e0f0424e8e2707f54c1695288331c414a8e9519303a54a0cf40f081cb0192031c06080bb00ba1c24383826b005a00c40cc843d033a384c72880d701060b5c057876110961e3c1c781f2a5474a9419e91f702f64adc06380c100ba4a8c30a82710b8a485c7274833818e030441952a3867a4a8c8fb51b3867a031c06091b2a547031c060805d04e2171490b8e8f118e3a3294fc40907f947e62e2826ca3ef470c0f48de31162374c6f2929f118f032406387070bb219f2458c1e103d2470c0e580c9018e017438388c723ee373c6f180d705b24c0c4589305015e1d9441d87a123f209d46e892d51baa088413285c50cfa4a7a8fcc0c701761c1c8e2825d243e3752458d1c323ee0b640f08dcf01ae231c35b86ab04a60d5c02e87150766375c13b83a111624a8a8fbc1e100d647dc8fc92fb81ae48f470551f9a3ee231c8e186b70d56094c1ab817b256e07840f481cb0192031c02e930704ee09d47338e0b1c464bec415877d0f2a4c5498f91f8a60f231c0e582d923a94c0606380bb0e0e471412e921f1c11475602e920f100a1e9412e800f000a47528fbc8c703d2072c06380bb00ba1c1c98382d923ee4c0490788050f4a471412e921f1ca9483e02e87530efe483a8fbd30705b2231c0f081cb018e017406b80d11b3e49a49738db91c1203b48fb91c4a6034c1c16c88c703960324063805d0e0e4c0441587670f460974131800b0b8a02bc33e9313889646d2980c8c726264c5498047bf8f7e098a980c1e10192031c3839300a6274c1c46391c30d6e1aac12983570e1228a2983d307018e02d498b831903c209d498588c723861adc355825306ae05ec95b81e90396032402e931325f620ac98f931b03c207a499093151d4e1a3475253219c361a3470e531f8e124c761c58b30a63709d40bd92b7018e03240f480b5262e0c6498980bb0e121c1c30a8727263310e474a53158f2a1df40e580bb00ba1c24098813501d614ec0cc819d03e94c4e98c92d51caa4c5472b5307818e02d498b831903c209d498581e9260e4c4c98cce2f1c621c9c3468e32a62f078413a930b03d203240638707073e4c1c9898e211c5e49bc18686790e4e38ca989c1e925aa395472b9313262b1a349885313a5aa032406387070cf24c463938e58a61f20ac3e5530d9c124b54702530b81ae3852983c8c702f64adc0f081e903960324063805d0e0e4bec415877d0f2a47e470c93019c361c9c9718e1ca3f3072c05d805d0e1204c40f980eb2601231e1a088c6a3bf02bc8ef81f8918f07848e1805d0e2a373c06b82d923f20ecc944827707424a8c1ca88c6a547470c0f08dcf074207a46f193030396031c057876110961ee4181867f254547e68e191f91b3600dc0f48de326060b640f08dcf01ae072c02e80c7260a02bc3b0884b0f1e1d5405a80bb0e124c1c0cc819d03e60244984c39f053e0c4a983d1c303c2373c07a8db50352024a8fcd1c303d2378c98182d903c2373c06b81cb00ba031c98280af0ec2212c3c7874b24d236d401c807104ea37448fc92a6a60b020c03f8dd525ce366a981c4471bb54c060ce8198a5ff110c05752898682375a8fcc19d03c2470c0e58dd11b9e47e494452fd839602d40638717058e38148fc8312a5f70b5411080830e0e1d9c3d180af04ca171432e867d236a3a9a97cc0f103aa020c1bb834103064b3c97bd20b0f0d4bd69398bbea3cf005405791e70e794bce40287b0a5e31a3433b4e238e0e388c72591e9811647a2977c2e30cf94bae9758e02a5ab089c96a52ed887a38aa975c3771cb11f9e3e787e6a5d30b2c97382d71c694b9e0438707056e0a62972c707087e492c72482e325c71a3433c522fa45e02ba970c2e30d294b7e01c805d01ae067c03992dd8ede0422935c0d701a2381c9358da2a5b703bc0768ded2386374a92cc70924b204c404480eb033148ee0e591dd24754b661bb8e4aa54b022c95247d38fa60e8a96bc0e106254b56383808b056a0a6a969d24f03e54b469268758a59f03c409852cd86ee0a1a965c51f08b614ec28052c781ce4b1a964c06925194b1e0f091b1004200b48e180890d6e1aac1ab82e104da033495e8318a58b020c14352c3a5164b0613d92bf8f522112949d293015d4a2e360928aa57b19b435986ab0bbd065e04487190e120b8418980b501c2065c8d880f503914aee1c082f307454ae638b870705920b1c16f829ca54b1c1c95252b791864aa41ad91c30d6e1aac1a847c390a61f0a95ac05d01ae073c0f9813124161e4a959c7190e121c542c08550a5630d641a852af8f62)) (q (ReplayFast.packedGroup 6 0x1aac38386b51bda381c0f283571c8a07f41c484fb1c7e10f471e84b30062127414e8e3506ee0e3c5974389871e4c7a0fec0351c0e07947229261018e04bc35b86ab06ae065c6f680810396032405d805d0e121c1c1c48e490cf219fc0fe8e35053a0a64018829f087a38fc27d8393061a38dc06c82d106010e4e384838d968a0e545db41fd806a381c0f28e45025e065c6f687090d561ad41bb81fd176e15142598bb483fb031c01a8e0705ae032438383891c9219e433f81e51c8a49840fe838d1c6e0e9471c438d832e37b404081cb016a02ec02e80d906020a7c15282a11b4648c470f4389806a381c0f287271c89098602e8275007601c201ac1cb071a0e2401a80d703de031c05d805d0e2a1c1c16c91d504ea0e4c14c865501e24b3c95a877b033a068441d82610f920ecc1ce83771b4a4a9c7104655832e37ea1c9c38903960e34718812f0d6e1aac1ab8035032e032406386b30e0e0e4c95b8df104c20c3433c8e03246617a43298ba88727072c06b82d923aa09d40f780c9018e017438487150e0e020407892cf256a1df43bd882b107609843b387c907660c34057839d0cf20ddc0bf91f7172219545c94389871a07bc097819703da00d406b81cb018e01746f680f1259e0e2495a877b1b4606740cf883b1b761f246db83931c6a0b5c3a7c37707390e360f7812f032e07b401a80d70396031c02e83411bda02040788e390712368c1c6819d033e36ec6db829f072638d416b83770eee4a9c70f81650076087c72182870f5a1eac41d884d0e9e1dec3c88073026612f40fc47779b7638e438b833105850e4e14f805d25ce0ae471b8e1f05a209e401d82fd00e249343dd438d8712368c0cb8ded006a035c0e580c70176017438381f305de1e541c98377105638d43de829d05324b9c113829f1c6e387c13c82fc8713065c6f68081006a035c0e580c70176017438381a103e60bbc3ca8377105638d43ad8299053e00dc04842ef81e202040c187090f0e1e1441d884d0ef61e4409981f5092615742a84035871e0e7c06b8197039602d4063805d071209846f68081259e1ddc3be884b10561d543a58767071a02bc01a8e1f007601c413c8e3706264ba414f926b1b4500d606b80b5017601741778071006a00dc6d192a7013638dc15c926285df065c6f68081073e035c05a80c705de38dc95383131b460a7c01b926a871b032406386b30d561c1c9258e490cfa0e8471b92e50bc909860cb81cb019202d406380bb0e121c1c718838d1be24adc1308deb25aa0c64700868d1c0610e4933426181ae065c0e580c9018e01743838275043a475490782db100a380c3d28260871b072c718838d01ae017404092cf0eee1df4425882b0e961d9c3d188b11b4e38ec01b827500e138c606b8277059e4752458c05d03964b3c3be882b0f461ddc425874b0eaa0e3406b80c9018e1c1c4588e3123aa01c416d8005007647dc130c2612423171433e4e3181ae02d4063805d04ea0c4c18c829f255a484416d91f70d1a395c96a8e30a55b020406380bb0e0e086c002829d1b4a49ae0d08090a42302040e587a30192031c38382650b8a19f492b91f79cb24b5471948b180ba072c967877d10561ebc04080b5018e088416a83130cbb0a7c966438d81ae072c05a80c700ba0e3404092cf0eee1df4425882b0e961d9c3d187af116209dc13a8e3b25ce0c4c18c92ab053e3884718822105aa1a3414480af04ca19747194e3b8396032406387071c46088416a80af04ca48442e2867d1cd50e261cf81ef032e1c640e28389071a020438c81ef032e071402e81cb071a4b3c3bb884b0e961df441587a3116209d413b877b10761e1c078819d018e060c71d8e2305024b6271dc0c725ce4aac97c8e209163035c0e580c9018e017438391d500e20b3c16a82db000a00ec711826125ce171433e8e58871b035c0cb81cb018e0e348ea82cf05aa37c49738dee871b065c063827704ea4ab46f84389832e067406b812f0396032405d805d0e121c1c6f6808101e24b3c3be877b105620ec3b38787030606141c484391c7d0e2604081cb0d6e1aac1ab92730712108c05741978396032406380bb0e121adc3558707238607a40f088b123ee0e340cb835724d6391470393231c7638d4937829d053e00b40188199087a067471f808525b60e8498f8e37262a4b9c4158da30eb6024296dd32324d607cc95a879525b620ac6dd875b24d202446d14197819202ec3848707254a4c943ab9317032d1d5e0418e52832f065c141d2a51ca5065e141838d23ee072c02e819700061d5a0cbc283071a47dc0e580bb00ba1c240cb819901d61d5e098877d10561d9c993419783c201ac0cb92fb032e0b5c0ce9325071a47dc0f081cb00ba02bc3b0876525fa212c41d87570f1e1dec15281352652382a0cbc19d264a072c02e819705064c9c97ec38d23ee07840e5805d0ec21d94425883b0f1e1dec098813501da4bf4994c54103e94bf66cf92691b710a0e0f0930a832f0674952817b256e07840e5805d0e321c5404780d103921d5c14f8283054e02bc3b0884b0f1e065c97e833107611d5e06881cb00ba02443ab884d0ec64c9e16b80aea64b07a474e438d871a07a419e88b11c8a4a9472a817b256e032406380c101761c24383826b1d4a00c4463843d1d4e4a8e30a8e94871b22c40f081cb0192) (q (ReplayFast.packedGroup 6 0x4a941688181032e48140e5805d0e2a1c1c6388797015e29443b28de91c120ecc41d8377177e1f8430a8c5c94a307940c08035254a0b441a48c71032e48140e5805d015e1d843b3884b10561ee43e587270f0e39541bb839d067a20cc5288e2e98e3065c01a92a5240a072c02e8e1d1cb24bac0f28ea7236a02bc3b08767109620ac3dc87cb073a46cc528c27905420bf21a4c035254a0b440c08197240a072c06480bb00ba1c2438383491c06387497581e303ca379c75380f1236a02bc3b18765109a20ec3c287e1031213ec74c843d1d1e0edc1e0849d07f61024741434980ba065c01a8181254a0b4490281cb0692294430a8797015e1d9441d87e118bb1e5c06480bb00ba1c2438387270cb631740f28e13087a38441db83c107fa10247074c5d819202ec02e87090e0e3a5421e8e8b076e0f0474047979c3e112c3cb434386860cfc8a34349a40a4aa41a48a519c121f260f287bb8e4e39521a4c1cb06ee1c9c1a487ab109a1d8c0578e1f0f2f11240f28e8a86931c1c14582f3147906061d08797006a032438380c70cf21c540f783b30302294495282d1032e1c5c62e8e031cb219541618225006a4a940cb92eb1c06072c06380c100ba09ac73d833d06920e746f387bb0f9131760cb8035254a48140e580c9018e030405d805d0e121c1c32c91c104f23174135930524f200c4112861525d931760cb8035254a48140e5805d0cb202bc3b3882b0f961d84425878f0e121c1c19e839d0ca64aa462e817f03e5294617a82f7145e0bd417b80c90e0e031c33c8197006a4a9452892ea83031c540f7803501921c1c06387970cf20ecc95281970e12391c1d08c5f178231c41428e591bde1c9c0c0817f072a39540f592b51ba9391e01a92a501921c1c06387970cf20b4438a81ef0766065c0e5805d074248143838301178231c432f92ea8f2f1c5438b87970d351d163a28e8f08823a62711c761015d1e5e38a8717006a231c34f465587420ddc5554303a54a395a01ace41018e1c1c3cb803503c6195405d805d0606386406b91c91c8e399c1d08e210436088414e8e548607388c06480c70e0e1e5c33e85c5006a078c0cb81cb0176017438491c9060637a406b91b9237a0a74018821b087a1e740428df8a37b48146f782210f3946e62238df6860700d40f18e1501ae02048e48e2301921c1c06387970cf219fc0e5805d1c8e47dc8dc80af074246f418151f7818e1c1c05d84471cbe0e84710821b04420a7472751c984ee46e232ec65d1c0146e63cb8e631c8f032438380c70cfa1acc355865d0bc9388e16c879705a238dc32e8e468f2f1e5c510c2dd05b239223cbca21006a078c32a81970396031c05d805d0e0e388c7248e031c3a3a9c8da8081015e1d8442587972372396414e82990436089c14f8e3304ea00ec11e51b9832e380c04081cb00ba46d40578763109a1eac3c280c9016a02ec384870706ee0884143829f2372061c27d84391d31388e5108655032e1c9c7228dff1c4639541bb91c908923a2a8e4ce231caa08840cb8dff0102072c06480bb00ba1c2438380af0ec61d94426883b0f561f8414686151d2a10f474583b70782171c740d29f1d01388e0cb8dff0102072c06480c7017601743848707053a00c410d8227087a38bc74a8275088a1e742e38e8a91631c2438388b0944300d40f1930a9163384c1bb861509f630223ced1c904bd00d601a8dde8eef1acc35587070bd2305a32ec0c9018e1c1c9714655806a07ac6ef41fd8cfa19e434685e4806b072c063805d0d6e1aac097803503fa1ddc16c834106ae388c3ce8a2123ee034432a81e50cba4c046cf87a125ce20ec70487c90e9d19561a0812f032e07b445880f106820b6406480c701760174383865506ee483c131825d0b8a086c33e829d2621483e0e587090f4a20143bf81370a8215141c98205171547de0e5834105b2388c8ea4e1f88923842458c19703da39cc73383a5072622c45934a21806a07f43bb8341025e1adc35583571c461e7416c805d05da036470f91f70cba2884753465d8682388c3ce871503ca0ecc32e4a2181020b649078e5506ee2882907c1cb0192031c05d87090e0e0a7414c8031053e10f48e084451d2947de02e82d90682388c06c8e1f22db1c9c7504e3b853e0a6270fc0c9018e1c1c33e86790b8a19fc70f82628f3b0b640cb80c9018e02ec383878724ee1e7442587b90e4e380c33c867f1c7637c406c83029c77032438380c70cf2065c3468e009c47065c6fd827504ee0d0416c81cb0192031c02e87070102388c705930b261a08841bb839d0f921f2c41d882b0f42495c13292111c39388e13a82770682079474e80c70caa0ddc7118e3b074a0e4c0bf853d12f607fc5a34e3b9c9a4b5471246558e1219545984e21859e032406387070cfa19e42e2867f04be387e8b683029073214c41c86a88eef0e7c0fe8035025e065c35b86ab06ae1ddc3c3865d1d3922c604082d9018e02ec02e870706ee05fc72a829d05324b9c10d829f1b620974068803701221d763ae87a48f470e2c510465d81020d0416c81cb016a031c02e81e5259e1df441587a30f5e4c0413b82751c164c3418982210cb91ef614f82868f7720ec3bd92ce8f0f37fc0f28de88eef0d0409781970a7207b498f838b0cab14f41018b3283fb00d409781970192031c05d87090d6e) (ReplayFast.packedGroup 6 0x472602e87071c7a393c72f808b05ce0a7413b821b04bd46ee384803508a2156c249805d0e0e3a441de84030b8a19f41738e52a37311448dac6b30d561c1c0fec2e303f93a9607883412491065e0cb8e9c9d0717a42e38c169d030b7c973417d82fa00520cbc19722d9389e05c83189c1f00dc04a4dcb8e4e3a626e4c44f2485370606c80d11b4d36a61108d7584ee1e7262ecdad058a19561528654832f065c74e48c781161c1c173829d00621c24227843c832f13ec38487071d2202342278438806b065c01a8dfa9163124c0994035806a3a1a3e4cea7093a379a3cbcea10e4e3a72047c7bb1d3100d635a808f03ca1aac0f184b3006a4a946ef8e530f2e1c2474e8377093a2fe23cbc08f01921c1c0f280bb0e123a7427d8796811f4c2c0478e8683470ddc0d147bd8e4e4a8a3b5c76b015d1eee3938e948c27185400984288693378c27d8ddc86871c9c74542ef88462f8a0d1c19d1c22067c0d08dc31b564a9c6db87bd1c51060674587271d1d023e46383490302065c01a92a5240a072c060805d18e202bc3b1884d0f0a1eac17781a303c60794309808f0f76060c306800f01de03c41438db5053e0d0c9008dd1054e366a3ddc035254a065c97583770f91184e9028613031203c49504613a5d60ddc3dd408f833a065c01a92a5240a231c0e5805d069231c405782ef034607940f1876510761f843b1884d0f561e140c0817f0c1a184c0478d7518ba36a414f82871162087c6e84da9816a02ec0504d75a54e317674187271b65023e04781a51d061c9c6e54613839600d40cb92a5240a231c1a48c7100ba02bc17781a303ca184c6d48e0e9163065c01a92a5240a0a1c145821f1c6638bc30a8e268c2700d41a48197254a481446381cb00ba31c405782ef034600dc309840b02be3a6a309c197006a4a9490288c7039601741a48c71237518363dd8e5886871adc355928d06620d42177c8c7069200d40cb80c9018e030405d87090e0e3a0421e8c5d078237d20d1c197006a4a9490288c7039601741a48c71015e1d9441d877b0ec2212c3c781a3068639641778e088687068c0cb8035254a481446381cb00ba0d2463880af0ec621343d5878506ee060c008800f01e20a1c14f91b508163a6c6ef814d01de371a0d1c197006a4a9490288c7039601741a48c71015e1d8c42687ab0f0a060405a80c7018202ec0ce81a30686366424d83771d4a062400780ef050e370414f80530135126e704819f1b790d0e0d1819d032e00d49529205118e072c02e834918e202bc3b1884d0f561e140c080b501760d0c1bb91b9031237240078da9050e0a7c04d8dae86870a0c01a41a38e321c54458855d0afa07ac1a18e150a4605f40cb8035254a481446381cb00ba0d2463880af0eca20ec3bd819f23f236d422d81a286871c5438c88b10afa07ac2ae8035254a065c902834918e2231c0e5805d015e1d8c42687ab02fe06043b2883b23723724291817d033a1dec05a80bb1b5247248fb849b034602746cf41a3832e00d49529205118e072c02e834918e202bc3b2883b0ef61d84425878f03464b3c0fc833d24e63a847298d750c1a184c1a148b1806a4a940cb9205069231c446381cb00ba02bc3b1884d0f5605fc0c08765107646e46e4817d033a1dec38488b103d6154424991f723f204cc6e751f9833e46f46da51f7832e00d49529205039646f48e4cdd51b3637446db87bd843e1ef28dec05d026537260d08e091c0a087c1538286916306041a4819702fe46e40f688b1033e372435b814b066537266e587271b91383e06480b501761c243838439013a36b427d8db09b5300d4952834918e2231c0c08197240a072c05a80c70182015c0278da51d4a36a2458c035254a0d2463888c70302065c90281cb019202d406380c101761c243838e1d1c12386475288b11c1e0f0421e51b9833a00d40cb80c701821adc3558225254e09ac6cc8331027a0d42177c2ef0f7546d60cb8035254a481446381cb00ba0d2463880af0ece20ac3e5876510761f840c080b5018e03041fe85c5236709c4189833d073e0e72752c05d015e1d9c41587cb0eca20ec3f08763109a1eac20483b907fa1714136827104360cf4143930907393a0e6f18dc91b6203c40d281829d0300d495281971cd34adc9338e02885718542154e4786ea0dc48a342ef832e00d49528def039601740f58dd5259e0bbc70dc38703e531c616b931a98bb1d9441d87e1076e00c402e840923f20ff2528cdf5007a102403948c786921124750479788723a421a4c035118e3a7a0c0c181019202ec38487070692397c22084391cc1004e16b83770022004c0c4842505190d260cb8035254a48140c08e4b05ae072c02e80af1cd21d9441d877b032e06046f88035254a392c1bb81cb00ba1c5c4638e6b0692382c3938e6703d6375c078813105de0cf40ce819f034236fc6d38833058636da1a4c1e50e4e399a0c0c197006a4a9490281cb0192031c05d805d0e121c1c1a4867d118e1714168818103c607943cb80af0eca20ec3f08a511d4a379490b849d1d2e100c1db843c94a3065c01a92a5240a0b440e5805d015e1d8c4268785019237dc7458e4f1bb60ddc078818909f6490c7424797819202ec38487070f2e3a2c22193028f2f032405d87090e0e111c220931883030d2401a88c70302386a1a4c349006a)))) (q (q (ReplayFast.packedGroup 6 0x2f2c94c8c0309d615da6a4c3a1176d06060c0817d0e120ddc5ed439387120e4a0c0cd49030125161d08392830325140c04d498302184c727844723ee46ec72a4613918e47e20c0c6131a9206040be83770e121c1c60487150e2e1a6c9258ea08c270a0c3094d4983ae020402e92e30c260b440578763109a1eac3c28283030205f4040870906ee23640c48187001e03bc0ce8287053e0a941508dc71b5e38b441280550172026a309c6131d0d0bf604580af0ec2212c3dc87070f7e1e7419e821b07120a6c14f82fc8c27184c0c0817d0d561acc2f487090e2a1c5c3838e410d363a842e38d491a95184e93592e302fa1c243098e40a4d74b8c3838e411ca60b6404582e7053a0a640eb821b053e49aa971c1811cc549c61bb83411661184e13b8612a4d7020402e80af0eca20ec3d0817d04ee470412e833d071135263298d48904b1c5438b87071049492e3298c0aa487399c24e8dd68fd31714938461386ee28da0c0c1811d0e10fc220842ba4863a420c0c1d71d0e060417092a502fa020402e926b0c2631c405787630eca213441d87e90fc24b8c74e924305063a441de842b24954b8e0c082e124d6184c8b6526b83024a94040805d24d64a8463880af0ec621343f4818102fa02041418e9d089a48c42158e90a543114474e526b83024a940be805d22da02042278e911ca60ef416b80af0ec621343f48426a43f1854742442b877a10aa601c709180615045fc4e83893a04ca3dfc7bf015d06060c0843f236a2516384843f0e0e48fc3a24181830225140eb808100ba46d451080af0eca20ec3f08ea11d063a1a4a2c17d0e121acc3558707017e032c228844d24623a1c7208e910bd2171c6a48c070c2a0e2c3298e5318b6352c24dc30d0531060624d921f24d6126c90f817d006a1c2435986ab0e0e17a40c08ea10b8e25146a48c0706ee1c9c3298e552542352a90fc2e30c25126e24d8a2103021acc35585e924d6075c040805d015e1d9441d87a1019602fc0be87090e0e3a842e38c0706ee0e543938e55243e099224dc0cb03ae05f4040803500ba113c7488e9d1c823a1c1de82d9015e1d8c3b2884d10761e143f085c9242e0ff42018ddf0816124c24d8e9a8b931c1c2e285c90ced4b6e3ef92ad909a1fa2951c08b05be0332950c2df24ed4a7e02e80af0ec2212c3a58075000a1e7293bc70701160a64939c30f0199126e0a9849aa4d739143938e48a4cf38d47408da28937031435b86ab093605140ac834e8937075c06580bf01021c1c01680eb01e60a740c4818506ee126a930c0af241204ca003c0af0ec21d94425883b0e961f84039800707f53a0e74183b7077a3a4492bc7090e0e4876046843c9d07112438480350ab6124c02e84030b8e390273fd22b18312fce383843997c6196c5f0417d82fa3a1a0cbc615167105f60be80d11b5e021c06c8e6317a20ddc06780350e121c1c0cb8a3d08722fca51ec06905c203320cbc197089a28f25f9d1b505df3a44750861505dd2f466d78e811ca528f60be80d101b2035c054819700ba1c6438487070d6a48c47488e631c2a36bc1de8e811ca60ddc30a828d109a1f7c51e83fd07f62f4432b84931d3e306c2a885fd0ade307474d84990976377c5f98147091528f6383806f14790a363c287ab0fd20a32177c6b30d561c1c7418e4082fb065c3848707242205f20fec40b081239fa0bec1fd23ee3a140be81fd06ee1c1c17741fd83fa3a1a752c1d701023a92309c7070cf217263468e9e83fb07f40be82d70102075c02e80af0ec621343f487ab0f0a3a44146c1d70102184a0fec1970e2a1c5c38381fd051a172474c8451104b0ba433c867d0bb21a7a2e4d25705d23a82146c1fd02fa0b5c04081d700ba02bc3b2883b0f421d8c42687ab06ee065c29c92611c7e39841108277051a0a1c90e863b0b1618642e4882510a6498e4308728a4c305f416b808103ae0174057876510761f843b1884d0f561e143b0884b0f720a040cb80350e121c1c00992312496156c2ab82eb09260fec201840b0b8a19d433f8e411cc63a6c13b856f260e38520fec1fd05c23a4492bc17d05ae02040eb805d015e1d9441d87e10ec621343d58785032e004c92541fd832e1acc355870724ae3a6422881fca4af05f416b808103ae0174057876510761f843b1884d0f561e140cb801324960b8c750524b806a017438487072462156c24984030b8a19f4750523188a23a820bec1970e121c1c0be9211811a0b728ddc08d0e121c1c16ec44d087105f60cb91bb0e8a0a0c90882dd03ae065c729817d1d0e0b7404081d700ba02bc3b2883b0f421d84425874b246238fc91b8e6104ee097c0028070a46302047208da1877a022c02e80af0eca20ec3f080350e121c1c2e384030926156c065829d1cc6086c6ba417d8116020402e80af0e0e0b7c96a8e8105320a7414f821b02fa1d8442587550102383c6d5417d810201740578763109a1cf43b0884b0eaa368401d92311c7e368c1de817ca46301742e382750f3936863b1884d0e7a1d844258755010201747158da1077a00dc0bec17d012148460cb8ea123771c1c22891bb254a0ba433e85d91cad46ee8dc91c923f246ea900c27723ab0d048ea51f99d0e47de2208e90a3930b4416c8e36a37746e422881d70102017438380af0eca20ec3f087a12376393c8e482e72421) (ReplayFast.packedGroup 6 0x1efe02e8dd7242a38da215d1f31d1d0e5e212818100de4adc1cb92a525c6470c6de924b25c631c43a2842b1d221c240448035033603ac8e18c7100de4adc02e80850c1a02bc3b2883b0ef648c4458855a8f7b0e840f9442ba5c61c240448035033603ac8e1874500de4adc02e842b010a02bc3b2883b0ef618343de86150f9204ca3dec05d1d063952306d2171bcd10ae02e8e511bba3a54041849d24c10e667308e4b0c2a39aa1cbc425030201bc510839723860e640be92311b810e660c0842514420e5c3848089006a066c075802d0d56470c6de86b5073236a42128a2103020e5c04491c31b7a1c2401a819b005a03ac1cc874500ba1efc057876510761dec6df8425030228841cb91c30f7e1c240448035033603ac6de874508561834937829f0f791efe35a86ab09661acc2f480851d32377474a9237093a24e23dec2770d561acc2f4805d25ca47048df85c724560e1c3df460d9cc24a246eb9243010a4922215c3970112470c6de8709006a066c01680eb07321d1402e8db50c1a1ef47308083044248dc6ba43998e0e032c14e9250872f1aac35985e90e8a01bc38a87171c064b8c6fc8ded0b8e0e5c34d83991cfd0e5e042806f1be203646d08396884b06042158825030210ac212926b238636f48e48e5f1c7a37048fbd2011bb5289e0ed91d489eb13e427a9146884b10ac0c08825085610948e18dc1030236f435b86ab23920d5c51382e71b6a39848e2ce3f240237726e0c06f006a1c2435586b503b607440be8dcf0ab6155c2b784ae9b7b00d406b80d9242637026dac3bd088202148e48709011200d40cd80eb2386017405787610ec61d94425884d10761d2c39e877b0f4236f46da8dbf9ba649140994db58e12022401a819b01ea03ac8e1805d0442005401c8dbf1b6a09dc1a091c49b7b1c240448035033603d47258dbd247238d2513c709011200d40cd8021005a470c35587070d6a19f4066829d0b8a033c5138da98ab64b9c2ab4a27a39201bc35586b502fa12cc6d48e611c7e377474a8277093a0d045134da980ba02142208e531c8236a47314e9f8bb23802215c0cb017e1c2401a8425033600b4062842b04da176474f45c985ae0b44725442b81961c1c05f8709006a0604212819b005a0a7407a80eb238601bc228817d0b9210fc02e91c90856020c057876110961d2c2e48e411b8e48e4731442580de37ea0c0c181006a1c243839299084a4a9417088d5247e4b8a212d29900de00d43848707084a47dc046843d1bee00bc0cd51f7884a0604510929900de4adc01a926b11aa0b7c747921f238639446ea81db23e71c240448035033603ac8e1806f256e017404284450c2a38d46ea834102621df44158767015e035c0688e0923e636923dec06f02fa1c240448035033603ac8e1805d1cb23a9c904808326261df4415876723ee02ba212d2990e121c1c91f92990e1200d4212855b0926155c0c08a210d561ad43de91c325cf135425747e58c2a394a3dec74500de01747018ded1bf24b8c2e383bd25aa100c6f587e5043a09d440287a504bd10960c0929900de00d438487070f7a023421e802f236210923dec18114424a6403792b7006a1d145fc88d505be183404187bd25cb1c240448035033603ac8e1806f02fa379c3e48e49068249248fbc0d701a247da46ac7190e122352971c06f1cd14a6694c9231819602fc03792b7006a1c243839231089a37ec748819b0c2a00b414e8e52a53306043cb5251887e01bc95b805d0856020c057876510761dec90486151c7e48546ee520980ba379c90a8e48885710fc06580bf00ba10ac71a8dd5010a0d04057920924a149ae0378df6a497076c6f38ddd242f18546ea5215868204c28fbce1d23e636ca6e1ce590b8e38d25fcc06f084b380c1cbc7271bfd0606171806f006a1c6438491f7084a172403780350e121aac35a80bf087e113c228817d030237ec9508e912386066c0428ddf096603ac24e8bf9072e48520c0c06f08a205f421f80c5017e1724171803500ba1c240c08df701060b5c8e1819b015e376c075876510761dec0988dc3068238f290ac395249147e616b82d91c6910962e482e300de00d438c8709084a47de6fd88d5811247740cd802101ea47dc06645c980de00d406b80d11c2a36bc8f98dfa884b01bc228817d087e031405f88d505ae020c01a805d0e1202bc3b2883b0ef610946e18dfb2542470c0cd85c91bbd370e037803500ba1c246fb91c30336376c01680eb02620cf494e45c981d63a0a212c8d501060b5c037845102fa10fc02e80af0ec6213439e844f017e10942e48e90884b020c03792b7006a01743848df71c7a3a140cd8221084a03ac07a80150072370a46ac28311a947de07080e7039146ee1fd8bd18fba1d2a46ad1b517a20b8c03780bf089e114446a8181085605f416c85c897a303445e845c9810a10fc171806f00ba02bc3b2883b0fc237ec95085c92386485c6ef418180de00d438487071bee060472748d580de00d438487071bda060471a442b80de00d438487071bf239440c0d215033505f60ed81df1bc6470c6ff406f82fa060406c80d100de1c243838e631d422f441bb872718123a7430a8e91089a10aa037c18101a20364067817d006a1c247318daf17a20b8c1bb808711aa033422892a1146e060406b8e1502fa1c64384871500de)) (q (ReplayFast.packedGroup 6 0x14f45da927d177129467288e610e2e31724a2c71502ce0eba3c3c0351b121e1c73349399caa13ec39d803502ce361a458c3a117611f26161809e83ef07dc4d789a70f2a108c94947bf8ece02ba3ddc6b70d56399c3cec4fb0e761e741c947a5928a1cec3cec15506ad195638c8717058a07143ce83770f4a1eec27d8e190caa36c23ddc709176e2ad41d082a51b3d1e963848e0b1b4e399c0d084fb13251e763848e4b1b4a382472a81a1074213ec4d34797806a1c246c38d891b0215541bb8d48830305f40c0879702ce38e23cbc1811c6a0ddc0208e370e321c2438a83b31c0e0e845db84fb069239120c0c17d0302059c737465d8f0e3a720c3c717058a061c1bb865d1b621e1e27d81670e771adc3558715069e0ebc1c9465d8e122abc5ed82a509f6399a0c3c7090d6e1aac72a84fb17b60e540b3834f16c90606020817d23921c6438487150302061c1a4c451050f155c2ad84d50b01061e06e806103ae0204729837704421c943b1884d0f0a1eac143829f245a19740ce8187030603c41a447259cc6385474e80db25fd197606e922883031c5438c87090d6e1aac0e2818108a2155c2ad8581094e126e1ab872483031c2472983770e7613ec5ed40418e0e060405d80c70396126c6fc8ded010a018416c865d1cd2380c96a8e81053211146f58d9d053e010421580d30e4e1e1a3bfc61525e91dde03092f88ee71e8c5114425868203c416c80610e120ddc1108b3104ca151421287a48e4b1c640e2877306ee2cac3bb83411c0e1c946d147779b9e1c946cd47739c1238d46d28dd503420d044bf473b9b623864392c1a1131913d60b081c289371aac0c080c9236a1acc2f480c701761adc38384f51c7e3a6491b872506ae37741a08b37174e0ddc1c586531ca22d2c24d8ba88e4b07ac3dd419786ee065a27ac6b70d5613d41ab8181019246d439244f5830203248da86b70d561c540f181eb03fa05541a783b1072613ec74e418183021adc35584f506ae1aac392c6b30bd23a84392839517e51c963838b6b0cb62db2391c37506e21c8c8a344f582fa055473741fd806a365c3938d92830307f4383808b05be0a7401a86b70d561ad4392845109ea37fc6fb8d7f1bda06041ab8dcd09660d0424e8b628e4b1c1c04582df053a008c93b867889eb1c1c0fe808b05be0a748dc817d03023a4435a91b90d5612cc35b8357236a02e438c8e810e0e022c16f829d00460074140870909ea3a7427d839300f61c949478341038e36ec93381a513891c963848b7f093a125c2a08e8909d62e2a27ac70906922f6c1ca8b64830300b401186b70d561ad40aa834f03020512215d22f01291096402877f026d0b7627d8349068239120fec6ab05ba1acc2f484251cd21adc0fe835706ee10ac71f8ddd1d3248dc1a08b368857109416e8e690d6e1aac0fe8357085510f64bc838f131510ae1bb8b2b1c820d046ed8de70c1a171c3bb442585ba39a435b86ab03fa0d5c7288e351baa0d0472c8d710e121acc35587071c9e17a46e18b37171e2e9c1ba837109fa13dc39183978c22182c8a342dd8d6e1aac0fe835705ba37e46f78ded1b9a0d0495486170c1e35b438486ab0d6a46e46fb84b31bfe12745978b7f06871c941b7837309e90b760fe82dd0d6e1aac1ab91b905de1ad435591b9096646d41bb8343072e0d242128e3f1d0a3a541a0849d165d0e5e1c98217072d109635a86ab09660d2427d8e451d160d04597849902d23a8a1a1c6b50d5612cc38c87150afa0e5c1a18e90872f1c245988c031c8a0d046f1434389f64a82177c6b70d560d5c01a87091b0a35f42aa927085bb1adc35583571ca238d46ea83411baa1c2435586b52372393c2598e55093a13ec5bf41fd83fa39a40fe82639ca60ddc1778e8683fb07f40a7817c83fb37ec8da8e5308a23a44950837702fa1c5438c857d0d561ad427d8c030303055c254417d806a3642056ce6d09f639ca03ac451104901be4158772806b060403787090e0e098c0468075254a17246e4803505ba05f201ac7070e1202340378035015a3a3c6fb819b005e10f42268342815b1c1c384808d006a02b40fe819b005e10ea0fec06f006a01743848df11b9a481470180d9089202bc3b2883b0fc2109492b83b7078237d420483fb092612742ad8dfe815b01bc02e91c31be2481470180d9089202bc3b0884b0e96109492b83c114a101d63848263030201bc01a805d072e029c056817d089a156c92b8dc109260edc1e091c3094e37d46f88df71bda07f401e8277237601d21cbc181239201bc1cb8e5f1bee38f406c91c323ed0e5e0c08263072e1c1c384808d006a10ac0cd802f087a11343cb442ba3920e5c037805d1c0637c46f692330892036413b842524ae0f046fa8409253e1cec005825e884b11345fc439780de00d42279257005e46c46fd4263872e3a142128263072e01bc95b92a51d1e18547274263872e49ac8e1826303b6376a131c181084a0e5c510926b1b7a470c13191c51cbd098e2128a2103020e5c935842b04c60bfe2228ea084c749bc14f80850e12022401a819b01d647740ce8dbd2386017405787610eca212c41d87550e961dec90487bf04c64c8c0488da300e20ae48db4263810a0174057876510761e843b0884b0f721d5414f806f256e09dc17f86510f3a098c002821d068202546e882b91b35) (q (ReplayFast.packedGroup 6 0x68c189830306ee0b7424d932105ae0a7c1cc80e505c21c1c33e85c500d2034c27a8e8706ea011c1de821f00f64b3420287b30fce0ff224dc2d7053e0e640eb80af0ec621343d592cd000a087c21583759c5a0af46d742dd88a2017c031886d1bb607ac51e41a380820e6495292050e0e0b841cb84510cf21a3433e85c5084a193c35987150e2e0e7c1d8830d06ea16f418183770936068c16e84f79c2a13d60698dae85bb039438c82dc8347068c990449b80c6223446d88a1047638a20d1c2d701ca075c03480af0ec21d8c3b287671096213441d882b0f1e1e143d587e10f96004c3a7833d253a0074014807b147a10140f983fd0345109601a8d94872f3a44020817d072e39ba1ccc4411d0d0e5e38a87190afa4a9435586b51d3a394c1bb84fb180605b4254438980c63a1a1bac06906be4a32180cdf3006a059c6bf42ef81164512020c0411bf50b7627a922c83fb0b9c33e41f780ca012c03d40419cde060402041978e0e0ddc3bf418182ce05f2020c181008247240eb80810d6e1aac38a8707076607dc05d80c7032e38fc7308e991c2601841d080db1b963a540f583571bba49e41a08b2706ee197c3298e511c760c020cbc1f7018e02ec38a80410766060435b86ab0e0e07f40f58357032e0a6417782b906ea381c6b78e0b1c3a373c702834104e61e8c16e4375853e1adc3558357072647240eb808106ea0e8406d927908460e241cc8dd300be0e5a1ccd27900c20e5e329830087133924719806104e647021bac6b70d560d5c71b8d731cd64a2416e82fd87162caa16ec39309ee13f41c49278832f1adc35583570e2a0ecc8e4870705ba0bf47038e091c3a373c1a0819685fb0e4c27b84fd03ae02041d080db24f2108c306805f015e1d9c41587cb05fa1854308860b1ae238d41a08ea5164e1b4c72342fd83ae392472c83410e9d0b76383839925b24bd20fec71500820ecc01a81fd0f763622131c7090e0e2edc5df84fb0c2a3a9a0fbc71500820ecc0c091c903ae020438481f71c7e398474c8e1300c20e8406d82631b963a541ba82fd0aae0b743ca882b0ece494c05742fd887e0bf21bace611c26036c04087190e121c1c6d681c505de068406589af0aae197c2ae91e084c7398470983a11d321c541d987170e0e39441bb8bbf0ca61a6c5e041f78e2a01041d9818104c6398c0fe81f706ea38521c4c6110c161c8c5934375a392390406d83a103ae020438480611d421114057876110961e3c17e82dd0aad0bf6030808b0e0e032c14c829f057247041398e2c85bb15740fc41f7a392075c04087190e12071417780cb0aae156c2ae849303ee381c70e8e1f1b3e018406a80af0eca20ec3f0921b1c2107de0eb80810742036c16e8da3034221dc0fb42dd83ae020403081f7034236cc22280af0eca36ac41d83bd0b8e1f8420141f78e121c1c0fb41fd8e2a01041d9818103fa0dd417e82dd1c890dd638a83b30d6e1aac3ce8e1885fb1c541d986b70d560bf43d281d70102036c03091c9088a02bc3b2883b0fc21c541d982dd074213dc27e8d77088a018435986ab0e0e17a474583bd0b8e100c5de8c6d0da60dd41b8839685fb1adc3558ea709f61e92177c08b0e2e1c1c8f5829885bb1adc355879c84c706041314187853e027a0c0c035030e060416e8ba91b1d060638b80410e0e060404582e705320a7411382c9030e037c10d802323921adc35986ab0192078c33e867906ae17141778c5d03ca078c01a8d850aaa364c6c18d7d00c20e2412f80f10682483a16ec71700821c1c0c0808b05ce0a6414e82270592061c06f80232392075c0408613019a114491087870cba0b9c383808b053a089c14c829f006a36142aa92031b060bf43f491be830f0604173870701160a741138299053e01048e481d70102061c71f8e611c56384c03082730742036c30991c0830f0104383818101160b9c14e82270436008c00e86b30d56061c05a80c90cfa19e417782dd006a36146c0923d1b0601841d08e2085df008c00e80350d661aac6c482dd869217920c3c7170e0e022c1738299053a089c164821b00460a7c8e481d7010200d430982dd08a2033406e81871b110b768e481d70102398c0c392211c8202040eb91c90e4a1d9441d87a10e2a0ecc35b86ab05de0d5c1c984fb05ba38bc139825c85df02040eb91c90e4a1d9441d87a10ec2212c3dc870705de171433b867f084a13ec0aa873a884b386471780db04e64c1a177c25f04e605547124187806a36146c0923d1b0601841d091c08303075c02086b70d561c1c0c080c7019219f42e281871c7e394417781e303ca0d5c6ee84251d290bbe01a8d8f0e0e032406386790cfa02d406087150766384c5288bf31d2d061e38381810192031c33c867d016a030435986ab0936078c0f281870f2e31741774797816a030401a8d8717e6395a0c3c0411272061c177449b8e0e060406480c70cf219f405a80c100821adc35986ab0e2a0ecc3cb81eb06ae126c729837717f231765f985e497f300d46c28d891b0235f41d08341164d2fce023834889371adc3558181018202d40648707018e19f433c879703d6126a3cbc71500820ecc38b87970caa011c34f83498be601ea0c0c041006a06046c783491753059c73643499ca20ddc73087190e121c541d98e1307420d245d3c709176e1c6438a8e950a8a) (ReplayFast.packedGroup 6 0x66492c80eb068204cc72184971c890bfe8e180ad01121c248ee819b033a03ac14342dd810a02bc73180db1c290a1e0ed87610eca212c41d878f0ef604c41a08e371c0e491c3de4283a386373c6eb81d101b60e84057876110961e3c0fc81f31bc2157c0ce8de303d2477210fc39302f6230c21180852392470c05680351b0a362491e8d7d1b020d040ed83a1015e288c3b28d8310761dec92f80a981da04c2020c04105c201a400991c3011200d438486b70d5602a40f080e7033600b400d929d04da0d441d292c706320d246c840a9815239ba0e5d1c31bbd02a6009804100d20d6c94e802d236207a435591c30d6a05ec461821f003a02d40b684ad02c200c494687190e2a15f40548e131bba3a4c74a855f092e2e041ca8bfa81534a940e587190d6a122c034807b0d661c5c05484170b7a0fa210fc041254a00d46c78d87043e18546cb41cb8fca3a82020c0130082470c35b86ab06ae07848ee81af23861adc0e58334843700d46c541cb874a059c01a8d851afa0d040cb408f9c9a185473d40418026470c35b86ab06ae05f404487190e121c1c0208e8105be086a020c01323861adc35583570082288438a808f0762072a131c04904c5072e0bd88c32386072c736426381121c643849296839718341318196811f05f40b086b706721c540be816d0e3216040b080e52386022438486ab0d6a012c1b28283095e1544229808f0626027c06381ca811f0c1c15e808f11a90a0e38c83190636031c15e81cb83924772047c1e9039605ec46191c301121c6438484f703920664075808f015a021430682ff015e1d9441d877b0262098e1a08e350c2a3922020c2e30026470c35b86ab06ae05f404487190e121c1c0208e8104370a74016819903924a3c0b0807584363762020c2e30026470c35b86ab06ae05f40728715008201d41d883190d1a379410dc197068238e20cbc2fd167d01d60be86b702c20ce2020c01323861adc355835702fa039417191f91ca6020c0bd88c30e2a01d41d8831325560a7c73684f7072602b42118dd903b60104001842b1b5d01d60be804b05c603940bd88c32386022438c87090d6a05840b6836509160c4c1c992ab03920664125802f01d60fa403a8e3f1bba37147498e7d068211d45b04075815a108c03a40ad80be01846e9407589ee1c640e4923b1bbe0106057876510761dec09883411c81004e02092a5002637e47348df708820ef403a8301254a48146f481d11bee018c6f782d71be2036c057876510761dec3f0876110961e3c1d082e9006a35fc03486b70d56065c11280ad04d609b41a885c503f2055c1fe8403097a37f20cbcdf11bee018c17492a51bde48146f582a11d3e4972056cdf700c60ba401a8d7f00d20894135816102aa0cf49364075802601049528e6901523802009c0750436004c02086b70d5605f41318167029e0d4405681971cf502b617480690d6e1aac1a8839304e2176493280ac84c7004c0be89450437004c02092a50d6e1aac1438c7100ea086c0a7816706a239ec1318197832e39b2131c04100260a1c9528c7100ea086c141871704c60b1c02380e70517021c104809c84c7039c17080690d6e1aac18b831305ba0e9400e82632539086e1bb92a5240a00d46c78d8d077a00d46cb8615088a039c170821b06260a7c14587b1100a1fb4214428382ce0a0a16ec3a501ce0b8403486b70d56053c1a88201253a09c40148349257a28f2143c0410026087c16e804702ce0a1a16ec1670152039c17092a500d21adc355871705060b1c18b8287003a006494e826d06a24af4146c1e301990a1e35980a90e2e0a0c2de80e700d21c6435b86ab0d6a053c03d835102d2056c94e848b082e00c41f4428380d21adc355928d04c7053c1a8421f806a02a46ca421b806a0e946c540a985c21c1c2ec92f080eb01040098035254a361c0b38e4c80271c5405483b300824a9403480350e2e1c1c0098d8f1cc2384c7288a5107420ddc02380dd177e2e9c03a8e990ca6196c5e08bbd06921a5a0d1c22504a1004e02080a90e2a0ecc0d192a50026394c1bb821b043e098c38c87090e2a02d405c828684c74a9438a83b31ca6087c03487190e121aac35a807b04c616042a884af02aa05040cb8e7a84c71c2427584d90aa1087e729916d06ee399c70c83a104c5086e0248047240e36644c6401380820ba405487150766068c0eb92a50b9248140348717104a02fc05c84510caa394c1c480470e4a1d8c3b2884d10761e143d587e10026086c13682250f91086e1c480690b8a176410d840500f5086e1cc83fd1d19068e95280351b0e36246c08377116102a674881a3072e01040be821b050602a407292a518e20b8403487190e121aac38a87170d6a0b7433f86951d421854146884d0f8e20a41818665032e1714136801d00f610542c0919d0aa1086e02092a5240a0e5c0d1817d03ae31c438a871705060ddc16e869504361c1c3a280af00c6237c30a8e8e84370ddc07282e100d21d8c3b3884d10561eac3e5830306260a7c14592cd0436087c136834900961854719430386ee03940eb82e100d20e7c186874f23660cf41a4801d25390b7607282e10e321c2435587150d6a0c641d8815502da16042578550834701041708707072e114433c868d1d2e01041708707072e114433c868d0c9e4a94902842501ca))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c19a47c78c8a1f1a41bc19323b6040c24d48358096105403d42dd8b420b72415d113088e440a414c087038d209629a872084bb0d040e591d704b91eae02787aa90471e641f1482187561c8240fc3a70e411f6607087d8903b087413091d304b9205e1908332902b0c5c407c733076120363498720900b1a4c37b86068ff7164c2dd47f785c60c4a3f7c2e30d1a0c5a146c06705191fb6023809c8fb301443ec47e9802e02723f2c04f01391f861bb81d703051f6e15f84f70d760cd23ecc2bd013d1f5e33d86790fab166427b47cf87720fea3e6c66901991f2e07981448f931e641f347c78b2613da3ddd1cf02151ee632184f68f6f493c0fa47b18f620422160c2c10e411ed601883e48f6708ac12847b1a3fe1db23d7c73b23c91eb609992f703091eae0dc80df01391e9632382c28f4718f430b47a181be027a3cec5b707cd1e6e3b681088e7f1cfc0484799878a0f0c35f479780a20b0404f4795853e026a3c6c62b0e4615821aac6fb0c090d361a686b106a91e1e3d7930f073910ae03f842a8f0b04848a7478381064b323bfc0ef25bd02a60e780a88efb073c8de477b839e38c23b8c07f1c1d01c602e807080e7017403945a98d8616a20c1c08103050976030825c812b01fc04a428981060a220c2c08103090626040818887ff018c1ff43fd80c60ff2048c07f012110a6042842887f7018c1fd440380c6100a200c06308010996030826484bf018412f413780be04da099c05f026504d602f81348263017c0984427810a109a049c07f012511f6362847c88f71b1423d44798d8a11e2377c6c10ddd1bce36086f288ef1b1423b476795aa44b23b2c381224d16ae36185aa8b4b1b0c2d245a78d86169a3b1c843103d1d8642187fa8e9f210c40a461790a6185a3a2c8530f691d06429878c8e7b20ec3b8473b9096388a2e4c84b0b911ce63eb87d48e4b1f5c3db4723901e203238bc80f0fed1c4e41a88208d5320d440b460d90be1832332c85f1045197e42f881c8cbb1f3c3ed4655900a1e6a319c82b0f29182e426860a8c6321343ec462f909a1e62316c85b0e2518ae42c87128c2f21443894613909e1c4a308c8570e25183e42a87128c1b20dc35440158e820052305c73d0029172639c801485ff035c02e82fe8aab01740e680d904ee00e40cf82fe8a3703c402f91f48a3301a494e45178e56217221ac08d0869028e04380a2813f021c04f426b80d209aa21bc08d086d10ee046843a8a2b1c1c316426f80d209ba136c06904d909c60348270853b022c14e429581160a5214bc08b052d0a6604582988a27022c8a1429b81160a6a27ec7090a2913de383863089eb1c2428b44ad8e12146224dc7090a2505160338144813b021c04e409b810e026a050c08701411096383862e88471c1c31943998e0e18aa03dc06500f506560448194832702240c94199811206621cbc7090a350e4e210801287131b748c04375809645521a4c0351b2d0d0e01a8d8e860700d46c64301806a35f217fd2d300e10b762cf8032850f00e4141c0d925ba48e2131c0d92471061e0438186843f1eb441d877b0397075c0308341259d066e2db83e4830320143e640af8e3a0eba056c5411611023e0a4833480eb1f3c3f7404190961e0a009c0ad1cda004c8e180ad015e07840bd86b70d560d444618041254a1c24044819b004200b413582e9011d010600986b70d56470c05683510e2a01041d78074815f004c02080ad0d6e1aac8e183510e2a0ebc03a80af254a1722057c013008202b410d826300ca05ec35b86ab23860d444618715075e022438c87090e2e0e4c2118075254a06048d88199018e02d40f4826b044a0b0c04f81c902c6072c0578e0c8303098c03291c30d661aac01680f504d609bc0b980b705d201ec20a85de815b060438a80410766004c8e180350e321aac35a80ad1b1e39847098ddd02c2036c1d0816d1d26087c0f48e950af612b424b855f189d087e74991c31bba3714076805f1c26496c8ee819d03e61e4c41d877b0266124c24b92b31d2902b602080ad254a172438a83b30026087c0b0816d0396017c0ed8283018e07a41cc80af1b72385c70c80ed092e0b72057c6ab23861ad425687150e3215ec0ed828701b60e8402f808501121c240578199033a478a143ce651cce125c2af8c4f07162fea057c05f010a01a401680eb04d609b419e85c502621df441587670fc602bc06d92191ccd0a0e00980410e2a0ecc95285c9043e072c0ed805f01121c6438491dd0336072407580dd050e0a0c17f82dd82661df4415876705b90bfe70b8493092e4acc70c428780d210fc06682e90e890a0e00991dd033a010495285c90396076c02f80850506036c1d091e28507010473141cb8396004a10fc085238600d46c4923d1afa360402f81db0742087c6bd80ed050607a46c98443015e1d843b2884b10761e3c3bd81f9026204cc19e853b07250a0e01a91c31afa017c042870923ba06740f987930f2a20ec415877b0ece04cc0578493087e110c2ad8d92843f00d46c38d891ad61c2438b926901ea35e416291b1054a49ec56581e91556183c30b83431b2502b674880130082470c35b86ab06ae1c541d9839302f6230c211821f02c205b48e180ad2392021414181db05ba1d9441d877b05fe07a4180819d050e03b46e3430183b6470c05680890e12) (ReplayFast.packedGroup 6 0x16f435d83329cc308ec2d54e5f811a022429784f49c2b0d943978e149cb31b7437f4e578d7a0cd272acdcb0ac5394e2698e0e9ca31b3425d88de9c9f20fc3774e4d842e0ed2725c73506ca36aa23dc6a50676041c23d4e498c921c82211c4f70846190c33d4e478cce1a5a722c617107e1bca721cf7d1ee206847884e418a462422711c087011619347114e3f89ba1222715c08701160c347154e3d8e3e0b1271dc087011214d409581c69c731b3c3774e378a62132c6a44e359ef206847864e17817e02ec04680891c2e156427a4e338d824a6a487c08d011618ec320890e9c63116423c461d850a1872717c08d011214b422f84ac9c5b0cc40e345d38ba61afa715c64b058938a630886a90b49389616280bd01620c62711c24b058d2b562c5863b050a2b5430d4e218fae1092487c9130f8e243a467c6bb067122de4678395116d387e1ba83b49c3b08842e44e198a7a140270bc08d011211942564771806e01cc96887709c2b08241d84e13810e0224299820b0389384608e81c08e931d2423c4e0f8dbe1c02706c1a9033e3c9a705c0bd01620c5a704c7470c211fd63fa860e9b0f361c23b4e078d82237a702c1a51e693806172822d04d937fe6fe82250a321b941908335028e0d426fec2e11be137d6029809e9be708cc11a86be9be308941364deb80c208742e44de981ce0e941894de78abe3c1a11ec275043a08f26f2c0e1056e027a6f1c0e703ca03326f0c2df056a377e11382949bbb18f46dd4ddb8b0e45026ecc5ab1baf44fc3774dd580ce12c26e9c8d50c35374634187471089217e42f83fa9b9f4a14280476f82121dbc0394dcd854a024495792c4885318542144dcb8e4618aa6e4c101235d371e305874c9b8b017c9304dc381da06940ea818325ee04ca6e0c059006536fe2cd8dbd8dca1afa6dac1e701f605126d7c1cf241a04d218dc0e1013d0c5618d80b706290cfe358833f232526c63888db90a821fc440cd1350e511c2e276917086db1504461836c867f36bc08386e10dbe1b7436386b106d236b4092833304720cfc40c837b06fe0df44d1897b134a258c18f845704961c2c4d54819903210f411c83690e1e0e0c1c28b27176a2ee455584ed22e2092c5178bbb04b216146dd88110cbe173c2e683f50cae2ebc2fe89b09033206421e8383176a1c4422b84b71b721fc43fc8541234a128c1b48383070a2c9c5d78aab068213bc121826f20e920664c7838317650db638884b723310cfe3588369066604946d781070dbe1c44363872f06da0e141bf833f1b6a206455984b70a8236e43f983b1101207bc2b148198d8e1b7c6d78369024a1ac4199872f06da0e141bf833f1b6a08e437086dd0486092c13783af05da0c3439781070e1e0ec40af88191b762cd45fe84b720ea096451d4dbb8b0a169a40cc7110e1e20644098717105e36e45ff86570d0536e622b84b708f136d611c870f17d22ac4125854117de16142d38811226a1ca432b83af061a2fd219fc36d06fe1cbc1b48125067e36ac5f6433f8d8e1b846d783690d620ccc397836d06fe0e146dc8dbb0dba1b7c19f8bfb042e36d26ddcdab16650cfe22b824304de092c11c83691b6a085c0a38a39181e0964385833f1f6936e63978dab156d36d639783b0932b195c83d436d8e5e0da41b683b09307173432f881086db04943588dad1b5e041c36f871103de085c1b68991131e265422b84b70a82464423c436d8d6204946d686e106da0e544c0436d8d620da41998dad0dc21b7c363836d072a260a1b6c45706fa08e41ca895f0496261c1b6870b8e1e1c2c6d9c585239936be37086dd0d6236bc1bf8dad072a26226d8c72310cd36be36e8be09b5b0da493f4dab842e0ec26d4c72f0e41369e29887209b4b14c42444da38dc217dc39586fe9b43119427e4d9f81ea064a6cec6b12325366e0f78d938e5e364a6ccc4890d7216ea6cbc45f0911365632187209b270d9c1d84d918e561c821f5c6490d3d0f861f0801f07d5363e30886858e8e1a126c6c0531b170f041f149398bee24e26c4c6bb0b81361e38b862a9b0b1b7c8c24d838a5a117c2454d81907e4a2a282c5450a09300e31b8c029aff117c2474d7d84960ce26bdc5f90b7535e61b2833a9aef092c2de4d7582821b9c2594d738dce0d426b8c45d091935be1ec84909adb1cc42c04d6b8d7216f42dd805907860f8a6a4c45d091531c6190833698db1b9c0a0835098bb21043774c038ca618725fcc7310e412fce2c9839884231cd410883b097a30f648bb45038a7a140a458c8b110152ea638b88470dd91fd63fa8478974f1ccc39046a39012202c3f9884108f21a8c3764b098b2e16540194ad58cca184a528c085010618dc30e420f860e49ca0ffc20f03fe033251ec239144304ac19c494582ca070a49cc5930b79237e47086ec91b7138c28b48d59082209a461c1ef076122c642086ec91431cd4390400ba44e002c12f488d810e037c066487780a602723b4c1a901210e762cc839883030b441d0876903020e72215c0d5008610aa436c5330391217e5e8807290bb079c07d819290b7166433c485989d615fe2bf871d0af1215e080819290ab457c8b8821890a70394428c04d22a512960a2884b02f2129424d42ff8742074417f484f86b60512426c1db068204c2425c145094e05e2421c0f503c206bc0c9483b84a2)) (q (ReplayFast.packedGroup 6 0x1dec437c40b22391dee77d88708ae31014032877b10de21c41b58fe90ae121c60328f0490df111c29c8dd500d2019c02d840b2062421c7eb80d7093a21c46d7477b880a44241b58fe88bcf14e46ea806700ca3b1477f8de71d72125c497457188163c22120c40504823e64437877b0812102c2b891f721f115c6437877b0482179c7cc857108163c0486f477b8482179c7cc886f0ae21014882840d21ea480486845718e6a1cc42b8877b239a42da3bdc7310e6a102c8e690b88ae301a4513840b210e446c033857120623f5c1a0877a944f3e4c167827723ea036451351f580ce3f4a437cf990bce09040328efd00ca3c14460806523ea10140348067080e3b5c75d8ef909320cc476792010e6a1cc43968571239a3b1c7728273113a036c02d86c9251620f489a872908920e844378daea40347dc780c15d0b013bee0328f01080e3bea8fcc64b0e4147de0128017090e0f8a8fac0651e0d473606180b306310e4e0628065004a495c1a1c39306853e667cc8065239a0902718c5211c613e661208f99079a3e727ccc5e7048210140b284e11d5a432a2f3c5e704823e648fa80651dde09040b28f98a3eb47d40b290e2a3eb10140348f9d02ca12143ce889723e741cc13a904c9f3b05948dd4f999f323e7240cc6ed103220f27cec5e7100e25240328921098e3e7478251b1880a3ab27cec5e7100e252449084c71f3a1014012801707c646c22b7c56f20b146c620490f89f3b179c403894904823e6449084c7220a05948684f99824a09027c9c069210109067ca8f9b11e6179c1208f99080a10242058f911f2e03140608f931f0a46c43ce4f9380d23e1c2b7c275112d090620288f30812102c0348025002e3e4c7c38f911f2e15bc7c080d709c21e741f38f850b4609027c9cf9d1f2647ae012801709c20f8a8f2c025002e38dc1f148f380ca3ada2f3c0650aba179c4798eb680131f8c9119169244e002409948f38aba23ca8f1c5870c72169a8f0c5910b79477635c86ad095d23ce2f3880700d2019c0328ed71d76474c78284c9098612f4494893d11e61b9c1a088c4a3a701948e6c1651ddd472630386050b2217027f4c0c301661a44303864d062d179e7f485e702ca179c7f491c90816474c37988470e4615941988069239a47528ebc5850b49475606b806900ce3f5c84381cf05b247528e9d1c90816179c7f4880700d20cc444e91cda0b209d484351c98bce201c88284c90986049449445e7a3923e6a2f1c5e70d5a178a8e4cf95080a009400b84091f220f940348f870b6e3e148e2c2751121470e01b91fc9fd33e347f4815f2383437c8dec40b21a13fa6033806502ee3fa4202880709e212148ddd0d1237310248654fe9880a01a40128017099e434420490732042432c87180d707ce1e742d1904d048300ec120479d804a005c3ce4f239e463fa40d28f309e4706a40cf8f228483087413a82610e9a18bc12051b78d921ca26d7c34105b236ba8dac4930ab146ce2878556a363133c2ac4ebd804a005c32483e49d67031401291b09d630ef42134ead804a005c1f14eab8a5a1c82754ceab1d663aa40d08eb09d573aac75681a51d793aae0d4819f1d5546c63218436a34b37142678870a33319242dd4e618c8239828c8c30d0769460606280c10ab124ee0e7873a926f24ec2f8893686c31b841b08e6aa2ef1934390517188ae11da835c2f9074540e681c827920d540ee03480651dae40ec13c906ca21f443c25b84c311ed443e47d84b9125d3b9e13982751dcd435603383411fad23ce033845d095d226e2e382731135201e1b4880711e6438249bc9371176096444a48f3818a030403385590aae1b7c23284ae9183019477748bda21e171c8924807900e1bec06280c109b6216e2ac90e0900f0da426d84e709de12d48b6885b100e22f4460480790b6030406284db0ab2139c27784b521aa424447991710db20fd44035171871e2392479c38f11e5216e06280c300d21b7437f85e50bce1cac42d50919cd61ac439783b102be464a403c0c1018a1564034892f126e24742928561100e44d439485c7212145b603480670699455629a83e2a2a70ad4189514f8a5e1c828a3c24b0625451603480651e12422c13a905aa08709dc13a9042a287193412591279b120cca45ec8b3117a22ec89388b8a25b16442f251278a4a115c8d285610ff2201a83dc6b90d7a08da80ec10101ee070a80bc52f0391373680e8277202d1e2e05c80b70cf91e261e08434800b46b4135400386ee0a9400281830006003c6e640058f161e24979875b0f0600140484dcd859a37327bec4671ee30f2435f469d85aa099234cc6990e361a7279ac1b51b3d3c9e279819d02fe476c76047ad83aa03c40cf87ac9e23037403d4f0d81ea46ba311c44f0c460f2421b4ea780ce019410b81709d4b1174751c6e70d7d3a7e23083e49d3b161c2d24e998a6615f274bc35b2345399e2c88e669b1716f42dd80591b153a562c9828f0a293a4e37384a89d230c9408c83389d1f147c29e84fe9d1b19442c586189d170f541ee8032856719041c0823b05e60aca744c4e11b053a1602980a28fab023404587d49d070ebc740c2ed0d0539fe27786009cfb196c2e64e7b8e9e20c2739c25920f139b636e8e6b8e5e1bfa734c0bf017a023404586ad0dba108a733c5ef0b75399639983ae9cc7) (q (ReplayFast.packedGroup 6 0x16c1d3853f10d6225483f902b07e20b3c49d43a781b200e4038874b23de47fc07680692362102483f902b20a60b3c3be821d07ea097a141c46f0d7d097612080ed051607d4083840500d2019c032825d081600e420482830ef6421c87c8f9102e20e9c85c80d904c609dc167874d239e14fc82c90d510390e9e01a80c3074d0e460d4819f1e510a0e0fa828b07220a0c29c849d1baa15c2141c1f50722101412e840b0812090401c803501da0a2c08380c1016601a40338065100e05c43bd908721f2159410c849f033a3fa414190b88acb01a484383a5217209dc44e449f818202cc012801722aa08621c8c24104ba07d4204840b020e1014033877b21f20e4425885390ade1e7424f86f3108e1c8c2b2456f80ce12c406280c11009127e03490870f3a15ba1c8c1f504ba102c20490f900d2421c3bd8241020e101406280c10722127424f911b0dda154c4238d830e461e7482c8275112e1596034908720b209d48ea85648723090412e81f50072102c076810700ce019449786f302e2211c0f787230aca159c75e85250a4e1eec3bc425d83ea0904083806510e2101c24c8ef904ba21a449784c9072121a620280c50182019c012801709620f8c402cd830aad0e462b8828a84bb07d4438840700ca3be40348ed70ef6090424c828b020e10140618f9104ba0e443968581100a3a9c1b188f1126e225433f82f922a23b92402c06900ca3b5c06280c3004a005c71b879d07ce3b3c2fb85ed22a219ec772889b1e150e4608391e51279097620281f510e2101c0328ef900d23b5c3bd82410932041c06080670042131c7cc88051c6e1e740b88ea704163b3c94581ef11de21fc0ca821d072221241c18ec104ba1ce413983a2900b041c06080b300ce01940108017125a05c41058881032a3c9c7608dc3013a3aba3bbc841251515c61b4893c874f0e9c887428b80ca3bbc871880501b242a4032821b080a15c48dd8ee905161a44406428b900a03447a780d7051640823bac0b3004a005c1f2809f0eee168c14f87750caa08fa145c0c30166005c1458318900b0904032821b080a01a400b802310d215c48dd907321c60984131904d21521e742db848304a20afc402872090d31d34434824100ce3f1c0768405239e00e406080250042005c1f1877708e23d3c0858f95033a064c7fd4f87a1de437430a90969f0b019c0ba4ebd83ba12740994869a37207d60fa90d0850f041c0ba41f583ea0a1c75e47e98e9a473c3bbc0b3004a005c04e83e3033a1dda29fc79d08e20432181c2a901210a1e884816b080a009400b8f93050e0f942db91c520a90a1e882840d21e907d675e824100d207d480f9013050e4064181853f057a4714807453f8166005c04f430380723cc406883030fd21d64048829f018602cc29f47e980ce3eac07680691f0e404a181c0c1004206743f44287848207d475e80c100420a1c0ce83030fd3064c791430384823af40fa87e9050f019c7d580ed00d20a1c80941f5a3820c0c0e88ebd0482035c01c840500d2019c8408fd3216e03b41318277059e1d2c3db91ff0aba1df47c2910510d607d23bbc47102150c0e43491c11d7a0904034806721a242047e980ed06060e7c1a092b486071ddc80280c301660c4c18c864b2212019418180c10042443c8e6c52f235d1dde0338107080a0194040877702e121a68e08ebd0482041c202806700ca21a40b891cd200a1dde0338fd300d242043bb82d903e91dde0338fd300d2420406b826120aa37843bb909ca3eb1bec7f451cd804203040c9453f86ca0c4a0fac1cf01da035c01c805b0e961d343a891ff0e76473c319877d021607d424984710aba14fc40384f0a38309040608021033a067c0c99004a13f019c032816e85b70b6c16a909ea08b09d48224f9d818602cc40f83128fd3067405987e886af1b9c1ab4f99896a019c6c1891d096214e42a38807124213244944f95807e06940854f91804a005c29883e29f0f482c4264f85892e12f4260880712913bee34587209d6f019476348f380ca3c221d3c69122a109061208065074e3bba460c06700ca3aea1d3c241074e059447947b78f6e01c2120c8c104823e647ca4241848246ea460c40904820e9c7ce8f9084830e9c2028025002e0f8c2428f9b074e1014012801707c612141f28efb048201942db84cf1d6e01a40338f6b1f0e3e1424e88c09fd33fa4887c81f101a4732863c16b03913bee7ca8efb1f3305941d34f018cae172a77fc0670d721ab42594efb874e46c42428f8c9dd3009400b8de789060f8a513c6bd0d6212ca2f3c5e71dd6103486345e78816101c77445798d9a1bb21d3c3a7048214e46ea8571144e15e40ae8de70bce44142028067221e103487a8fd3090e125c48e4de78a7215e46ea840500ca379c887840b092a101c48e84871df1379e29c8dd500d2019c43890871fae0cc424e9059118309d444a457982ba15fa1d3c24100ca0e9c2b88a271bce3c1475e85391baa019424a8579125e05744604ebd80ca3bf26f3c5391baa019c75e8f93220a3f4c85b84971bcd15e60ae85789d7b14e46ea806900ce102c8438fd7217212746f3c27711290e9e1d38a2791e63e542058f969183157c76343a7874e15c68e088c0874f09042b883a7239a1a4c884877b80ca21bc784457187261014390815d0ae2473475e86912212) (ReplayFast.packedGroup 6 0x66a44dc7332321225e3238e94912b18dc74648858a4a36e2437c4db1b0921ae32489388153017c05448698e5a4562402c081010a37e46fb80831bde4a946f688c71c061acc355880490bf19145f941f58baa07d240fc72d1ca5207608e8e969033011c788451385ca144a402c5c70bd224423f6c7ed1152191445547ed8c9a191c4a647e9844a09aa3ddc4d909611ede11d86411b751eb61708270800f11d40864001800e0004006885e8f3b102c8424797844a09ba3cac8d50dd91df62c986450b791dee35e835287ff0ee41ff47758f9605e234ec2210d391bee1bd837f134918be290862e8cef19dc37d863d19cd1bee67986778c6e18e46744675960618fc691462f8a5227121c8c3911c0a3fb2305c531091515c631e8ddd0b4e161c676456f8cae194c65445658dca16442ef453f9e1221bc884449f9cf61a0a241c0dd0fd911de11382508807117c27e43f183d2367a1f7c6bf0f320fb62ce8032874f1b2440c43038e661a6a180c1030a2246ba145d03904ee4112131c44d2365097e395825d86d21bfa12dc53304af1cc48fc424180720364038423f8cea032c33b421d8b0a377432b898283eb1ab435986b9235a061e170826c830b061449084bf1239061626284bb125d002e03381f500160614460840b1fad0616005828b030a019c0b58fac830b002c14581f50482096c20280d70072019c0328301016601a40128017030a3edc7ed83e307ca1bec24185a30b6e3fa47d98fc104ea0874130874d246a18bc12b823f030e3c6a12dc0650016019c75d425783520c0a0c2c067118210247e7410b8a42116423b40158c7a1a02005c1f504820a2c12e800b002a042c0c242559b96159a0c2c013080a05ac0328ec71dd2061477291f51e11061620280651e06110404280691dae03b4167805b0926127478391eb2301042e00a800b04ba0a2c0b5824101da07d40838405018a02cc0348065004a005c1f1843508e2120c76b8ec7039e0614772810b059e036c757809d0386143c7838447093a46920c2c017080a005401283e5018a10dc12e83e30b261914241925700160a2c0618065103e0614757910f255616f20c2c017080a005401280c504ba0f8c238843500160a2c0b581f504820194085c03f09e603b476381cf0352042c3b691ff00823af40c28f070a1e3b020cdc50f032902ae25984f080b7073c06d8dc4806b1ccc1d940158016019400a8ee504ba0a2c120805b006a05ac75b80db039e03b4060806500422134905879303e606740cf81931d81016e032800b002a3b9412e828b02d60e8475b401580ca002c77c800b0516097447980350df60bb402d80151121016e0328017010601fc76e8de51d5d005612081f50016016c48b80ed0772011494588450f5209fc10e801522d2213201ac06900ca3b5a005c1f50812090401c803504ba0a2c0b580ed080a03140608069074e096c1f780d70156002c845907f0df6066c0388fe920da40ec24f853f099e1db48ff8ebd0ab242220cdc40900d2095c83f400b81ae1014204803500b6002c0cd82550df6097c12b8fe92169097e01a82610ac9095e202803901da1fa212ac409007203b420290fd228a097c82d419b80b6002c01a80b303361e5c85d82bd1f39002e0e780d701da098c13b82cf0e9649348ff91ef0efa0fd41f8800a8337073c06b8405081200d4076805b0df6066c7f490b504c609dc167874b249a21ac91391ff07e21df20cdc405033502ae2028409007200d40768069015609547ad8f3f1ec214fc37d806f0ea23fa41318f4884ab1024202806904aa422c0cd907e84ab06a403f80d7007203b402d840300e21ec40e780d7007203b4054877d04ae09541f683f123cd02ae06b803901da01a402d85710ade422c055905a8ae3035c06280c100d23cfc79b82610e9647fc75e877d236a3d7a2b7c6fb01ae101401c803501da06a42b7857100e21d2c3a691ff239e1df4085849308e213c22b8cfe9207515be37d80d7080a00e401a80ed00b602ac20182630acb3fa48234403835200e407692dc815701fc05543ef880a102401c80ed00d2016c815901520660fbc799807f01a2066c80880ab843a02ac13083ed1b8d066e012801703350fbe0349015007200d405983ef202214fc3cb806f221e1d44131901a87df01a480a803904ea097e10e87748157087413a807f01a209843a591ff23de37ac09983ef0156097a12dc24103ea0a2c12e83a7081205ac2028025002e096c6f3902a84b709742028ee904ba0a2c0fa840921fa1bec034907f039e035c28e8241007203b420280c500b600942b2852f0a6a10d427890f70926021422083bd0efa37143bc87810c161f9c12d84028acb097414581f5081243f437d806920fe035c25a82410166016c00b809d1eb601fc0d4888511161bcc42387230ac2111c24e8dae874f10240b58405018a03040128021074e14ac7c885330ad2065421a902b21f6400c87b849d09f61eb21d3c4ed09c215742028409006a05ac1d38565236243f42028fe88acb00e40598069004a005c80d90bb216a41b406b81cf07ce1e742d1904704ea098410e87b70e9a06740d4862f1e921e5411f43a789c2102420283a7093f0bb40348277211640ec3ce907e874f13842048405074e3ab487e43a781b200e4038874d239e1d2c26a84e1081205ac076840500d2)))) (q (q (ReplayFast.packedGroup 6 0x5c2451c00b114541863298dd10de535b62758d6c9ecf430c7b382a920c14abe08e87a08fff1ffc30947fd8da61ff439452ab8da61b545c451ab8dba1cb427491aa9b9f1b4c2a2845b1b9e1ca2954c0b90ab54a8666c8521197d340e22c845b1a054a7e29a848aa53b162c30d529b897e33ea425c6c110954a6637186bf07db166c1f652978b3a00ca949c6cf20a54a3e01882508ffb1ff425143ef8dc60fba829c5870c72414a79fcf3f0b4d4a3625f84c515f11e6e2e4879a835f06bc1d652898e921bca17fc27705fd145e2778516a50b1d3c6ee4fd38e561b841ae8fd2a4fb01540d1527b85f21a0a93cc239066549de26b8702815b14f405651f58a7a47d2939c5870c3549c612c85cca4df052c0a881c29f3300c42374f959f2a3e6275dc6c31d7549b61748004a4d702e42ac5269823a0ce2933c4672291499617c8ac29a6b18fc32b8d34a4c70bdc17a8a46a4c30d9493f525f8bf6493292ec2f50d05496e23386bea4b3194c8ea525386ba468a3ffc7ff0a014946093824f06714936277836b22bd492e2a08dec90df1cbc25b84c310de325a924c2f9142d491e3d08053038d287617c8a1ca48b3a2c2dd524385ee1a0a4a2c16b128948f630b9262a477113421b4f038b223c0a6bdc6491af548e6781923785d209aa91ac227240d48ce2c885bea4631924793521f8c92170a823d047243d48be5b6922d8c762a5a915ccbb0c762b9a89dc45922751e860e187a1038d0d5e0a08356a453194c3405221803a00c41f1521f996a147c6594dbd8b2236f290dccd50c762baa70cc4591c31486666f863b15d9374e6e986ee8ceb19d431b863b160934d617a91d49a2b0bd41564cf9973e130c5af4ca5828e12aa646cc4709923082641cb77098e2d5a46fcca511be320c6464ca599f234d46524cf999f234542608c849a6b12ec2638c90994b329425c8d34991b340c25e8c8ca42f11349024eff8182155c77f5215816600ca414c0891051484e10381c901ba05c2907c6cf0d9a2d0a906c0cb01720c5a904c51f16c9481e16f8296a40b0f0421b51b3a36618ec31b8af4a407480c6a6863b1639480e31b863f1635480667a863b15ed47e631d8637154d47de29a811f09ca12428fac541189947be3248d90a3d71c6c1d851e58a8a46da8eacdd12515471632b8680a2bb150425f83a68fa313bc8ae43a38fa20e8a8d9d1b319e5470629389cca36b0f0421d51b38c7e2bca783d0fb220e102478351b18a3e33528d2c4bf09923252746c53d1d19464666c851f19c5460e5ca838f18c11676372859d0d7d46062a2853d1a6945ee61b851f186945d628f89589353269c28f89a89a5f1514697513fa27e1bb2413c8271f39458e32485910bd616ea8acc9d10a4e338a8a2c4e50915443e66d8527139143de61b852713414376296845f00b201542474fb38c923eca5f9c64b17e53416682851f0a46275a682cd050a4e275286ad17b0de5375e31c8dd71d39425e32086169a5b115c696506d8a5241b2844c52119a1421e13585e89f233e4491f506d8a4214944f6505b8cb61b44394505384764502823c5210a4a333a822c44f0d2940ee2a08728a0730c4c34c50338cbe20f280ac5850d964502809d2e10d3d4046977869ea01f1c8c7f6c5410ac13fa637283529b0f1b146c34fd38be21bfa7e7c6cb0ddd3ede02880a29ee30f1c7b84fb38e5617dc34a45658bd63c9c2f186990aca4b227d5c4bb098a34ba7cac6391f293e4606580b91f213e762c5865b0c313e66673864115e53e5631d8aee9f27115423c4f9186263c427b0c5c10b7a17e41f14f5f9ebe27042938cb49ebf149429489c69eb7014404e4f4985da0b0a79fd13f0de53cde31c89c89e5317cc2f14f278b2217ac2de47d383e21f4a788c44f0d353c2e6ab84b71a713c0e37185de9cab150472a4f01882e013420f4edd871e2dd2763c4bb13c53b0625d8d309d7b002c47d4ebb8b0e18e475bd1630b4d3abe36e85e89d5b1b8c2f44ea7811a44ac244848b0782045c0194e959b621582458c8b10ac53a362a08d289cf713242608d3091ff002c47f4e5380162392425c6cd1095393e16f829c8fa71f4c3764e3f83f60332702c6e3095120e62c586cb1072393a701c3c9078216ea6fcc235044e16f23cac6cb0f2a22523bbc77710c537de2348032904f1b2462e88269bcf17b42c88de69bdf20bc3404ded8da2195c3944deb9bba1a0c13985cc9bcf1b742ef4cab8ca6196c6554de589de105a6adc6530cb6356a641c4bf0992320a6edc4591d1d370e22c8e8f0d92370a6eac4690d7d372e09d84b29b8f1cc42be4dc3a3061bba6dccba908f91dd63ba81769b5f008c061829c9b1f18e46ed461f8b16196c30f4d8587162ffa6c0c38b182932a61e791749933130c25b8c94980707840664bf3861a0c0a4d8c6171b0109560f8825493070d7c1a6462d8c7a18b249dc587124124e63648e32926f130c2628cae925f0be46c749218d92450248ec2e70d3121e6005887891ab235460148f5801623d2479c4bd19fd23c6173869691df08b4172829c91bf130c26284b71931231e31b86391aa9212e25f88de80070b4400141eb83d6212a003c045000d23063688f00847b1b4c4d8403b807608f23b4c03f0ed1141622d85048a07147c28148ab8e621a7a3c1c2d70f0522762988e3e84c707a4131419b83d2) (ReplayFast.packedGroup 6 0x45cc1e192df235e4aba5a7c5390ab2463c40e8b4f191a455447c4b4f95ca2c7e9798ad695cb10e49804a358d82391237ac3270de928be34580130e4123e65728b1f09862c1a119c80d012e0a6c11985b724d1239623292de901b16b404b86490e0e217c27b868b0cd60a5401880531aed0bf677d82fc8df3154422f81fa8deb0ca401940978496025a229ca35071629121a1c38f072a28ba15bc2e904d907f68fa8c2683f7154429784ad031a15642288698812f014c04381fd012e36341e09205018a4c1a0c5c80d0b7904fe5e18395169d03fe29c92de812f07f402980ff012e021c32482b705860c1c09f853507ae047c8c780130e421a4c2de86b90b2e122c5fc83430a72114c96f818b001623e429e8ebc831700cc06681fb0316070a1a1c4b50686002c47f843911c90d0e01983430aa2063c256434388a643b4066818b128904fe32482b705860c1c0fe805301fe20641f185950b7a1a4c1a18bf90e4206dc0de81bf0a5e014c1f18025012e0f3440c808725ca14e422980cd20d205c409f813d11be1be437a91f518c91be646f86f8a4df49bc646930298cb319432d8c62856f07f402980871b5e0adc065829d00624c1c1f142b783fa36bc0298087056e4c261eb9307823e4072982c15306994b861c592e088730e9c1c58438a03b3a4419c832300650ade15b81fd00a603fc1e6864907c645cc01883c3053a031c0098bf90d361c7480e92df0a724b969728c8d103a4c0e6209301874e4bfe980839525fd4c065a6865b16954bfe5df865b17794b9640e926fa5e64556945883d07160e3c89a8b3920b62cda80ed1af0aae047419d881d128a49bc25888df22361c9c80e48978e4e43920fec05301fe19242c9885f0a2a225c6c683c1052207f474891669df709e41398ed283fb363404b8053010e1e2446481fc9dd304ac19d41fd88be14d40668ea7031a121497284fc81ff192407f81fd05861a3434785bd0d6616546bbd1550e4107f632482e703fa0a7422780311bf2004c1f1868b104903fe32487070b2603fc2de852f1df503fe32380ff0b263ba42fc8d76a5fb3bd4857827720f14bee373846906521afa774c0ff1dd2092c43552d98e520e5496c52f9a3521ca2774c7070c8e03fc2c98ee90a6a1c843458d76a5ef14d48958033022e122a774c6470b263ba46bb4bf98a662fe2975c4c317a94b460e481c703f646ba774c0ff0cd24b4414785930c8e1c1c345868d0e423ba497592e8a5db14e43bb52eb8a66022c327809701320ae440c81bf037a17047b083cd004a033419c832102e204fc46f901c9dd3191c07f868d1dd24ba612582c8a3530e3c1c58b330a7a2cc28a8c6e723513ba6383864701fe1a2c3908533096a19a4968828f0116193c2c98097057206f40db85c1079a3ba406690690a724bbc40e86f8a0d313c409f81eca03b1be437a4ee1823a0cea6bacd7509e134ce5e58545179133e667c8b7c9a2713145964c8d991a30bc62584c318cd323664684c7098a309a3e5c20b0afd1be697892f28deb4bbc974838da39a1bcc41f87f302160e3218cc4c7179106e685583a1204503fe9688291051e164c3238707049617042de80ff0bda17ec33d80b908a20c641648099037245cc29a8463022e1c8437b848a837317ec40c80c922ce0f0c1eb8d13037e06e439086f90dea1bdc25492eb0f9605da689c3690675328e6898d330972328a17ed06920863b8207fd2ed0c8e4b44147824b0b2616f42e0870705fa40742f7840f0cf6114407f80f301ee12c437440ffa5a20a3c3238593049616f438385c105fa407497680fe8003018c00040ff8c8e164c2de85ef0b821c1c8a8813b01fa03fc97ac6e90d7d407630291730bae14d423181170e421afc24587370aea4072975c05725d60f8a976c24b05fa04541948338a2a3191c383840f082605d40b8915104160b2439b81bd0e410bf608e82fca39b2d041ca8bb285fb4b44125808b051e0a4432385930b8216f49768671239a0bf438385d7013217bc464803325d70c843cc52e998c214f463352e1a5c230328e6c28f0116191c38382c9063202cc05a80e725d647340e042fd8496191c2c985bd25a2022c14782910b824bb42f786710c4e0a043278707012e026440c83cd06721af418e92e90e6e1c842978535036e06f41f18025019a0bf429c92ef0eee4bce1c78b70a5df1ddc62042fd83da04fc977838f05f94bbe46f8c41074e4b648fa8395168d4ba6299820b0e42070c0bd92e90ada07a40b8806701994ba610592df0afe12d427084d525d24bbc95092f18de60e3c41f838b0fe62cb40858b30a5df0e3c1c58b2f1b9e2cc2974cc410de620fc3e192e90e220de43bb8bb70a8a2ed2974d2e9072a2d0a464c00b1ca60e2c46452ed8cf618140628e8a96872d0c6e78b4481ef03dc07c86bea5571b2495552eb8e4207240ff8736a5d32edc6e78bb4a5cf14d4863848a840f081c03d41e583ca156271fc2071c7d4b960f281c2a5c746bc0e052e19b9e300296fc52f09354b761b1834ea5b347d45dc52d18b26191c6bb864704960b0c34692d0a5ab2ee45db8dc317654b4e23684fca5a30b1c161809705c60c62967c24b0b811dde3bb91b6a59b14cc45052c78e6214cc1058580a56f005c012806507d2106295ad2b5098e12ec64a52b59912130467f52b39842130462150c39b6a)) (q (ReplayFast.packedGroup 6 0x1ad435b848f24a20ce42db824b013e038434f41bf812e06fc104824b00a2372a751c6b724c1372e399809f01c20eca0dfc0971b9606fc6bc482b888620aa6e5c6490e661c8435985c11b1a004a641c031005a1c248d780c9128b495c009413f878e10d204bc0870c92025c09f85350256123c24886b90d7a117c23084630b820cd48a48945018246ba517c68b078628ba0fecc83099207f25a9c4391146499a37ccef1215609dc83a413f9032192409f817d17f1187605a92a8827f04fc37c80970c9218745a98dcb00a2091c043866f242a027a5a9c61d0df2025c32485930b8216ec028809f016e164c29787090c92091c39082950d161452229cb530a824aec229461d9d46014430e813f0df2025c8b18819010e192421d809f016602d405c80df01c21e2c2ab869b00261a6438e85af2292045489c81c301f640e477f8c41208610e42588ae5206e2ee429e8bb6a08712d425888dea07320747be92f29d47025c3248dcb8b82370e35d926895ab1ab435c8dcb15a9187609f86f9012e19242c985c100a218740dc4bbf956e2ad46e18ab0969b0e3c3938b31165a44ec599461d813e02e421a41b98b26192442f84f7044e41a209fc6f9012e458c32485950b7606e4384852f0e421a2c639846b0e1204fc46f8c8d0872304481c915488730c84751413f88d610e440e813f0c332b9429c92df08424bfc945883f239618745558bbd177e162c31d86188c3b4a2c41f91cb072a48bc5a6861d152510e6235881d25e610e481cc53925be1084413c38f071648bc59c8827166d31ce219885e837306e446f8467191a00c437c801f0c92025c2ca802f22c6027c05b80b50172038414a91af0aae213c3c5869b0e3a4aba427c8df096a14543278e9318e506e637c8649012e458c0dc884ea06f35d457283951a593e3e06682eb103a1e5a7bed1551a071c9c633484f803e00bc04f80b501be03843c591af0d361c7408e81c283731c1c01886f9003e192404b85950b7600bc8b18819013e02dc05a80b901be038414a826d235e155c28a87c70c9e1a2c39081bf1a0613c40dc884f1dff13c40b84d7787162f9a681c3c70842340c62092ef25aa0e54696832126063a4a696cb450a7a2d1a681c7071a063df43738c729a070c84639d2f318cf1b24945913725f12d4e1d08b439dca2c7e85a8409216d1be637c86bb049649a256ad1671dfe00ca337c52f0cdd1be63248097259d1b1e873872721d519be236818f090a155691d84ac890b14bc96f84fd086e063c8b343ef9a0634b468643c39e2248fa0dccf8f1ffa3bc48559075204606e42aa41fd96a62d5c2628b5e815b292429e8a46812f192404b8f270bd602b4398824b15a902b604b86491e4e014c04380ad053e121458f805307c6363424280ad053e025c2f586491e4e014c40c8087004a00bc1e1853f0aca37d433680b501be038434f80130e3a0fbc46f855925be46bc3d08331037207f487343ef8dc612bc1f784a906560cbc19081ea890b02b414f80970b2217ac3248f2700a6021c25a866f0a6a0f5c242847f1bea02cc05a80b901c21a6434f864f0cce1c5490287a102f61be40198c65031e1afc6de86c70dc62d0c8c892e118aa373c6304b438dda20f489a92f922f64b645a14b1f87ae37d4059824725ed08ce8a48c65046502b60568c67012e17ac40c853f15b102b604b85910bd619247938053010e12d4337853507ae121423f8c671bea02cc05a80b901c21a6434f864f0cce1c5490287a10df200cc632818f0d7e36f436386e3163e1bb441e9135074e4be40568acc8df300b411491af07de1be49754c6798ce025a637c6e50dea1afa633c64904963c9a625d2f3027d19be04b85910bd6192479384f10dc6312c15e80e1062619bc17085e09897025c27886e30b2217ac3248f27048e207434c866f04d6179256ac69f20264b5a119c1150669025e04b829f00a60c6c04b829f010e014c1198ad50b62091c6338d8d1895319e02980870a6a0f5c0958df50f4202cc05c80e100661a640c7878b086a4c025d6c3951759312e76587c725ca1a6256ac6490b7a3bec2c980b30186031433e9038917b47d461488bd211908ce04b829f00a60c6c2db8097053e192456a8d8d046614cc3988a2f0d3508ce04b829f0b6e08cc56ac053010e35da119c0971b1a08cc3e39043206e319c6258bc318de31cc362852506fa196c56a5037991a40da821c2332086207497950439b1a1f1c2db9037096a237c08e881d0672455435e86b10a7212a281bcd8d0f8e16dc1e6811d103a0ce457286bd0ee714e496f838c84673634119434386861dca1c6d2f107193b2e324829b20d2217a17ec2fd1d96410c81b52eb88be4b7a608cc8d07164c1c9758c10a61713245e3530798960e2c5fb480d97d60e2c622409780a6025c18d880ca6070d5c27848a38dce3752406c09700a6021c324880d0d321a7c38e88a31b1a0f042278df50c461e2405985bd025645240c787a0a60319242c984f71bf241a2451c80d0c92025c34c8053010e228c77d82470b6241a4972c78b013d41a627b866b05293bee2de86bb0b2a165c19c8ebd822a00ca406c09700a6021c2db880d1b1a35de6fa80b326112d3e1c58aae901b20342db809700a6021c32488a326122d3a632c323064a00ca5a7c0531bea02d405c878b0d361c743988b4f07c6) (q (ReplayFast.packedGroup 6 0x19240098bf8919303ec324870717f103ee07d921b119220a632480ad025620a451789b1012e2b940e44a2f891e1ae45174ae587be4c24123823302d64bda517c9b1091e1704231914893630f5c230848e9193394c005838f103a22ca413c63b17c51dce33385148d8f18ec61e46198dc63752215c321189503ee90d80fb23510bae63385950b79081e65f852519c507ee324903683cb19242e080571a6503ee04b80ad040e2d340f282eb048e093c90d88c90d8e03ec192832f1052071c30c81c881f7047432481e51ad6025c0568d75040e2d34175824f048e486c46486c724ce20a40e381c90c3245cc07d85bb23ba07ec8608f65221a26c485291231fbe445c88082cd00c611040ee842a8c33078430c8539074e193c34c46c78c92362c2ca882685d719246e185bc83cb047404b80ad03ca0bac90d85eb169a20a40e381c903c22074123824f15ca14e48ec8619005e19bc8238e4523e918668d7914908d64b7a175c1e50bd62d3490d864924d21af435d83210b822b941e6877283cb17ac5a68207243602b404b86490c32093c1239267104e009401781e50d6e0cbc1958721038e0724345826303c21b1c8d784f1085a31cc17541e5812e02b45a6921b0c32093c1238827078e00bc01285af011a17ac10386491aea28bc384842d0e421a2c613853904c62b940e28b5303c9309e27e818d24ce309c05b8f8e984f13f40c68dda945f28bc91f80c9089a309a413c43b086e340c8b346199b86192489c84210bd634cc92886bd0642209c30c4e11811a48125a6c5930c922d342de8d8b0371376e0668c73823a469a5a6c5930c9202b438387210d161454045885f24361bcc1038097169a091c14a80c3019631cc21a802f023a4b42639cd0318e64522613c6c7235e38b25a6c6490b8234cc02b92510676071c0e486bd0d62098c0b584a9169a309c3938f66969b211c5a78b4c9aeb0474863927e9a67192489b8f60936343047b282a9054a417c93390a485d7397c2328da1136206343cb82eb0199309e82e8f63055242fa608c38f07162a425a6cacd1592403c5638525159922f62928566840f02b490d80970c92081c51c8c1100261c8434988bd0d1e159245ed2cf1efa2d3456a8d6b002634cc51c86f30d9220fc41e8801226a22f40178595235e4b7c29c855908722b925a6c11d038d22f6633824f048e45241f1866f0b76155c45e4ad5816202f418948bd848e37f41ba824f22922b5408a84f1038e14fc0bd881d117a0e2c5a692f8917b22f46134c678b7a170c35d925107c530463248c1118cd34ce05980c30625340e08a818f038d319e21b85951b15304632486930e421c2491f4bbf831e4b4a51cc0cb255126c66ba8e92840f02b4103484f85be0b8c28a47198b261924793866708a7378428a42078b261c1c32487210d261a3c0ddcd8b10bd06ce16f8294815b14d429980ad24363042056c0ad243646a2056c71d0c9202b4696871d0a3a14bc2998207015a192440e89b0815b14cc103884f036606ec90d852f0a3a1c7432482ed22fe404c2f5881d15ca114c11c8d030159114e36081ef067605ac8064207909e07bc29985350a5e1c6438e921b0c92164c90a92571c22093c0dc869b040e10840469191086a193c0128ddb0de6212439c8c670eee0e2c5df832116a634cc95d84531471376e379883f1002376a708c5930c9240e48c885c0909f486c29985351822486c42791a89a5b17ac34f484f8c9214cc778884f24361bcc41e91350a5e14743648d2d211a44ec1d34d2d8e3a193c34d484f9a5a3bc490d85330a6a14bc38e80970c92495c0dc8435078e1a6c31392d7191a164c42782631c214b5e327842125ae35de6bb8c40a5af14cc379883d226a20fc40085350a5e1b246ed908d903a4be26edcc37186a376c6184d2d8a6a486c04b86491e4e423469685350a6630466468c11071e20740fe4d2d9a5a46a640e8c4a9a5b2074696513ba35244ec5dc51a98a7a30d2696c5330a5e2b948d48d2d186a0e5429e8bb8a55f01642dd4e478c9217ac723526f85e609fa8ecce5300160e3c4594ef18a5e486c04b8f7d1de249fc08e832525c53bc690d8f7d255e14bc29a92150a66025c19881c1235e45cc8b1881d04720bb47784f7d818e4762778d26f015a3df4671853d1de144ee90c913a815b310469680ad258609641ca8bbca55f025c90d92d7062602d495752d7812e031c957c11d0a5e07046e48338a42b485495752d58036046c97152cf8f161fda957c5930c9217042de868d10be14541e082df086a4aa605c8312a4cf089c14d521b841248ba4d8ceff0de62114389869b0c9e0e9c8fa86c90d8214f490d8aeb13620df45988c07146e30242c59270a01b1a3480691f4a4af19243348f1110bd48be39992749c8b1b0429e921b17b62bac1be8e44a42b37843248593037214543468d8aa40b0f0401951f5a43244ec5ee519187823c4421a500d8de6211c39185630a7a1c9c90d8bdb201a0dc4722515586ca3b825e6d155179a131c5f65155898a4c2a89dc6c11c8a0df457651398876165489bc3c10b81423629786490b2640e42e083c122e63d8421a8127211940e681c885ea11b032497150398c92164c8349037803a00c47b04eff97ce0e545b84ef1981a0e545ca4dcb81da04ca0dfc30d0591025e04b8733037e192429a812b0e42) (ReplayFast.packedGroup 6 0xaca3adc38b14611d561c58b36830703c43ac87550eb6482c02086330a36386c0c152f7809a01ea8ecc50723b14bce2948cb891970e2c4654c718a66082c6b6493186b631c2491c08d01161ee248fc91f09761314498491f923e12fc4914f1788ae12ec23c4da78e62369a1c8c3911e2d243629884dd1add2426486851f12114bc626e860aa2d30da48b452ef8d8a48f27f1c7090a561c827bcc6470fa93db635886bb0bbd38d671a8f6c9e573cac7f181a51ef13cb60d28f2c9e47388c56a4f139e463c4a12ac52704a94bae29584ac884702fc05e808d0116108a972c02b00320f9233cc0bf017a19e41c4867ca5c7194c7b352e18d620cca92bc59124ad44fe3258d909d3b44fc74e52d98a4e14944ec52d7a5ae148c290898ea5af264c2948bea935326a4293852318ad46c68d88cdea5ab022c04687c6a5a70b1c965c0e101394b1e1c285270c2d4b1631e8682a57313442a38576a567085c2784dd98c7a3762280c3710a014aa60ed8dca927b16147144185830a24f26edcddb0d294a2640c8170a4ef191c939c5990a2949c636c9270a4b709c43d686969ba7380c21b4da386ba368a62ec58b0ca2374a3e2cc5d0f893d261408f48845f08bc1995257845a17a290ec23b23c541561e3850d24392d361be8b4c9d9f3b3c20590548f6b00743da524f86460cca90ac64d049647827d7c64d0b79228e45180329bb711446ed41d983aa07340ec8faea33b284c17c8b04a037035c80d4ff580ba036416687be9f071b9c8ce4eab8e123aaa639c53d236d011e0238c729eff25141e080129ee7015c24447738b321dca790cf73242a3c8207cc0f501f213f27bdc535091d3dde333839c9ee706a47904f1f8352067c78f4f6f810602047fa4b4b977a0e545a54f2f85ce0a726c2c6c50a52185a629cd8518a53c4e7b78f129e1f3cbc7874f179e2e3ddc0d08f829edf3dfc0d08f729e5f3dbc0d08f7a9e433cbc0cf8f20a42b06947f3520586ca05da8fac0f1026537ce6f98294a3bf1cf408751d9889a1e2282fc1cf20bd0f161e283e4a3ab13842bd475f85a2477a01bc03700e5197629884e10b010b9632e875e845b08b4172826aa353068c8d3c32106b2015419a4e2785c6389c8a641f583ea37f42e04355881e0d52880c64522011ca632582c28cb319642a1872884e30ba413844d38e5a134a8b4c6df24ed4516632803302220cd289dc45709764a22636c32118d944e609284e5091944de09591a2a2671b2c32d872887931ae427e84ad079248ea891c44d08693c460958d829d07195c6dd8813181f20bc7414b97981e0e545cb45e18b321782528cf110cd20e6244ac253069d20e6219849a8f0f11a4257461b86b2468a27cc24b1265110e291842786fe185a1dec359102d088e32986c90d82162c945877723aa3d9c41f884503be0be417882fb23961c4c52888950c36172c2e6844300c60ef412c876b044601d441c84f9084d088e1b982230f0e4b1201ac30d0069445e02c8e1098db0d6c6364f8f89763e3c379510d8b8e435a0f0c1e103250a6622083bd07f508d614c8295046a0e62880c5930a29100e2968402a18f0d0483a47e38fc645a409950c1871622ba85fc4210731429600588f6930701a4033898290f7149c43d509782fe4b2a846c535023e4512836c4e51b05417e06b81f3249e01ca82ec40921f924b648585410a7a24b281cc3d91af540de2a088baa023149426288b0a01b13947b247498e921bb27c8c64b0e660c3434b4f8f907e37ae3f9917090cb161431e886110c6219440987630e8e37aa7b3c2f50c7e47527b2c3d91b2d25261ec8e669253124c0c28929096e25227b1cdf305390876368821c89a71b7c269482b8a7220aa3b9c6430ee53c9e31c92729a0b41b46824e9d8c723a723b4c0d30ed12efe2978bbe848b19341224d978a5a365a778c6e122651d0e02f8742830307440c047db856a1f6a004c05f00113a4e36190969cbf136420f4e538d86185a185c30b060a0332269c4d30df9391602b83e29c5b051419283349bf308e42d54de389c2182a6edc2e31bc537560f885270ac5370e80886949b5f0b241638305053935d606380c90cf134ce28a85130bd10d4e0a1835291471bd44514d0382823a4c35e8d7299f31abc358810498e7037404f4c2b8b2a0f5c2dd400381aa000a2d6c5c30b7a16541f143079852196c61542eb8dce12ba0fec6bb0d5a0d420c5c6e50bc902b60fe8cf8812f025c32480ad04960b241638e23060e0bac0c58c731b5e0e361ef930885d714d42998649015a092c04b82c905d61a3418385ad03f620a442f852f0f1211340f2833b1a66486c06492d524a20c840a890431aee0f341c642458b2e09142de418b8c921c1c2c9818a98e71924163830718e616f46fc8593105131ce32482c701160b242d6869303f64ae43904c678b2e07ea5e6c46707950c1e32482c70592170418385970b260a7247dc6e724b520a616382c9060e0a723c6c5410f1908ce127823281f70c846df40ad81f612d40568649179a04ac6a4848b0d6a2fe441488ff001623ec25f88f6984f23d400584c511f52f3607d84b524362f349638c8d103a0e3c67c4bcd81f612d496380fb243632341c58bcc969b0a141564ae5a56612ec2638c22945f41447aa82a72131232603d817081f7232432480fb0e62486c5fc87091f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1548cd4ef983aa47d2756c0531cfb0f041f2477b8d5e1dea2b2c6490cda15926b7cd6f1e0a102c2038ef89adf441487a840d1df91b7e39786de9a9304946a4482589ca35ba36dc64b1049173e36d83f50b0a09642e74e6d84da37f42cb85bc9bdf1ccc18886490bf21a7a2bcc1ef22f215e26edc6dd1bce44b48f082e90fd1374636684c50a4a45f26b4c5f51cd9359e22f908c9acb025c30147f58d8a1fd268ac3d309111ffe291817f0ffd340e6e886ee994b13747b24c11879a399a5a9c6dd23092c4e32b858524e12c3e1c1860e961b13542584b0384b242123e8c5f50fa12c06384845f21ba1eca57dc733264d2be631f8d1495bb18dc8304adba1363d5c15290b095832b046b3865b1ad12b0632986571ac92a8603f805d01a2470a54dc35b228a04848d14a998b1639f224fc2f5093d287636186c5190d285627b839905ce19ea509cddb0d3d283e04192548af732942bd48f98bee20c632485bc8ec70d7440b46df86ce0efe19986b10e010bee1908b5285e323e417883bf0dbe12dc3b182fb15ba17ec58642fb8ec6462417d8c6d132a17ec1c78aa08ec70da43b184b51c1e1cbc41882fa932b0e3c54a483198da30423b1c63d096e2b7450a83690bea2c3c2c286570d0620bc41888130ec637749388239102e2a6a17dcac30bea0bec56846df877e23e425a8adb0bf617d457f8a1316021b4432b8865207637b457c85390a7a1b7c57d846509510efe1df84c5132a2a641ca8ab0932b0efc636928c8db304740bc46598c8a4c321dfcb07096e2c4c636865915510bc647c82f1098a12dc1df8b130db231b455446d985e223e41df84c50cb30e5456043bf896a0efc36e85f5230e2b0c17c8a0e877f12dc25a83bf15ba2c3c2fd8b0d142a0be4564919f230e2a6c3588259043a08e494343bfa3120efc50e8ad0877f0bec17c8a0f0bf6286c1b4863d0cae0e3c5048def1026377411c881685f7462425a8ac30bf62b3c506863d0b0a0da4368865710ca37b429c8d030d022a4c418876324e10bc617688f9096a19fc56d8a13233a0bec1788ac7077e17ec2fa8aff1602467c54c86d923122be4925865710c90efe47c8b03160e2c0436586ef107a1f0489a88450e264a3425f8a1318da2a6412c89950c9e17442e686a7077e0d140ed8659001126565808a13067a09644ca879704de0c8c943499586ca2652581c8f915b62c1c94685ef15fe18f4581836506ae2a6471c883f108a204c3a3935f1d5a160c35d92790b4d4d7e3278680960723e456d85ef15fe18f4583928d0dc612d42ec85d516060d94943833b0d7a12bc0a383ac96072bfc11c91a906ca2a64367932d228234cc2c38b0291f3130c2ae84c9080a23e425e8af923124d7c563527da4fa205a9afc38b15614a7632d929c89b7136c707535d897e15e23dcc2dd0f714d6e19086bea6b31ccc6ca535788ae1b343a446898d1e1a2439042718bb209c24b0d35712c60dec4b0535787020df44c55355870a0dfc560449b832606640f4849a877711141dd5353824e04541f653518ca63c9a9a7c5f90ef94d362fc85bca69711d40875349838a013c0e1478380aa01440e3421f8442087c3c14da98c8e36a294bc32101f64a5a9a3c64b1d554d16584824b2641065607a8194a687092c243c71f090e36266c48338a6831cc46ca494598ca251435f533f89b212ba99ec5e90c9e0e9a99dc44f0f114ce6016801b04a1127e31f8657093e1eda99bc37f1c0d21ae2fb864310d601643fd4d958e0e3652381c4ef0dc21c0a99ac7330c960c3434f52bf8dde4afc13e47cd8cd61f32999cc650671233e46785bea34f469c1de533186420d6c0908336a65f092409383389e970d6c40b45df8b36177a7a2c03302223a5a1abc32106ad37fe19083bd06b20ebc1d88dff069d3ce610a8858854f0e0c1bd899285430a9c7a58f3905423d12996c71b075d4cae35786bd06a14ca615b8514a64f0c341d743c58c86217c1e283989a93133c6a4448787ae0f7c243901ca64b0c9408a8d7ca6470f6424686b91af54c8632685c0a637193c8805319a6320e3c1ca931aa63f17cc7c8531b8d6249845dc4df98d621abc0958f7b06720f346fc4e818c8e49dc161864f1d014c663728b66a1270e04749504b803604543d0503f849204b419c42d38d761ab41a742a981b60b4a153c2a921260a9c82542a985520a9481f53178e3a0722214c2e12592186c18943bb877610a298ac0531c214c4e11f867b089e13da988c0b704d5310e25f84c5188537061958dc0a2a70b7c8a9530f845a4b2416347539bfa4b242f591a88cab19543a942d385a6489a986c5930b814c2e32382c8a61311342878434826f04dc8b5829887f7035c039400980120fea981c7810fce1002980c06501ca03326e0c7991b81415605b80b90cf53c8622690548ba7175c2e94f05a1f210247824e439e42390a5a5cb4b16920e545dd4b4b871e2cd61c58b348eab2d2c1c78754a5ff304454983951555344e62592ff07162ccc1c78d12a5ff473426292f9968e0e545dc42318dea35ca0fdc031046207ec1f4474381da1d0a828c05907d11dc6068877084ab0e0c12a4ec98dba178633385e080233714004801107f5386e828907904ea3bd26e6c7ad045a1dca5d7cdcd1d912cce1c5838f16652cde2ab8e17019928c660f838b16520e3c5d741ab8356) (ReplayFast.packedGroup 6 0x1b419a832503c23fec8d1829f1f8e0afc15a930f212a087c839406d9f1a3d3c01f80371f8e03b4000806d2152039c2149073109a1de48e78071021101b67c68f4f007e3f1c03685131bbe41cc0638341014e3fec0d280ed0f62146a053c00110ae0cd2036cf4f1f1a00dc000909500da01c60d28ffb03c2040419a406d854a03547c6803f1f8e03b439f404180020144067809a806f3e347e390210002468c19d80371e9e01b486f807102dd00de01f81a9014d00067c6819d234600dc19d902100823f1c0008f4f007e029e06980a680030104000833b006e01c40b94041806e0104037c10d0381010601b902103a20cd419d80010d7a1ac48d180cf1032055c84690df00823fec0e1871d0a660ec4380804705720af484a90a906ee0e845e191c717710106202806520d2079c6da81b70926434425480630a8e143c2a78b3721b60b2c04282990882488c0239227057a036c8544001866a0c9419d8229006e40848d1819d1f1a3bbc01c80d703a201040538fc700de22dc834852f039201440678c65010e06dc83481eb21c236d486884470926408477780d7031a129488b842d2196033420482cb0001029e0e880ed021247443b683a123fe42a442692c920e501067c68eef0072019c00580a6806f010401b40cf9f1a39bc05b80e101be037485490211dde00e4067819d23460cd435e86b1000a0bfc83940cf81be40847c680dd1dde00e407090a9019e054c7e3885d1ff603bc0cf81cd021d054e06f90211f1a0374777803901c242a406780b5039e3e34076833510ae3fec0cf810f87424742053ceef033a00dc08780d7204101c606e883521c501b624184b5025e0a1a020cf8d033a468c19d8335029e3f1c0b480ed21be01047a7806d007e0a7c084876d0e7a47fc3ac8091014e372c24c90d0808305a486f814f1f8e03b402f80e303ee10141928229009606740328087036200cc7fd83b7008e0ae484a80412196445c86d90d109320a648b58ef88083020402280070eda01042e48241044241ca01bceef038e3e3401c8335064a0cec11491a3033a019c0378db50362054c2498f4f21be46f401b874b0e9a1f748e7934b2196445c03890da838f3e347778039234606747e380ed038e04247fd876d23fe010412081cb20e5090611687e12129071e7c68039033a03b4084873d0eb206c47a780d1012501be8d188b700ce3e347fd80ef010200e402e8335064a0cec114819d02121db403780cf01a203647a790a900a20af42148de1006641cc84a83b71c3901be7c68039033a3fec077810900de1d4419a833b00e6003c8dd822900b209442db90e2821f3bbc7c68fc701da1dba038c29921a101b619a8325067601c40e3810f1f1a3d3c01f82290d76067407682412042072406981cf0a5e01b48e88dc921520e7c7be42418112012c032819d04a23a2c1048d7b00da0c5485441c780e23d3c19a833b04523e340e081c7029e1c7c38e8fc700960674128820900da42a48bf83150bf2404a038cf4f067606747c6824100e207040a78fc684833d3c7c6819d067601c4087cfc7029e043680b906880e30dd4854806d81da035401f81090eda1cf48ff875901220a9484a8513109a41ca007d1a306760cd4192840504860924007847104963e340388eef02ae437c23a806c80e30cd419d824923460c942028243001e11c412590d1081201b61f090ca801f3e3414f840500da3bbc01c800f021e04340ce80ed01de3f1c42e8ffa801f0a7c202806d1dde00e439e806f0eb21d440389021001e3d3c0688091033a06940f08ffa801f0a7c202806d1dde0ae415e90952152003c120407180de1d4439e8759053e10140368eef0072035c3b480711e9e0ae415e9095001e42a2036c819264e3d3c8108769035200fc8ef8758801f002c036827721c641cc13890e521a2102c204844921be432c70890db0c2a003c0eb81df03b63fec8708fc7094e36d2007c0d900ba0b347fa8a0f00de003c0864f3181ae03447984eb19d624b6c14c52558c9a17e492a82451d154d7e675864115ed4d363469100a68f0a4411b51f5a3ea20fa99fc4c51c614c9e07181f6a3c317bc8f0530d889e10d292ad2550b754c1631c8938a5cf18f45ef52438dce490a93cc67307394956584824d0b8549161229244a4874cac2574231817a08c221ec43d07160e544bd4da588ba36928fac7f31c61471e2628bb2a3872f74293898c812b034c04a506397ae13145ee4da1997618dc65e4bab94c618f45334ba3974618e45d542d985b20b5c83144ab88ca368442e84aaa33b1ac42574f638d621adc35e8f6287e30fc40f0857e8937126c256519b820206625e4c38b1791465e5b28123871e30d2089c113024600ca8c2c63f24852a663688a98a2f31b8c99f503b8da640ea5a6c63b16993fd60418ff494a3190c528466f805a19ba001c1d700053ac62208eb096a71cbc5a947038e664d1a1b1c3630e0536a63838da8a16319249a645df8dc6177a84dc2b9232d3b262f88ec8a037036480d403781a200da394c30d0e5106fe32581be8ff719143fd4f778c863dda834c1e7238d418640389169ecb05ac9824e518d8a39427b0c64320d120a632588289d4f19247b0418181b60602337c01b0cdd386608f92e6993714d4753459d8a423862193c3270b39323e647854119353d5e06f88769e0b)) (q (ReplayFast.packedGroup 6 0x4ce95683ba81d74c0c09940dda20e446c87d900b03b212641ff80f10fc50246114800702c21e5c007812f044a09b4921932b0196031c05e833d1c02061c0ad81b1080a012c048885b0afe156c279850f01ba42a40759009200a400c7f5849908920ee406d800881d7017c04080f10a361de43c0920b23da1f9c0c480eb0892034c154903081d70ddc84e40d380be112424c87cf055240aa048c161025e07f40ad833d080a01941e5803301d603d406e80910ab2034c883813722250a1e0d88229082d094e8128f5303423ffa120c61d0afd08a60b1800684331b9c25791dd0d6a1af401f4007800e0862110c7790c620f4210fc2f305f22c920f9c6c30d8a346a0f3c08300fe02147a141c18c9622aa0a9c4dd020714c424840fd801e04bc0b9406ba256123a003c1b1000e00040b68416800f3a5c003403f91f6228a003c001044a012c19585d50bea176c0b3800f025e06c411c825300d60194964826b106603bc05e80cb03d603542ad8103007e03f40e08779239e079c0768007216a054c81541e79f16054c7c041c1a5523be47ba4103820646ba01fc001044a09ac007812f02ce02dc20a803e81a7034c07ec499092e441a069d105093a446a007c2250096019400780d3029205540f3833501fa0c8413588b7228a031c17485df0289034e007822501a607040c387971c0209b415b80c7043e056c0b0881d1b3e3f341d68fbd1f4e07cc1bb8bbd0cae2f0210fc1c104333a5c3cb41f39f620e847e141c1801e07cc10c816702b6070210cc2250362003c0b992c904d60b2c11681f30b8a10147d881d11f863f8406d8fd11faa3ef41dc808300c6112491241f385d2177405787e881a7003c11280d302c605b40f983351d2e48dc7b641f3844a061c15b8698836f0e5c29b41738dca02ba069c00f0362105a007c079044a20d4007879704da031c06581b70aba07cc10c86b10dce156406981731fb108660f9800f015e1e5a0f9c00f03cf1e5c0f1c1491d2d06de00787971d2e089400782b71c02061c0ad814902c23f147d48063036e3f747e08fbb0892036c04181d10ebd06de1d08fbe82e73f5c2af8fac829f023407d8a9a801f003c0a7835b0bb606da057c35b036d003e0a7804b044a17642ea85db00ca09ac05e80c7019607ac007815b065e02bc06a81e303cd035638481f2801f053c2ec800f015f1c9c7ee400f80ca012c112826b017a053c0f580cb018e4b240078365075e03bc19a80af0e6a08242ac86bd10ae13f40f3400f80ca012c112814f04d602f40f580cb018e17bc0d185d9045a49dc2ea81b102e6003c06a816703c7156c42c40d5844a09ac06580bd066a451435e923f0795003e112826b018e02f4025822d2592053c2ea85db00ca1c240f181e10d7e215c241800f1e323e8c06a8f68801f3c6c7d28fbb001e3daa0b9c065009608940a7826b017a07ac06580c70baa01e42ed883503ce1c240f1821902e60cac0f9c6bf03c311b40f041eba2f2119c6fb41e78aa63f620f1c22504d602f4025814f0baa01e42ed883500ca078c0b38fc683c714bc384817303860cac0c786bf03c311ac019414f844a012c2f781a30bb217542fa80790bb620d40d88065029e05240aa8e97066a08b4964826b116e1af407e8c6524ee03bc06380cb227205145e684a903c2120c91f85070a1e070a0f0c0c700de38f416288570e36160421e8d13072103ee1e380fa820700bc081894483b304bc0e781d903ba3fba0d8c413036100fe818803f1f2d072e4e089d1138618bc72841838976131453b40ef86ca0eb2069c16723e1024642c92eb0ab500fe0f780dd1fae4024076819f007e3d740e590b90742036c0f987930f22482c8f680a90fc20cf411690a0807f067c069803f01de060c04883a1053e10a485c41cd951e287c17b8a52836306c47ed815521c5072e15e842881df067c07780d3007e47420e3c4510ab507067b68334836306c42088405044a071c0e0826b0f2e0ba40e5902f02ce435a0e5c5c51f36447489084992552112498141c7839e06c420882251f36447488480ed0932070411692c904d6428c85d82cb05d2020c06d8dc5089244820e0c1b11d2d06de19083508363058487141538742291462a920f257d043e2c99279142904363658c5c821308540744105a25e358469f84b71a4d040611082d50511038632385a10522145206ec1db03ae07447d040d5834a10f2067c9cf0a4e3382053c46d020901ce988807a80db43c4886907880c332fc29489d0806f10c401b4041870a2ac201bc52b0a9213d2007c03f01aa0a9402040019f1a000401b885d1ff6019c8d1833b066a22dc1148325001e42a49538de125923d3c84a9073007e0694110806100da0edc019805921960ee48684071818e02d40f188151ef901b607780810f35010607781a50e7d003e19d8f8d000200dc42e8ffb01de020416881d7001e01047a7803f034a035400190950a26377c83982e700c24394084876d0e761124868400f8676000401b8f8d001e21747fd81d705da03bc0368eef029e40841d6819f01b60e844c591d106ee00fc84a82b91e9d01b6077803901b21dfc03990210e9a473c08481a51e9e037c7ad4037800200dc03680df1eb60cea036c33b1f1a3d3c01f80371f8e03b4000806d053e0cd419281e11ff6069403890a901aa1cfa038c0370002) (q (ReplayFast.packedGroup 6 0x1494062847908aa1a94034853922f901a6005806900ce12cc37188fd04b249c43939076818b23d4083909f03de404429c82ff066903064c188b2804306841bb401786ee260c271818509b212d41bb83650772112c485801711a222bc46986f1107e1fcc44281070a8206c200bc0c100420ddc1b282fd0326061426c844b121603142ac82290a82005a114c3951175005e0c281b102be005c38e837706ca0ed40c284d9096a0ee417e844b121610140328ef305324a9c12982d48363061427184b506ee0d9400b851d0896242c03380650af205ba0c2c37706ca0ee422581b1030a0bac271844b06ee0d941dc81b11216131448041b186ee260c48b837706ca06c4083806500ce05dc0f783b9002e1474225890b04521eec29c85631016210437886a3117108a611481ef00d2019c86990751f9222c41a0849d11750a6603285db1ddd005e24b83b9002d030e2168338816704ac51086bd1ef500960958a210d7a122a011c7331c91005e22580250946030425381ef0aa606144858377018a01a40328021002e008c05983ab0752157c2ac92fd018609442db887b0832057c19a81930d7a13f44968563101621043799060818701a41bb84a301660ea4033834d004a112c25385530abe061412580c1018a15640f7890b004221ec95b815f066a064c35e84fd125a177483040b386ee0d942518553072601a4032801700460a6439080b325fa16d4128829f0582101403487711e8e09dc79d40b3818602cc2e482bf02be0eec18b429989460e4c03480650532386c2a491770676057c95b45dd845222c22a4c3770726030c05983170d222082251c37706ca152216ac377073e222c43f88810d9a1bcc22b82d5107e20f43f987f9110a128c01c905e8a93154c2258025094e157c2ee82772152030422580c50ab2242c0348067254e0d342a485df1f8d152606080210326094c2a445df80ce01a41a68341206d177603490728bb701a48f9455f818a030403480210ab20ccc0c986bd09fa24b483b8275209d154e2af837700ca0d942a98ec28abf0094225855f094e031406080650042057c0b5833503261af42ac84fd125a3bca2e4c3770726030c059801710420eac15f83171c9220ea2afc44b004a21c40c2c9290309154e0f7837700ce01942a9836502dd155e1398ee48aa707bc8e9837700ce0194902402580ce00943dd42ff80ce289a012c02505d70ddc034806706be1dec175402588960314060855708ca129c010849b004a154c1bb839306ca208417f45538896242c1bb806900ca13641b286f909c6131446883951171138e27188c48a9321cc1ca8874804b0ddc06180b30e363acc012831706ca0eba012c0c5004a191c21b451b820e186a271c39511c5129e1bb836505f9129632385148893112419c444b8896125e1b28376889713ac22542fd86ee019c032820905f911d6276844b86ee019c032821702ed112635e860a888b0be496244418a564d02218c52d1afd10b635e848e885304ac0c444158c8e1c821d0c6cb08290dde1d0835b06ed105631b86511a0510063678e3287ff13941fed18d0d7a28821ddc065083e17e495b42eb80ce136417543b989ca04940d843a1a2da0dde474838f21810bfe033806509b205da17ec11d02dd0b561149010859b431c7e442bba13e041c005806700ca05dc08e84b509aa21e447b852926ad0ae60958e571ef50aa62948f8e854b1b74380429980d2019417e42898e621a6a143c5310aed09e613c8ed884d7049474442298d9a1b3c45d41eb86fa0dfc4bb41dd86fa0dfc1ca895e83b33c2482e910883ab1aec35886b70d7a17949368f6c839f181c2f241b180ca3e120d4c059107506961cc84f705ce37ca0d0c365024a00020cfca91070a25e20cac5fb07b2138c37e871b0e3a36620c4c5350921061e35686af09c62f4209bc4e5264504d607b84811e0904ce1ca8a9e8263165c11285bc81fb4a3458584bb15f9034e0698e3481e303c40d281a11f0103c678a819f1e6503ae4f6854513c503760448c0281a73cac0d4819f1e39000e0d08002814b0e646d74073a66201ea02fc4f10023237c874400f8e4a2d32006c0ad071e3232003c2250096001c039807b016e37c40b9804b000e08940f18072800f001c1658df101fa1fa2003c287000e017c0b0800d0bb2225a006c00f00be001c0b0822902b606c42028225030e1e5c15b833d21ca42a4868844b03ba12740048135014a036c3c0920b20621f9c069400980220034004409180fe0214792405f850e001c0b0822902b6003c0d8822500ca017c04880dd01d60adc87240eb880a08942ec8ea1223e442c81a90bd21fe053c24c81cf01b60ee488a844100110376143800702c2003c097804b044a0194138826b0f2e02f406380cb0bb617540f5832f01aa156c8774091801e04bc6fe8173259101d6044913d01aa065202fc007044a012c14380910bde0cbc08e8111034617542ed864f0452056c00781b1080a019402f92a5045a0aec0a7839911dd017e2e2864f044a49dc02f808901aa066202fc0dd00ea075402f4075a0123fcc80290031bf6126422486bf08023c843ef8133200d017e02f808101e203ac84e90f5205a3a1c35f8f21220611141dd87eb00ea482c3b5813101b60cf496490b681d7112407584991d3643e485086bf07723c841fe91110fbe) (ReplayFast.packedGroup 6 0x371697989ca9b8327342948cba83971c440e54c27984e32f26d2c2451b33164491c8c769aff05e407981769adb0f6490f4d15875234526b0c12506713456272848b09ca345408948f59d1a23d267fc4c5097e33fa5c0c4bb170134fe3af824b133234ce08883389a5f3c3c78f8f2d1fc9349e8448cb69807300c7034c8d991a32da601c6cf17071b2c5b548819f562202568c6cb17052b3e31d8cec93331aec191832512e3124c6bd48119022336a485c90b159e26aa4aac95512e20dfc55d4955870a0df44cc4951980625541c08950935b2b444b8838113592b461c1838515a12de65cc84c516f1343e1be8bb899870f6c1e984a68cdf19bc1dc4ca796ce14945b0412786660cec09384a6830b061419c4c9b830a129c19a4b27964e0e041bd8a90964f2c9c1be8a92992725fc2938b66992330c429489a0991f29842938956991b14a44e44c87872a2ec2642c12520d931fe5b0852912fd31f652e852912ad31de371912c98df07c495d4b5d96ba18ec54a4b838d9a1b3c5c1457b8a8e15ea4b0c96105850b1606f82c498cb14c46a44c5d848e0ea2012c535025626c4012848b08c60ee2570c8bb1b052b6656c863b18fd0bae1758ae10c76329a627c9cf0a46335a623c52316c92b3e1c28ace9887148c6684b3b954e0df459d4c278a52273a601c385070628325f6c3650abd2f461bf837d12a12f3626084c719f52f0639983af076208041844bbd82be05941d8447f8b6211fa5a6c0f303f92cde028805503912c9622e859108712c360a08b0c96170ea42444b098c7e2bc257ec64d114124064808cdc95c732f42928ce0956f00bc3a84aab8e360d7c6d54a9b8c9a4ba243fc247049e0ea489c47598c9a1d620c1c18310fd2a3e268841e94df148c66945ad8b8616f42d686bb00ae35f252ac7070b264bea522c4c50976330a513ce012651247614b82df1239284e1ec91f6941f19a43c449ed86be278e09e834c93af2fa425f8bec9317310c62784bb188d260e76389d688ff11fc35f49619eb60b124a2c1a109e124b607983389253091c3a849178b2e044a485c381070625ba482c007083924062928cb891ff18e4676482189ca360c4108d9690e72584439837f070a2aaa47ec031003e094247bc2171ad923d66978d4091d3100c22688ba91c70ec48d488d3828e0d32468d1a51941231619092b09177117c29688b9893603d4256431186221a7a459c52514c122c605a926a915f014c0e448a38c86199c34a476da07e1db244bc38313212246384845f0d7d22361d485c8911737ac4304881a536343a43fca6b097e29ba43dc381156d21e693e833490eb324c25d8c8690e70e0c4b048718e621c7c34a485d9ee6122a42dd17f0b012136364851f0a7a45f241cc0f5033120de1ac9136906b15046e8421982860862419c52b0b0120861e98112903714a429089ee902b187479c48118a4a32da318c1e10c61202e1908e9706b60eec19947e987063612233c4670de10bfe17f87e9136d201e3c089b48af71174298857a8ff3132c6d2457b9c6e132c2bd47eb8e1214ac45047e985fe149c64247e786fa3a4a3f1c43307311f86647853d0a8a32422f1c22d0bc51f7e39a8e4c895714ac2a384aa8fbb0d9410847cf96a20e545e247cd884e20fa339c6710ce603323dcc533041621b40e1881920d205c23d8c6c31c511e6e63e825914a91e4e2938e328f2301641d4477986b61de2332c8110cca3c9a3c2c3a909151e062918c768eff04944984779824a468a3b8c48f0186118c2308249048600ca3b7c0b722ad1db612183a88c1714d409580250312182c02c8e9e8ed70cac0d44769862a42ba09ac6cd1c65002e005813480d7002c03540dd8016037210cc00b043101d6005807481ab002c06a41e18016078201fc00b007d053e005814e8227002c089475f80164952118c00b04611d6600592448ea3002c54d474d8016284a3a5c00b0f711cfe00593428e7b002c999472580164d1237ac00b1e890fb600583ec8de3002c94c46b580164d4a243c00b090d1a8e00589448c63002c94b45df80161f322eec00b2629176e0058dc08b93002c637457980162c22185c00b0615157e00591448aa7002c71f454980163bea271c00b1c2108ce005823285f7002c17d44a7801631921c6c00b0719128e005901c893b002c37a44978016326a249c00b1d1511d600592a2841f002c107444b801622320ffc00b03fd0c260058308885b002c8b043bb80161e121dcc00b22910eae005914a819b002c0664033801600ca1d4c00b22550e4e3208ad886ef08e48f142ff8a5214944dd42fd906e13d2175c6410c722b8a16ec5991a65003e00791e285ab20fc7e7400f801e206a160c02d1f310afe1be8e328147028c74280510cb10aee00581e1107200ca14cc00b05b9094e140931a845304946c141b18c861a6a0c2c00b024e3af2060c7310d29002e1bb800b06ce0302062c40920fd03060058475100e242c2a0837700164624482406984961934731406789d61062005c00b1121019639983ea80431c741da40178d7a4672005c01711fe002c010801706ee085c47a84970575002e010801706ee019c032890b0016124c49484f126ba23d441f852508ae1fcc23c810706ca05d2005c017214a008400b8377001603044858c2706ee0d9437888450e2620fc3f986cf11ea)))) (q (q (ReplayFast.packedGroup 6 0x1bbc41f87f316c22d945668b50826b070c0868c8718fe04d20e1c1350a3a042c05683d3096a082c275811d0392070c3758e13089211f46438b3f152e0e845b7447d826a043408580ad190e1bac419809718fd04d6643810b021a11f409a897b245a2d847288b62826b19bc187813516c61b34305413596e6260409a466f849648c45688b610dde20fc3f9872516c5128e4bc8e3288fb042c0568c870dd6082c299811d07a6070c0e48e13096a13ac04b844923f22c9c51a43a185ee2b72086c10b015a321c0868d991a7e09ac9168c4712710c3e31b8b6e821b463c412410b990e02b44ee810b18fe321c5b4811d015a321c4ee810b167e161c38686c90dde450441e823906720c74239838b1659042e1358c4718ca128a056cc871b1202b428e8ca71926343c484811f0cdd02b6643873f13f6321c6c4873f015a1bac51a86f30c6a18dc916883f16de2d8412587f308fa0ce4633810b0d760c3c4148b65264235d443b40ad8e7e362464386eb16822ddc0568dc912f61934125856d1b4a2dec5bc83a102193726593811d1d612d063798c871b9225e24c0cb41070626026e4c83f0fe61cfc6c48c870dd62c9c326824b1b920dec596810b1aea2cc26e4cc87167d1cfe39f8d89190e34fc6dad22d12711cfe6c48c870e7e366669f897a8e7f321c08f873f164d362664389dd194e324c8c7811f16c61b346878d83086212d41e68e9d16d1343e9048b6693f72d842628b6692f737444bd497992f22cfa4eec9fb190e277449c49fb990e2cfc1bd8b2a93bb18e45b449b193ba149429489fa8cdf0e344d8866e975332ec2928cde9703022c0438e24959b131c085460b89762ea430548c9898a22f2392c4bb0c1511f6083812102221c9423e410b9c62042c08383cd1b1121b62948d0e8f9717bc6cc417189aa082c299811d10da070c023817120d213542a387ca8f7331c404b45498496135408e88c90a9249a475886050f721af45c04a939526131443dcacd06f621ea6bac24b023a0ce435b8eb10c9a14bc39080970e6d0f4e105811d10da070c6da83d3251125a61c183811bb612ec4b44d3f824a1cfa0e5c70d0395232612b811d18e21ee2224c09704964c946be8099089215242bc86b10646372430280c71aea421a305c24b119245c2251c53109c2049471d820b0c1607240e18153008e430a061c9b101860f7c25149099c5e24224fccd410a4627e2643c38f190d2fa65e384c117d132c665a84bf19612f3668084c1191521d65e688749a1f14844d34bb58496388c8a1833307aa0f7425348c99e2e0f3408388c9264120ce324873109d617e42b688ab176a404c1898de91e7220cc30e4bb58c921cc427585f91156404c7be8ad5147245fc98087748e4b0f3439248c98d7635f239fc73f1c46092c5da8d7d13620f7c253456d9c4634fa224c7090a66025c326824b1afa1c8404c873d0a92472435e856d07824b7a1e9c11d0a66082c0e484eb1191054e0a983d304861122464c1711d62011a412c5330416047c2708825038606246da83df24262322566cd0f15993ac6711824b264a35f435d832309264c822aacf171865100e22f85550805095e384852b04ad06a615c81a89d43129c1994e9f848e49a26d2c5ef1b490ae615c8e3b07ae08ca727c2c71c9e0b2254cc25915313a6e1eb84a69d1b17e404b41a99dd204ac0d482b8861f192c05b830f1d173d8c16143a19e920e82744c37b07022aba743cac51d0b0df45d84e6d9ec60ce22a4ce230c9a16f435d85489bb70e0c1c089668a9349442a445cb9d62172a3afce23264a1d7a623cc4712fd25e61c1837b12f137461c1838112bd35b631d92c698ef37444e24bb59d221c9499086bb207d07ee11281fa8ea70c343a9410d8c6e0432111c63704450e361c687ff9c761ffa5d1c5ef1e052e862fc8d6c959317bc63b40259c760092410ce2f1041061e2fd81868123020404841f38d8207ca563c05d23f92ac62f68dda93a70b8473641fb803a07ea39fce230e7d1c967118724846708cc093499b974618f431b8ba09307260c26284bf13a501064cd837f0081266e4c7837d12cd225e44b838506fa266a4b9c37f12bd225e55e837f12e51bee37d889717692a4e5498ac706fa2eca549c38106f62ac24bdc97b070a2a4a4d2cac9070a26925dac6fb17690e3671d838c95a72b1c1c289a2935f3a145698385135d3a161c0838312e5398e7318bb106fe2682737c38f1659398e1c1837b1319395e3258da69c9b1b8c35d85e891d322ec21b80c91b3e23a21f4c05707d1120635f87990902391271fcb4b113b190497f460d87a62272239c6c10b0e375c239860c98d331a468c87e914052776688852713b938d6649838f21ed38a628f852713dd387670e85290a42261270ecb750a46260270dc653181d384663f838f192137ee4e6852319a90f6e8e08cde87a70f6c1e9811307524bc25e8cbd112a60e145054df79bee265c1c28ab89bef0df41bf896e9be737cc4cb838317752afe7c986be933b2afc4ce837d12e92afe1bf8385157d37ce1bd837f13553176329903a916722cc52e47ff825602cc7bd824f18b90c6e15e831a88b7116c2a287fe973b310c4e44b818a8e38125bbcb9d17022dda5cec4c5097e2dca5bdcb9d098a2dea0e5c62f039637ae2918cb29b97372c4ab4dd18a3e271a6e5c52314bd) (ReplayFast.packedGroup 6 0x240738de1074a0c2c30343a584960f9a185c0e7074a0804185815f16a62b7c30083e78fde4402185c61b23264b2435d830b0fde440475786008617191c12587db0a2a1804046867106150efe1b3872f07690eee077836500121c1c6f083bb1b26181c30287c7048e092c0a7831687770d946c989b8868316643238f7907760f1c27b427986ce4b84735425f9ade0d0202fc05f1dce3b4413b904880bf41bc13c903c8013017c1b2800912b60d94399883280230d9419982d90d62097c008400980be00241df82d986ca1ccc19a86b104be0b621dfc36500120f9c109815f0402215449b400986ca017c3998009059b20cc4ad400986ca002416682f19c960efa166c365059a0bc419d4175a34605d2166c05f059a0bfe1b28e64859b00241b2805f0e660b3416cd1a31c960ec4278820102e90b3602f83650e664a0c02f830d05b21d4c004836507ce085c0af88df05fe0d341668b5f152a25f45ab8b5516ba0e1442543e7a45e017a1a0ca5914ae44ec52d42eba5060d3216cc05f061a01540ed83650e9d076e2db83e680130d9402f873300120cec068cbbd0dbd002602f83651cca392c00489b1104a017c2fb8365061a03448c988970ed6364c0f7874f192a287465082eb1ca9034602f830d1c9600244d888250bee0d94399810700aa0f9c0688c951912328417586a881a31ccc5de8d6e8013017c1b28733068200241d7400f9dae102c8404009896a461c358919300aa0d9439991a1157e08e42fb85f105da0c343ba92a707ce11dc0a388b7178235bc007879b096a35bc21f8f3b1f6a3b4c83882d901a212640ed8008868308e402f85f706ca1ccc1a091a1230e2afc358919300aa20a418b83e7028e0ebc1768d6f059a003a414c36515f50d061b282f100010cfe7e5834120ed003e54a8b59001e2ca2178c05f0e662ef202fc36500be256c4ec805e82e70d9441440c5a56a34f469284b9195d02c60628ed680bf0bc402f833f1c9626c440d80b105e2225c6bc8107236628d45038d3d1a4a115c47940b185e202c456e881b133502c656e833f00be0d94303860501620c5c100817302eb38b40ba417395ba0cfc30385b705e226c40838d6f192a322489d8cae81630d940b980b107590cfe178839f0dd60cfa02fc36515ba2b7c5a08e4b13ca181c02f49e5a50e0c8c35886b706ca27948a14b4195ba2b7c12586071c96260256fc3650dbe457c5a9824b0c0126e64dc84f095bb18443ca43e7a51e0f9a22dc37f08b52b361b290e2957f4b241d749e58c9a2792196c107065a2afa4fdc0410c1d27966d7805310ee4b2c41180b71d1527761ba87df00bd27661ba932701dd004610b815f002124de10b8010862f1dd41d640b18c0a1b941278365048e16bc0bc832f11be16dc12589371ade0b8418b80b1116203544ddc7e1223526e639a83b0936f085c27889a391be266e1b290e89303237c88e41738c36051c0b94979856a48d24adc33b0092056c03d894381ca03ba3bac17700e21dd249bc32110df1b941a748298e5e20a4419d3271c3d0316062908083f3035c0fc48298dbe058c19d4615a24a429c30a91188fe334e42a28d468e9f43448dc8eee8e7f044c19a47258cbe1fc2178ce4b05e119461428b0685e30d94178856f89e20efe46f90de85e30d943978611230e1b7c5a986b1047208fc19a872505e2356c8758e791dee328c31b83bf05fe327c4dd8e831c36327430b824b070a2b7a1dfc40b21b10bc61b2872f0c221b7c8c386b1066a041c5a9823f22be0efc31b865105fe15bc8758e790c02092c178929105da1a0c4178d6d0c2e26e411e89b68ca3437c26184bd19fa194487243bf86ca2d4c1df8c8b195621bc87543bf86ca437c26184bd1a010cfe61e873f0e9e0efc19f88328e9f06841df833f1a4a34f425b8828867f06848c48e4b067e357469d84b71a450cfe92685fb2312068419f863d126e354a19fc4b50dbe08e492685fb06ca1f44397833f1ab23a0c6a9433f86ca12d40d089b1230e1b7c11c924d0bf61f448c489370d860cfc307874f0ae124de68b84b71a6d20ce6368832877f0efc67a48f38342349429487f490672eb460e43bf86ca493427787d10bf6392c1b2872f23420efc3cb9075034226c41b2872f0e021ac419a8e71234246241d881ef028e3f241a0833f170a2e6c4cd8e548e7f30f40d0873f104a349449b88299c96357a412c1a12312392c40dc81b192a322425b8ca09037206c64c84b91a61206e4798d108e7f1cfc67a47959c9613c239fc3650c22437a392c15b1c3d1aa622b836d0fe918461b280010e5e2ef22d2c6c50c221aa41e785a50d4a361a2e5c7950ca2172a337d0330ddd182e6608523138514ee5ec853b17b916a66f589c08a93312425d8c5083ff07fc9a444ad92ca148c57544a397b6148c4c6447d986a148c4d044499346148c62244039036341c29189d8874333ec29489e4861f38bc44485231285070e22f8403078212b20b8c523138d04d64ad852314f904366df83ed0b9103fe3868f9d20b6108407f40ad815a321c5b6410b847216a2056c1c3190e02b409a810d02161bac0b88c7e8387321c0e1830f07421b2425143a1815a04d408586eb02e315240b841c3815a04340858c870dd61ee463f86eb015a042c3dc8c87038625ec6da41c3990e02b40858649021a15b412b86c90496)) (q (ReplayFast.packedGroup 6 0x22c14c87e300651bc608c812d00661e64378430b8616044a10ec895043918365e684bb098e325a257c6eb095e183425d89a48d431a841d8482588a228523edc4ff2252116467d440188022e0c71947d793ae12ec2628bfa8fab1b2c3678b788f37014c3484795977214945d9479196664be23bac64115d91dae3c58288893719045624237893608dc56b4753995e196c65646078d8624f211bc49b0c0d00462c9823700210f166e28657184d0aa621e854f078a0aa4625467b806219ea07cc0f9247622e239fc12d08e90b565a58e3f1c220b520f5c5a103d51bc60968b0a8db30f7c74d4197990e065a0f5c29903d6022c1d24691a5a2027c05a91ae8ca3349432d8d208c4334943288bf68ba71c248a744998932174c6b141eb847e0a643128621017a07aa33dc59f075519567448e868c33007c018808d1ee20354920429b8c4e0a6a306c9690702181e1c189768bcf4d7c26385e4880f447420390fc8bcb32dc3208ae687270e4c63d4407880e44221e5c4330795178e7088c4b0a9e28c42b786c91b71174e31e8cf68b674b4c161444990da112216acc4b0eaa394c16a456f9896131c2a7d1cd071639ba278c90f114d139e32c864509c60692245c4e709161c7438044af9bb62b4a1cbc4fd072e1c7c822843689370e141c089b2893318f4675447587521832217c2990cce4bd21e2cb63071e30ca1ddc527199d0ec63618eb68757190c7b083988683138c7b083c4863700bc296843309350c2e21988ba85ff247c495894b096e24fa171cde106810a8e14a818a8427234c1d6420d884600fa0f5c59f074a459c33d406f8f3224142f2400985464192002c0050c7e18f4577400599d2190457a400186ca00044ec895b0003001440e8000800b00041b2806f15f600141258ee0800b00248c481a10c0e0012093c1270486092464d406f800208241b283ad116e00041b281eb0466007c08e8ee102de0c6c03741eb83d600041b283ba83d707ac90d800083d7000493081eb065e1dac96486bb00020c2c30386011d5e1fbc1068d9283d74554000ce4b06ca086c00041d98faa0efa0e7c1eb26aa267a0afc5b70c0500060008c6d001100060049189000100ee17f84b2800b0f841854001800207641d54001800207641b28005066a07541b2833b066a002495392c90c0e16dc1258e4d0fde02d410988570e9e390c4da40058002076400481cf0b22001402a832f048e092c70583b4800b0d9419981d5000200241b281d90dc6073c19986bd000a0484191859101ee17a40af83b10b66138c171829f204200ec77742e385c648340d987d6876347ac89341cf83b2181c566400186ca00040ec81cf07570d9430290e2839f07641b28009022204841d8832f116e1b8c1f686f1076a0eac11281ce87630ccc35e80090dc60eb40afc15f028e12ba17fc14d09510766399800903b21b9c6ff41d9885e0bfc39983650762068400484750a9e076223ac475066a1af4358929488eb051c0af84b088cf0fb42f4442f86ca22dc5e041d98a6e39245d387cf07c21a440ec44259afa092c35d8fae87cf391419c400585c20012184c54d0a960c221e3c9c9139a25944e8929312fd034e0698ea8877f1c1c2cc83b58c32119c01940c3890e030a004c009023a0d941da800906760dd41ddc20907590ed60048e15076a00243ee8944876b0ed40044317862e0f8497287b502560ff43c8848a876b0d9410486d8862f14d41f042f1841249d2004c1a100110b6633385e30ee50b3633382dc854b0e1449c40d381a609d469742618d7a11840898338840308b41389100837737f41d74179894e1cfa0bac72f054905ce2a8817881a3179c86f40118cb2138c3e340098022002439983650599002600883650012256c0b9836513b9002600881730012181c32280d11af247240ad894310a10346008817306ca20cc39a856e80230344399836502ea06ec00883b0837703440ba82d9022204841b280090c860984109820115f606ec2ef802925aa0942130d22f01a106ee1d2808b08ee0a640dd417586ca002406887331b2a190c0ba83bd250e35e435d83250646048445b855f04c2084c10b82010bbe0e64219853684c31ccc321889b076a1a340d983a482eb09841b28733245e084c10092b302ea015408883af06ca190c186868d074a022c113847708ea157c217885e84c30d943218261250e35e436f86bb0646057c1df889b0d1a06cc28a426186ca1ccc321922f04260804178815f0e021ab4734826085e3190c30d9193116e1aec130c5df0a2a378418140e788ee0e92068c0d106ca0bc43ca80d181ce35e439780d08077035c839904d04c2195401d418ba62614520bcc7e121cd0436173829481cf0434073825f136d04361b283bb01ce097c08687df134504361dd80e704be00246f083c71bc205e402a8d7f021a0c5c0d182510b42062c1f3884f26260e921f3caab130104366f080550c8e090c182810d06830e948a693130b3e459a086c055065e1c1c7bc8341021a14fc3e743c78b2619146c587c68777039c12f84f10e6a49d21d2c515084a023414c430b83b21f3a12fc3672122457a073c36507760c2c95986070b6e093c125824700124b5430280e70402085c2af817511be041c19783a50a261be47af825e874b1c1c3e39101078e174a185c3bb01ce0d9c39783ae81cf) (q (ReplayFast.packedGroup 6 0xf5a01dc1a51c4600ec99086bb0b2a165c4ee83388077069401d81dd80020d945da403b834a3d2c056877d0b2607742f78d3f0dd6139c25981a51f5e077469f86eb079a02b410085470d7a1ac499e853900760aa22a3c7070222015c7d78e23268e277427187990bae217a259c1a51f5e07742f78d3f0dd624c425984e78ade28c2259c931034a3ebc0568201067635f435886bd03ba34fc1e686eb267a0aa429c84b3095107760d28faf0c9a388c375860513720f741ea835b0e7a16cc4ee82910159069637581dd103a04747708365116e0ce405689d70a8e1af435b86b1064a19643be8645092615ec27381a50c0a014c3b3852f06aa19c43c447678e42072410587368af742c404b45478d7616542cb818483bb3d2c0ee450d8e623f8a279c9ad135e088c3b342839d2215e20eec8b70dd60046008828303b913463208a96890f190450842cd834232320eec197059a000424381dd09572abc1c2898c890f1004945883f10261b242438e3309560e546238c7f19261cd42bd44ab8946470c55784650a8e1cd4268857b0f6e38146e244878c822412166cbd1059a068463e440197be0e361ca8b68859b4a2c41f8a631d262842141c011032e0a0c1c682cd03ba24e41ca8c7e859b000420082cd23650e3636486ef108a1c4c41f8011032e0a0c255838d0d82100420784870c2e067c44b8a9912a912ae00089a3250d121e0008f5f25ae1344255440f904e2aba200c0010cb20f541ee84a7250d0e3663e8bd1000224e445c82cd93324a1a141c125090e352211ac643059900460088efe836706cc9a64011850613cc2f28d790022041c20086c90d6208d41c6840f0a1917967258f5e8a1b4a2c41f86c11272010489d8bd907db109c4e1423580021b2411a850d0a3a3d7c64688f707d91436945883f102624e40208df717a2255489d87b715d108d638682350bc913ce20082831c7e21cc70889388507100400886bd034204946f18282881f18d41668004850721cc71f828312711006008832506461aec200840f00020d944d18493133219642e091b309e61c6c6d5440f802210040568659079a0aa2200c971034202b21f6c6ef108a1c4c1f68e331b8a31f463f8b13184d0fb60cf8bd112aa2c4c4ce4393872a2a5a141cc93072a470a008cd33002108d689d895a802300449438c4a8023358419c8283250e04841f68e11250e02b408381210022100411a85f305b108d636482350bca0e4c4b4440190e60f1e0028938846b21cc49c40118e0e1964322877d23c2080491084810022138c2eb927904690e367ca8e33078e2f421aad10110be0a54065878885ab0e345574283a50e0ce4374828308020d5443982d486ab4a1c1aa43f1a0ce410413a8ede8757371463e8c27044637021aac93d0dd20a0c19c84010e12164c32c86bf09020ccc9a786590efa103c322859302ba0d541f88859006e0eaa200c709025a224414c88568757143450a4283a50e0a0c19c86e91ac21004090893d0e0e0a641d54401800a21cc0e5840118950a0e94382828d2317e490f428386721ba4092893d0e0e0a0a1d5c6bf08de0b047b883aa8573288415c8b00843f1e8496880510d21073610f81cc850719142c9828293cb283431d8a4e83b3191c0ec43c98e3a0f224f1d2d5077219623cfc6490bf222aa1f4c79907d104063cf81008967056425944cf899e35c2139c28b1daa09cc77149b78b3217a210fc21f18ea087c4db49dd8222048401949d98c7e0abe17a82ae91e718fc47946658cca478a3d0c7830f41063e297818f2095275e1918e9e88ff149457340b3813e37d402880b2871b18fc5f242b9871a0ae401287ff065611fa3eac7d5146926e65da860500d11f563ea8e3287d30fa4828833892e72f947af9337139d067e0cf837d12e526de17a8ad6936b096460349b38c7a30e23e9c2f30fa526c64e8852319b126962f79214934717bc0ea43c7878e0e141bf8aae933f1be4195805e933708ec1d8498b861a192c000824b1bde17e454d88770b8526061378797249d104e2098ce2928b25145be49779e16346a4a2c94517111f3631e8b6e8b9718f45f24179a07e0ccc121817889e73d7c000840515a235e408385cb09e61f324b8d2d50db2196233acec11a21172e6828ad10b96041407e87d70c7e0afa2e5c6c11a0a1bb441f884510821fcc38986751c0e27ec4ce8955112e38c478b85ca8ceb480c71886748f9b1b044b887d713061f3437749718dda21143898e33133a01044aa889726ae172e2c585ca92d31bb441f87f31e2e256e57486411989243e123894282631914137820102610d5649e8c4b0efa1814100831515a21bbc420895b06aa243c4c1495b9ebe21cc0c188b91c0d251625b8b9e917322e4533418383062a2453d84b714e5250e2bc8970927b02b46254413896e33321aac65906aa104c02f490f8d823d7c4c58105121e2c3a49bc3f51605243e31f8905952e0e5455740e7a672039a479c2f51a0521464288af6917738a44fc48b98c7e28423cdd2d10f36491a141c2830b81229e942860e90db0f2c01943e58d72167c1f2848e90af23a47b888ba90ab0a442d948518c7e33da2f3c0f7006514ee29d8bda8b5316a43658dc48b53381c31785a887af0f5c08942838f320a0a1e5c1e107950e4e2f383929067278c2ad474b806610cc3a547e3874a) (ReplayFast.packedGroup 6 0x19242fc9039026e30ac48b429b85de189414d8eca8f9b18fc32b87cc8fbf17ec1b147cd9c1249723d5c5410ac236c46f647498cae20b2394c225144d12ae11284aa8db308fc56090c48daf2bec8d446b58c86177c34a45e18dca1dcc28985e08ceb1ad4336c24301a918e6370872b0e02053405746318c22467a313cd870d4a1ec230ac8c31ca9095631e825486a71cac2fe86fe82530ca41a94117886204a408b829910d916ce361863d0b65169631e85a48bbb222c81d45b38dae195c2a0923c88ff11fc576459d999a0fd467845078d8636ca1ddca45196105c663b81710775131e28384bb098e2962130c70704c114ee384863086470a4419145198aa2185220ac7070829138e04c85b289671c1c32380fb073912ae15b8dfd0d3512a638380fb1eed121e477834e85871c24161413fa4ee13dc338813e87cb192c1f28d950d1603841cc8e7d00d5112e06380c90cf90f6e10e890087971af401f4325904a0e62185ccff0ce90af6008830b057a033a191c52f177e037215ec11d04120bc498b82bd01dd0c2e2d180cf002204741b2820905e220ec38e8b368577305c1be8b22854b080c34d41bd8c82266a0d3cc730db23a3a085c3cd021504d609a852722e9033e0cb81a7040a08e4067870f064e1b0c364928b228220fc2c384b2834f06843618327019e4a2c41f82a5040a08e438786c9228206f4388901506463de440985ab079a200435285830492090c1b2855f07960c942138bd720c62f6c3a481a70b3906f6388870f138e109c5ee40cf840a0a941218239064e06f4350851d02e23d7c48483db26b21b240678dd9079a0c2c1dd8324837b0a942d18639037a299433b86c916da12a437788ff108a09642c287130b9a193c5f941bd80020a9415d844b03790aee2d182050f2e18f415286eb05760d9457d8cef0bfe39cc3e642bb8b460a944148baa854b081411c832705760a94439889d1c6a1a8215dc2050472168c7ca83db05761a821edc205047224ec1ed42a5834208142d182a5064e08e42438f5f0d4212ac1be837f12c9121e00080050e6617cc45142a583420c9c152928b11a220fa152c957191e284424382a4899b15044f0430b861610c2254c0010be64cd2225c667263d106e3368f28864f392c0cb432592fe0e544c643239396109c5f042bb840a08e436482bb22820e142c38af281bf0bb406f404f809e393a18dd1f50de50b0e22f832710410aee36489cd12ae414c4b242059e960812130c5990b910816008819683872b9c2948964837f117c18d41b78a5a070a052c64501490656398885682e3147c0b84187830e065203ac6bd00e9043e31e8e8281bb216c15d40a58196043a008d155014a02ac06e8677251620fc00886c103420d946bc92870646392c0db932d05da06fc92c84b2837f3d7c36081be836f013c6d740a591d24554052864f1c96004406e83bd0d9206840de81b705da340c5f28973072a2dea0dbcd7906ca4c2c3d583ac814b455437580ab0022037410280e1077a14640708647000235e494381b70222048435886bb014a138c2f485ff082e058c20d42058022038432380dd077a02ac375930b058608b40dbc001036e4a1a0dfc9cf084e2f920dec7cd0c7a0e545f241b789061ac435d8325073217742f485ff0835037e1b287de81bb004406e8bf3037e1ca417380350f5639b206ec0111c5606fc394830d0e66192c00083bd0e0e0a3c148820501ba1b6c381826109521a6c3278777006a1eac24684cd0a760e545b2853d16cd037618687330c961a6c0df8729051e08149ac864f0cd2189c3bb8539006a037c3d580dd06721af40de81b6840b2fcc3348035040a112a0e0c30d038123a61de80ab08011a863508e3280230ef400848d1902623444808af10fce2f82468c7b71209042603c8108915f121c53141ed82b207b242dc089011a13d2008c8b70dd635e408e801090af14ac95c42419eae090443b431997d212ec18c48558e1238bc22f85c88fcb050c1a8428b851612ec6d0411b823622ba3d0c63f15891b6632790be89670f6c4e6842717c5013e02784b28d8f39ec46846b78d8e2b12349c5930c8a13dc507910085171a4c31b8cc884e70a2c1398ecc8d27368425d8cca8cb34b8c63e45e38c6e49622ebcae11b06365c1e088e88b6714d400d812925a115be975921709f9151e1af87de84cf088c4aa418b84ce062a1ebc3d716dd141e52b84c114d512a6399830d037e3d5c1d94481842e21621ebc63f152d0aa62f79232842b18fc5764203840608542ef41e58e62213c42d41a582761ba2055c1a503ba00ec40e81968077079419081a51c461aec99086d90076266400083cd0156041c37585e2815706940f286b70076388c4cc86bb1f5e4c8436c8321000202b424091770dd60f3435e86b106760f5c29b8507015612a415440ab82b202aa283c5390a0e151a240c64d0d161a4c42f8d8d05910f5e0d2803b03ca0c8471189990d764c8400080ad0db21af4358934107ae1204254853923b2151e3bb864f10bd12061e6842f8dd60aa21ebc3cd0dd6135415441e5834a00ec19c856f0666151c0d2803b06720ccc71186eb0e0e164c32c934f07ae12040f2805722e61abc42f8f4b02960594327842f25da12c22b7c001037e37bc3f2454786b602b2259c5b30fca02dc14e43d78cb2015c3268e2310aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc40ae81db050e46843e7428789a2076c0ae83e483b7076c143835309a21cc42bb871f0d3e17f424083af86b6312a1a9c4d10e6215dc38f857f09620d4c2408333066a051c398869f09520d34398869f0bfa312a1a9c73109621344358832106a60ebc62542878d1a107a0edc4d10afe056c0ed816723460cd410b86b10a2e312a0aec731050e15fc202815d07c2076e993815b02ce0cea0aec40509a21cc42bb871f0afe076c271815d0a7d138e07192f702ce449a0aec5f702ba1014000842a82bb0ccc0ae833883b7101439882870afe4c9c125824f03b614fa268c731050e15fc10284d1080a4c9c1f0853f0826093c20281db83b635ba268c4d109020002268c7310aee14cc2bf84d10e3e1a7c2718507058a0814254851d10e614242858f951271142e36085f925162b64470450986b6080c16989228a0f08142bf808b044e080c79744e38a66033c3e7879f1695134634684b10f9e12ce1ad90e289631a342bf841f02ce438a1f0c40507c235ba254c5d905d237c224bc5411d2a40ea028c0510af5123e00980cb247d122e01581d50769121692b910085070494141848a88c71cb489844538c7e497221dc14d0df110de36e8600883b1b7441d4413849602aa1f3c001185a0e2c5e943e5800206921efc00118520e2c5e743c98472004216ecbc905b90c4e1ae85990e0e1b948d180e109661d8c02a85e68607478c11c8f4a85bb000461142838d7a464a131cecf20b106de58e82f315010696617838b17a9019604686491c06019421d84350ff61df406580b90192113c34986b50d320ad4399831280cb069434c86491c06188c2de8065011a24a2032c1a500ca065a0d2c6491c0606dc6f08709034a142c3449101086e1c84399824b147106de324808d1062170c0db83df050506de32488310c461a543998e030efa10dc2cb86bb0b860694288829b04c60f9c3be80b90b860f7424288771c9e28e20d2c649036e16f40d281b78c92380c35c859324760f241cb41a5836e1a3c3248e03089e10dc4518eab1b161c2434485092332016404682dd005a1a8c4cc81a505bf277467c41a581e60cd41a5836903490b7604683b8836f192470191991bc2023434a82dd22021c7439980cb017211340db84fd1b1611b43ac831285bb10dc2c98452853719243988695089e188c8cc850d0f110a56324850c8503104c65f42358bf2192411685c110a61a6a116c3750d3500d6162803482f705ec40e81b0831314d46c1929f0312118c3cd420b8d161a1a0d8c2bd015905ee0bd84a903621664372870726b506c637285991246199c22f82350b321c1c07084e3111905ee16c85a30b323ddc3338773045a17cc0bd89230a6a04ac6ca81b102d626dc98b86af1d5a123a0d8c12b0a6a06a4774824907c905ee29a85e90d5e217424487b5092d019e28385f908ee0164025806682a33bb477984fb1d7d01460a88239050206c423b80510be617f416e9267052a14bc86e878326b205ec40e8b4b18961b2414d8a9305be082c3e2837885bf1b24353820b22820c7c268429b98960a6c10586a7063e134479f429b8de620fc10587c305360de214ad2670c8606c423b80550036089c14a8de1043e0b9c38e869a85bb31c40a84051836211dc02880550096378428983f70e664c5c16e816b1eca4bf41a142dd836211dc0258059083a054214dc395164d082e1058bb11c7e0a6c408901512010a6e14d8ab9202a2aea14dc3811a26300a105cbc3071e2cf20d8c1510bf2089c6f0829b0d31054693382df036205443338d6482a306c404b81510416499c32181b108ee0164025805500a243746f085130d360c0c98b881d0f9e0b7493f84b1096a38fc3c88b4b0a9e14941e786550c4d12c6273899f06850b760b58d6e82a306c404b847700a201640d8820b24ce025c23b80550096190c16f860311fa0b742cc8f772246000421a8a3914a21c7498b815102d612c42488d6f11be26ea16ec4770c06015419a86b105b9082e0d880970a66082a283c73107ed082e23b820b166d12863ba8cda85bf089c48e84a10cd60b7c34c44a1844e24741fb871d0362025c23b8b370e66022c8bf86990cd2154a1fbc227052a3784933866b0c861a5a0d8c3f700021cac1139153052a499c33581b087ef02dc6ef43998c7a229a110c299073102a622b8506814b1f1c0528dde808b115c36885250a8212dc81d85dd0ffa218443188670fe61d8439188850942158c02280a907ee0882461c23b1459069e41f883d100244d40d3418b9c02062c513475b80021d6c52042c1892a4092115c2c104551eb67b88435088210da138c7ad04e21a6a45ec0f108790a36146932a913b01740318eea911704944864889926a249c4a7913b061f2224294830f124d11768d186e706421174752812d235a127242bd1a300aa091c24e82fa907717b437f42f785ee0bcc59042f794360bdc545482d94a60e2c51f47e58496205a31cc639234513360f888bc82530f741ea8129092503c60788feb01e238347ba449d8b2a050a1b0c53d099908c62fd836082871b9c24e87e5006504a60a18129046209b2162c2c512c1209625f90d482531b9c09447a18f4230fa410cf7d1472156a312cac904d217bc20b8f010432124a0fdc64913a607d40fd826c8683164c3248c671d4e1704017834085df1c1c32292cc826f) (ReplayFast.packedGroup 6 0x57434a40b58c9217dc06885bb00421cc47d980d3016a19e43a6815c81a7004c2278f7e81a317dc39886b30d5a1bf405ac57323dd014e02988f90bee1cc402bc6ad04b9014e05582171e96312a023c5f9000100ee05e80bf0cf90086010824f00761cc496a86490d36080c116803b0f3e1cc47238593004221ac055801d0c92289c67885c1009a16f474681b300a6015c00f801b25aa03a402381e91b8e14ac0cc404781a60a5c789402180761e7c3988e47045a164c383829501a2011c03d8235016a038c078802108821872010c5f70f7205746e3816d02c6055c2958e3d0042476c700834d117903c6068803b0f3e0a5403d87310bee1ee42c982350e0e011c1168a5125aa066c05585b70002091c220861d02ba05b40b1855f234619ec078843c833700ec3cf80d1052a01ec07187310cba0d0412385b70bee1ee42c982350e0e011c1168a5125aa06e44e880f181c61cc4154802f022210d4078852b033615f2154c0e3016a21b40c9861d01e2058c0ae40d180761e7c06882418002307c1c58bc484332b0c1c58aac83db02ac64040d1852a17dc01d87311c8e08b42c9864901a24d04298857303da02ac6338cf1144e0ecc10c8273105908661fa8c55071630020f6c7310076192406893410d360a542b985690a5614cc2c98a5125aa16dc12580a301d2177c0dc8435005e1d3c0cc81ec812303c404887ae8367257410c827281a31cc46ca82950bee00ec3cf87311c8e08b42c98a510e0e19242958531055206cc880885f1c02464421a832506421eb4120834b01a10c9637484e70686267c30c424186b60d320d9c5310a5614cc01d879f045a35bc99d824103650aa601d82a58f3e000214ac03b03cb192445541b387c62a6c33d403ba5aa1c1c3248bf9052a17dc2fc800103ca007400d801f0076278c02b81b3085635f20f2c2950d1a44042fc80010c921c1c15285930e6237842e083c107c614c48bb84e103c90a5615285930c9216ec060829526750a962c9864909ee217c3468de10ef908b62c98649064a092c0dc822d0bf203046bd8195267508b6192824b0372192439885930e0e4b5417d82c700020a6c2db87f909aa0a9411693270afe193c29c8c4b09ce0e9a152c707064a164c96a82fb00020d0c16386490e0e2fe4192824b1f6e164c96a82fb0e620aa439481b900020a6c2db82470366135452887f907ba0cc42208435005e066415284e707210a9639882a487bb139c37c43259e96164c8588001058e0b7e0558c4a858f17dc26942a98e32391a001d001204e426485780031ea90a5e6788a7b07ea296a113c227052e481c47842a1896e1b143c6426f8d86459431587b104721c5c23d423f89ba054c096873f0062090c75041a788b2069a117c25920e508664f583f5137d0736365866f0b9906f63958e0e82c317cc20f413b85f218f472987a7112a09ea094c98120e5029e258827880f316140de40779cbe012e8b4804b015601e403b808b010e029c32682c6814f021c0458e0b054222b203bc04b00ee029c1ee83d502c21cf2053c04b00ee05844674077a2d2012c0558077159233c483980790efa08fc16f40778096136403b862503aa0cca03bc04b00ee029c117812904dd029e2df82a90b2e1274137407980961a4485883dd08221aec8ee8079125a15e203cc04b0d22104485891dd0c9202ac8b4808b010e0b1c4568155145d012e00380a700f20f5402583b8814f0d5c45b407989b2105a025d169000e2b240e685b10b7201e4234804b082204ec3dd87870d62029c192823f000e1032053c13b005e009c016844d0f124c24053404b8096104410c802f004e00b467880ad02761eec3c3832526121ac42268789014f27740534219804e00b410c446980960f461b283d0881b422c89085c722110b7e88690f080f300bc013802d00962fb40e6841108d200bc013802d22d204ec03c8f830f761e1c49e82df03d307a498485df10bd07360e6804b07a300bc013802d0abd073626c87fb08d2001c564916902c204ec7c1878723ba1ac48cc8d7d06ca0c5405681cd0db10e461c8843c84b7017420680d723f60f4207fc5f101fd011e241825b008d066e287819b005e448a1fdc0db0f790f6e1f5837510610f4601e83fa85cb0b941e843238d8618f430942078f3e025a07fc72b1cb1008e191802315c603fc45982f5040e1bac38685110d0a2112011c2070dd6411c38480ff0a3a1ccc01188110a2220fc4098d95116648745d44207840e38547af41278e1a48a208ac3671ad2000207fc32308fe0f6c653851d208e1c247af81150e5e45dc408913f15c636a45d4870d1c2e1b5432988b306ce00040938e1b1ad211ac8e5890110ca03fa1edc51d208e1c2408a872f22ee204489f83db15c504561038509208e3d7c28e870d1c2e104c1de91a70c36204411c8243022a405429d89008a130af42098810864714241914511a516081a284c81d1ebd141e37092dc87b71b8428e8e171ebe1d8c190835d0a0e08e41ed45078dc21d8c929832100aa19d2191cca7072a0e3c3ca40998c8e0b243d28099064500ee1dc803a89c71b841ae86ff1cfe46820ebc1d103ae3f9a268c24b1f5d12c62fd8000890314d4095877087cb17e434987fa87c3092c2d6436b80021d7c4c5435391de186c1ac83bd12f2084a143c36b0fa1076e06b87ae82bb)) (q (ReplayFast.packedGroup 6 0xd52010c7ab0e1a1d22007c5ef0ff5002e324850d004200ec025804d0156017c0058dfb001e014c1258047256a038c51a80498716103a023c021009a014c63680ac801f000412589ae8017011c02f800f009a02ac02585eb00760004125887300161c342d4400b804200ec0268001015a002c5868021009a00ec00080ab0496003c02f804710e6142c02486c900f6381c1fa863b15d1011e0058047096a15fa03dc00f0bd62f84038c38b1875017e007805d8bee3a32026c00f0bee17ac024803b001632042ce800118820e3c5868b708093002c0108049087e48fc0344049801e17dc2f5804d19e2012c024803b0016011c02f868d00ba15fc0388085190229a403d8b4301223c1c3a780b103be05640b28277059e096475c87431d6902462f584a918ce0ada03dc5b724420adc1394071801e017c34687310c9200841e1910280bf012477e800f0bee0134534803b1902012c2f587310c921a6c0d980490016017c78390830b6e09d482b405f808e003c2f580210bee0134885800b0afe135467885f7199a151432d8d4e80bb017476280db1dc5017606c80d72031013602f804d00ba003c05585b70016011c32487310cfe3a64883807110561a6c80d84a900f643cc859907d2052021413b82cf03a62a848df8f59053e3eda03dd01b105600f484090b7220640b413b82cf010a074c5634071801e02ac2f580210d1a25e46fe807105b64202038c047205a002c88381d3008e40b4023804d01561f64798805d00be00844bc81e7001601a439d878f0aba07e41cf804d00ba157402f80ab0fb200844bc81e70016003c03481db008e3cc439d878f03f20e0c2bf87311d3216dc024803b04963df4074816523b60242034c82b220d017e055803b0042192439883c3247e032c05c8001228d01360248efc8097002c02385311b8d003e01d8021009613b4007800101a1003e034804b0076013400784e10c921aac3588d6b1b7a008439880b50f16014c3fb869e801f012c27084ed0042135401d8649009a1ab42dd8053015a4a841f783cd096a025c1f082372402003a029c03b0001013602584e10076192402985bb22e6017c02683e3005616f49108d8b0026176a02fc64900a6012c270803b1b1616f46b584d50092011c00986bf065e05bc32485bb22e61cc41f083210d3e01c40a240538076012c359800109c219242c880210e620f8434f8721259e21c2026d2af0b79012e00580470afd012601d800b008e19243988049009616f490f86b30d761ab402688230a624752025c0490076192439883750d3d012601d80210c9217ac02481f706ea1daa024c00b008e15fc0b1816d067500ee005804710b1003e6c393068017003c02f80210bd6112c32487310d36003c025805f0bd60084225800b0bf200ec029804880bf002c00785eb0bf2012c01d80530c921cc40e3805f009305f46788ccd19020fd4885400f801600ec3248731001e012401086490e62032490a8dc2809717dc024800b0076008490886490e62003c009804b08963eca025c5f70c921cc4918916307121b748d5841d1562093489684df068e208a024c0210092002c32487311042012c2f5805f08961a6a02fc1c70d35012e005804910420792024c731008e49d2007c61d0859002e01d800b06120a92005c00f004200ec025873100a60b1c2a6854b0c9248440058dc31d1a4b3c0be80490692017c4d880210e62011c0f48c67240e4b3c16392010a9619246e18e8d046e33c40d98539105a0fc431086d125dd017e2d780d3189501262fc873101ca07dc11a804900f5003e32487310042484401d800b0a96370c2fc876b001e07dc97b807b0b82012626a80490d7647740aa8336801f1cc4324869b0042484401d800b0a9619f41748013058e370c2fc80c1015620b40f6800f0ad2082a007c05f04e6098c007840b0aad03062a58021242200ec00587310c920b1c6e1854d0b5e484400980d31279002e37191630b2248c42f5854d0c921cc4216869f01ca004c54780c11c6e30ac00540c180b216441f18d6b244210e4245404b8a96153401086490e62083c0258d2d0ed5012e163854b0a9a083c10386490e6203344b082e70d3500ee711802124220304163804b000219243988ad5033200ec34d4199805600648b1801312360f8c59280ac809717e40258a8e818302fc05d855a80a7014c32786490e621a6c32780c100023c8a029c64f0c921cc402981990d2a066c0fa82030bd6192413882e108ba07ea101c0530c9e05f47d9819b0e62192434a85eb19e241cc2e390d083eb193c39886490d2a17ac060819b00a605f40cc8fb319e200843a98ccd07ea392429885690ca212e4869419b8c9e014c0be819b1f660eba0f4c531099616020d9c2e103f5066e32780c1000106660109211002505f606080212422004c0be40c18c9217e4060417d8156092c0558021000228e40568f7d016a16bc069c2fb0ab502d639886490d29014e32786490511011e0238021016a014c068c35b1279014e02380d10c9217ac02985b70e62034c2b9856b02ba1a6c0fa8021016a35dc05688d32345011e02380d081e318ec49c40e98e9e2b64403893881c71adc49c40d381a2014c2fc93270e6205f472440d18c921cc406885730e420a6c00940d18c921cc4068856b0e9a1a7c34a808d00261a22068c6490e62) (q (ReplayFast.packedGroup 6 0xe1411c819b127104d60ce83850c820a7c2d186a103d2008c0d0813483d3033c1c286410d42066e3bf8022826b0e1432080cf0d42405447e928b0a4e008c320883f1092204c39c85a70b0604d40d589a90336318a0d5c1ab257504d60118135150e066e86e88548333443c4858938811b022c04680bd017e38820bac779231e05d20c8c64b061a0b1444d4175805a312a0aac0310c8e1684148810e806b192c186803482971ccc36d410f8a2a4c3427b410586ce1cbc38281050bfa0002082ce4b03321b7c11c81550e5e06440878705000217ec0ba919f1302383c082822f14f104160cc86df047205543978191021e1c1400085fb02ea467c4c081050342066c0a5822f14e1066e1178a8483331b7c11c81550e5e06440878705000217ec8cf8b68832306840c881050332392c6704199829632f20c8c1550e5e05d4707919f170e26041178a6682cf185c60741559c961cbc38086b1066a05540b381251969059e0b3872f0e0a00042fe81550e021ac40ba81911a3e36b44ed800f17e1064639787010d62462a0b3c1550e5e05d470781a119f9055639781751c1e331c0ba81050296392c66e414b910a1fcc4048525096e15046cd8562820b1cbc38086b12501040e25b90e681fb2ff41c58c50805b033c5a54025820600b425d8cbb004a081411c802d0d9a363a012c02d0976009465b402d999203f40168167015903f60128cc4805b392c07e4025805a03f4005828b004a104c72584af127100b601680fd8206052c375830b123e237c0c18155015a06c444084130156093c07e83d125c605bc0824155903a3d2c9458983047220fc1c2881301fa478c2098880829700940a5841302060c2c98288808297040c012830b01e203f2081c12503423a5c0564027903a02b2012c025004e031640e87dd015900b625a819a804f009c01686eb039500b60628027004a12d401686cd1bf6375c1e68125020500b6013802d018a161c067870d0efe08e449040c5804e182c013802509761304062852319661e044458c42818b2704403888b173900b64f385231a55009e25a86eb004e00b411480c4805b1c3401685871242047e11c8204805b009c0128001023e131c572887503d2002c3064027804a09ac01380250e12052c6e08c8d0016309c3298155251600b43bb88451b8a1254389858b118105560058c270a3a02b463f8afd033231f2016c5910a3a1b943bb853910b60554016801b065203520b3d28b107e204c1814027896a175c01383a102971c341028dc1047224ea013c4b50bae0094384800b0296059c013801b005e11b40c88c7d1b82194c1d585911cce17243268c7f033302cc0e1419193d214a46804167804a002c25a85d7120e05560aa85ef075505566138dc102aa16441d5414b804a002c25a85d70a3a08146e08c270b6e16c4329814b120e05563ac86590385052e10285b70b7211b40cc81910eee14e417e8dd3089e15fc20f816721e1009601281710046047e25a8228804b008c25a8f11004a008c08f8023142647dc8d886c9079a375c66d411f8a3e132425f82dd1ace3302012c1710046147425a86c7023e124401284c902a9009636483cd1bae008c25a802519b501c63ad83e705ea499202fc25919c901161b487d080433f7c874814b1f3d003e007838b00bd003e0078021008a01c41ca828716d613bc8cf407180420114007838b032e30ec2fa836280430dfc2938021071601c2010c021022a003a038cc39183e26cc36184bd0f19017e007852700e200841038c1f097a017c24b4207822a0082038c00f008a081c92f8070840f003c11a8187072a0e2c5b082311861003e1078207045a01146788235001e32fa11ac37f0a4e150425b82351012158211ac7f31b0a45c431a8c10845b083c1c580011881081e1bf820f0a4e150433f8ceb09321b0c2d981f9072a116c678880916e233641508cbf0586081c640420f8a4e08362a08824801f0114293900d041a05fc84b8dcf1006194c420935d19e2003c67a420d8a82209466c404586fe149c2028657249616cc43088631002210484b935d008a083466c8ceb201a32fa106c4050cae149c1bf85b3249621840228801212e0834107838b18610836106820f830e32146684045872a0112106d25f196d0086010838b0002307a010c0210716000461d4207897a1582010c4bd0041080e71d848083f71c2c21b846283570e0432087450356394a058cfd3016107e636187a283eb090c16441ed8c6e07ae9458653108a1d1c34041e985f2178a010c6d30a8200820f3c6cd0dda403c423419b903a066a0a9c4dd02a507960e883fa81671b3c47940a1816602820edc9090045074e31b8e1a838f1144419406f8b3601ba0d9c707041903e601780f8833714cc1e941998a5615ba0bec709057105be127890e82cb16640f54155897e0b720a2d28b108a1d1c8e2412d86ba18e208cc5eb05b1043678b8cb481d31bbc41f88450e8a1d1c072c76504a64612071c3d51ccd032e065843481a7190c04b859300a2174c1f240d18c360d64066c73301931b5c17540c186ca41ca05cc981045d013e12284250efa013a05ac5ed242902c639585f10c86199c7648dcd0d2d02461b4828280f71924558405f8c9e379a029c119025a243c5d0404d906e0af2025c5932071011e1de82bc801f0f64007403b821a) (ReplayFast.packedGroup 6 0x3f3c73982590eee20f419881cd2586421476d8f8903be0e6c3e086a70b1a163c0318447007203641a280ed00e1060603684b300f60e3c25986c900ae025c005897b03022d6c4c48aa3173213243e941818966002c5b380571f9e212439c88470e46025c0c08a9518de25f20c0c43d017f132429381f10acd01ee1c78a2480db12cc02b8c4a80cb015c259893c80af015c2fb825e80af04b405f80570e5617dc324807b24b60194967836900da1d52032c5f700ca17dc3be8057037103ae1b080ea82e701940dc40bf8bee1cac1f540578e56027402b809d09a102ee05d80bf0ab1027612585f900060dac2fb82de803b2584797801d013a07d2080c1010d3904d60dd82ea825f0d7400185f5215d02be31e8144807f074416881e50c6600fa04dc00306b60082047c32102b2066a044c30d0a8d021e1ac8afa80eb372c9718dfa80e701d412d407180ea479a02dc07500b5016603a8180807f01d43df40218bde438a001c35b06420ccc00180552345000e0388225096612a4001803f0eb6000404386050c0637f41368e0100e6025c12585b50b5e02dc28a81a501364a2c42487390432008402c8ada810f1b941908071000e086c00184b3044a021c2ea86bf075203541908c6d007e000c0008335020e023c1c58088811f30bc6128ae506363082044cbd517962f1c18c831a810f0004043407186ae0c84259803f00e221bc0394071a346000c16e803f024a237c0118c8103ce31e201fc3210dc20d3c0388817000e086c25984a904860c8419a80550fca1b84001800101121c6c38e916f0e561bdc5c086f10c021754189803f01aa03dc24381730aa21f847c3881a81131b8419083510dc204d4380407180e21b841908879069d01c6001800100e2021e46588e680e3000c0008da300e20c5472e82290002368c18a800300e20c8419984b30dc2000c190824f048e16bc06a8ef10aa21f848564059860e196c95d89bd03e23282010c3df00070d6c001874f102e000c190800700b200848d1814902c63fa420380738c06002c30240598642141a010c073102e001c1ab88b106420cd40a48163024a410c86f40039e96000c1ad80af025e0c8402c81e304363a5c0838125029a1f2437086e50c060082001c0af06b60c8404780af06b604bc19080010436021c00187990dc20cd47a58107029a057c010d0d71dea102c01040038002000c057408786421b943cc800386b61f9419083351e9624a40a385b70112022c0438ad5000502be1ad80af0dca1b84190833302be438a114c8570ec507de9398cf0836f173c3928ca8812302440928d9c8037006c1e841b582de093c1e841b1836e317a068c25901a106b69319249159506a62778104833740fc1d44159848609a4148907a8287096407dc369025103d61b2812881a30bd49608e3881930d9c08a812881873ee40ac908e810b18c44064083923604941ec887f018501e61c2807880e707dc03940818a8619843bb407f8c764a7203ac1b100e901f631b861680eb01d4945819a80eb23ac0cd883f00ea01f448a873301a201fc15e835901920ef203fc00123961d04042808311ba0e5445f835900fe25341a9861f213217cc488407f8c36041c1ac8733010201fc321935908823aac2e9851d128e31b44928887035a0db449940d1907e20040cd80110336034407a82bd028503d6040807f01060d6430d83531e823fc40da883881a3066c040808526b2034446e88d7057a140c8d383590c3603d45ee40d18336034415e8395117d0326064861a81eb0204041853310722bec23b8ff080fb066c41f80fb0002469c20983bd0c36091c48a807d0e66250c2fc80f507ee3dba07dc19b08261f0c46680fb072a227a07dc08101060df41bc831f116901d6475807503360af407d8143917e0e5446e40fb8336104c452883f0e8a18fc07d8239045a224a07dc011033501d6475883f1026050c31e822901f601f4040808500fe469c1ac8321077a186c12182391b76169c48885830dca1afc07b8ff91e9a06d403a40fb8e0e06a207bc6e501ee03ec01942298b46020403f8083234e0d641de861b08ee3d047f88f35036a36da0a1c83f0e8a066c0a18413077a08e4452807f010618fc11682b106fa223a0a1c74500fe020c1de889904722764114894d0e0e186c08383bd06420d648d3807d11521fb4121822f09f200fc2cf8142845f20043f98081010a14144a087eb128e22140d08924845b01fc04182ae8453066c042808311aa4a2a103c6c30c59066e0cd88eb03630e2c46641a9900a320c3848757091e0a720cdc91902fb18440824135829a468a08dce2b0119037615e8196814302840d0819a814302843bc819a814305f409a819b053e168c0d8822922f6117c29a812b0352081c788818f08621ed48c7816b1c32046c05088b101b908a60be864117620df449c4207825613940c4417d871604d436486ef107e204c0cd86411bf20e04719829f071e081c0be83211655081e5ee851f103a2cc209ac6410d920a7c4398e33026a26841c591c28337066c15e83bd0c3608e40838207004604d432086c9251624e48a0883f06fa1a943f987d708f220744c74207853e168c103819b041f0c841de8359235245420cdc19b07023a12103c19b07020df415e8bb083d3190449c419b8d92008c3208e32826b06740678641026a)))) (q (q (ReplayFast.packedGroup 6 0x207400940458c9e195c0fb40398556060479e4013810a012c0d4804b0122029c00980c9008a012c0428055235600e402b8023024628a454e8b4517160bcc74981f10745015e0588b8c80ab011401c805700aa032400980ff022a316c22480791595045607f8055008a0324009838f153a2e3c70e807881ff01140d240558122012a022c013009600e4096835d062a011472e80910dc21d8c929805518da08ac12840c98026012c01c895913de269c4b582f3071e2614096831513ea127c09789f0802700e40098cd08163045402740138096029c058801301fe05c4064863106ba1b843b1823919ae0c843618a5f02760e6462d40c994be072c058801301fe03240b880a70646197c025808503522d145898c5a8193032402540ff8096021405fc4e90e5a468408291968027012c04285fd00260da4434401380961cac00980bf1b29004e0258085002602fe04885368027192c2fe8d91002646d46f240b18096021436e85f5235602fc46d864b016214dc6c88013257a48fa05fc04b010a46ac0b88115014e271452f8c3519ae333c0f880be81f71dac00e404b8096336205ac23b24dd021602581c5048200e4053809106d2021425a80b50972130c07f80fb1a52207c6a040ff94ea207c53e40fb86d2000c0a180ff037a331c07d825916fd050e12083cf06d207ec0118d450c7a09ba05ac369012200040018039014e29b46838c310d8602d436e80ff08c6342c011863d125d02161b480910002000c01c80851a0e30c44ea80b50d861b7407f84631a16095465a40b594da2dd40a18d08810b297c0008003010a269c1c78984810b090404283690002029c2948187071e02d426d8c4d036e316c36e80ff176e118c62f800f18ad061e0018b64816b1cac2d28c5e810b0004001803900af2e34027c38f18b101160d681b08073011469f80451c461934025804f00ae00e46a84057810a000c027804500ae02d4064ca671a96050c5c94085808a2ed41b4804f008a012c2b68d50809f07340258045049603240278084819318dc66c8cd50bf61df2042c0450496012c68680850bf609e4618404f808a26945da81df0096029c3628617105e013c2fd8a8319e2195c34182f90191013e326824b009d01160258cd9039a06440d480450fbe05b2022c1cd030e077c05381e31596291c61886c50f9a011462d41e3839a0e2c1c787df166102160428edc83bf18bc65941cd800230d400181cb871e4c720e2c0030002460a0c8c04b00ae3362025c04b0c5e128c1c58cb3034211f2025c04b014e24e2025c1c50226012c5ed411399ae18fc575404b838a044c33f8191038a044c102824f09e2091c4a183d1038a044c278804b07161ada0e2c1cd038a058c0e4cbdb071630d20e2c0a7127214740e4928b107e204c0e281cb2682076610283771bf5072e05389390392072c62780af14de27c20e5c1cd014e24e40e4928b107e204c1908003038a1bac10282390492090c8f18dfb0c8e02340ec84750395072620980a703a2104c60281c9039b104c0e641d1973a24e20e2c413038a07360678b8d072a30120e4c38b02c631620e2c779038a333c4e2928b108e1c8c1c581f111922faa0e2c0a70ef2008c49c8163186906e65c892e315390646000800302da002c0c881a5948e0e3c514419188264a2c4248739024626145a28a9d18de2e2a0c0c4c92516211438986c9081245f439385d082db317c1c78b92809702ac2c9800b1af605bc02583cd02e232cc7c78cc114aa465a064c36518c1029e15381a506fe28dc5db80a7181a18c40648115136a2cc2053c1a506fe029c60282a7176e06440c080cf077a05b4604864702d106960c882a7014e1c443878883134e27bc0d289f70d92033c94583210c360ef48d3883f020e08e41218813228240548f1858313e227cc1df86e50e0e278435f913b033627520d2c9590c62032408a898504b227c2053c2a70322104c12581a506fe269c05389f6834b2edc0538c0c832306044b5837f156906061be83851325030650b8259018105b6945883f102608e48f18c0508262ad2078c37d01e105ae58d8b190446285a0b1c3bd02d6092c0b1416b8c6a05a608d83bd04860d6430d91a715f603bc0b4818b069a084c079830505c505a65a6829881df1c1c30d91a7077a166437280f7118a13dc0a38de101dd058e1ac8353032219da089ccd10c822baa076c33d019e0cf45a540838d861b145468a730106000a06cc88112ed030e0b181691032390a05fd06b0e72081a04ec001000602b204ac45304a62be2006c4130006000416c800c8073027401c408185ca0252038c3bb050101b6291861680cb071478681c880c74b9c609405b80a20f9201cc245049610942de859513b90036031871d0016015c04b84b30c921b2401c805b001a1bb4424873900ca4aec21e838f001607c45b3406589661b244ca86ed108e1c8c1c78a9f017e257a006c0ab049e091c25988b7096a003461581130f09016e01c84b300f500e65218c1f015608e425980ad0262002c94588450f52016c6318b47160609641f9827d0f3a00e202dcc3b0966132459f8081007302ac25980ad026208e47398259126e0cc49618f89211e030c176816b02da03b45d780390cc6016a031c18100da192403285930d2a193c1ed84b324b6290c01cc4b3167e1b243be82391876) (q (ReplayFast.packedGroup 6 0x5439982bd0b460ef430d835911c5005601e82bd251620fc4098015014e478a00ac0b1014200f415e928b107e204c19e85a30dd60ef48d38359047246a412884771bba41cc0148101213217fc37280150c9e015a00ad28b108a1d1c00a40b1814200f415e861b020e20744ba81a1160a14a4636913b1621029e11c83bc81430284725803d816200f42ae80a1155e02c401e855d0716029a058c81d01b9029e0508ac480db01e471d80a6807b02fc0588079007a13741028239016a0304945883f10261b042d583cd1b2e01b400940c18c822d3c24d40b59342024e1c5898c807b030c01e89631922030201ec0c30b4603b405889652516212439c88450f5220fc3a288130c82032411d8e610f6e4aec17980b50566169c156827b007a035c049858905ae1d7413240c9a51620fc4a98c7d0fcd030e94588490e7220fc06180c9035631f484940c9969e030e6188529158a030605881e8817f028457640b9990a01e2058c0b1103a21ca058cb27067a0372053c4dd016100ee1ea859325aa191412383b9031e00ec08740a382e61df2025c04b02820d6c1ab800309b208140038176809731b4051804b042e00b2025c0a30096033c5b481a101d9012e05180cf172e07bc051804b09b2029c05c8365017e033c060839517dd030636790110a72030429e80128183033c2328e050252017c53140bf819e2da205cc0cf01da2d22053c0cf073e03b459a40a38412207406e8b4a801f30540078c6d0145003e6c08c6b01722e9430d8359001e1fc40098c15103a281441c817f1ffe392c2a8400f817e003c05c8ba4801f3604635861b06b20ef4060800f0e6a04d2007cd8118d6186c1de83591a72029c0078a048183360463591a7077a0d6430d8321014e28144a780c10fd614ac43782252352078429d864701f103066c08c6b077a0d6430d8d39001f30546ab800f019a358a05fc0b918da2e9205cc395182902ce19e80b919e1029e0538c14816304ac21483fd253e062418b8cc30ed9029e40e80a3872a2e9203ec6090d8218dc945883f108a1d1c5ef85e3024e0e2c176807d084e0dc41b78c3913920d6430d8353035e3fc204ec7791a31025e1068ce0810b433c86484fb1fed01fe6b78419048101ee50980798006003202bd3390346119a02ac35f0425013e35c83ca807319142c9807e801b012c055809d0b261c1c45b86eb0072003410085b7009e046400587ff049e091c1d48241024a123421884cf0dd2154435f832b23361d3c061897f02ae03ac19f404f80960034000824100ae013c02a84131589015636486ef108a1ea420983150156290c17a805480af02ac20983150d92299c37788450f5230fc02a82f300f101562db8239163e09fa006c04b013a104c000800d00aa015c61f8001062a01e417990ba80f30e3c55340578096000404e800d0156015420986c90dde0c5411c805705f242ea02bc8450e8e20fc3a280571589015620980ab0d9208e453380551486299c364823901d20e1c5054055944603a45044039809602ac11c809d08260004945883f108a1d143a380550072290c5628c3f00af195404a403984820004025841300aa4a2c42287a90156027411c86eb012e0464005800d01463244098815f167e290c5628873187630dc49c8259258600e413e405580964a2c42487390dd6104c03d804f012e002c1c78a9712fe31bc5b3404fa51621143a3883f0e8a012c20980ab013a08e41c78a9701ca2dba025c0dd003f00045a5401383920004009801f014e135c0828c34803f004c05f80a70026154400f8c4d18ae1504048836909de040c618401f8352004e02a8085003e012c05680b1053e004c03c8057009d02c605980b1010a01542098c0481670e2c00f804b072a2d12058c08500aa007c02580ad00f2004c02b8b16810b015402580dc80f3015403c801f009602b203cc055009602c451486cf003e291c0428079082602ac50b823901d102c602a808500f2012c00f80a7168a38e441f88450e8a1d1c20980ab159608e404a837d176d029e02581ca810b012c00f816c80f3012c02780dd00a9013e0258b8d003e013a02dd28b107e204c1e491e2803f007c02a804b0579007e02a801319a201e402d870725aa164c00f80ab006202140538a37156a02947b3824f048e186c32b80f7180d029e5b28001002633440538a131965029e053808500b6334402a801305de01e405880c100262c546a193190166193c24240c199a2015400080ab048e029c41a8cd30f963302058c05b19a2015400080ab00260bbc53e8a7f048e20d43e58a74814f297c02d8cd10c8a015405585930b8a1ca4042865700f21b2447980c0810b004c668807900b600c400f8c0a80631ccc069401f8002016c66880550156004c03c928b107e0bbc96a8051006200bc00f89431426008c042837d15d5021636081130c2d01462c98645021e01446ef80cb014901fe087803b0526377a02dccd1010a02c402a928b107e472c03c805b163a35341428395000201fc5c980a71a9502c666a8055251621143a380790ca60e540588a17024e03c2058c055251621143a3807908a606e40b58003014f0d64010408599a201e402a8085181228dc9718ab4810b33440098c0b11b2025c4cc926080f3104c02a405ba436004a02bc59300b6025a02ac013181a0e5440e8b948097) (ReplayFast.packedGroup 6 0x13c00e805700220684485404f803a015c0088df700b6013c00e8057005201ac49c802900ae0074027805b00ba00442018529140225bc9718053140501ae02e801115fe345c49c92e30806014c68c405d804600446fb893880b700747ca4053832a01e2027c01d00ae00446fb8f95004a28d40088c8c803f01e40a9823f0662081200ec01d0022339a00ec01d003d00d60088bde803f07b40088ce8803b007402b80110c9600d400f80ad03820c345f985f301f500d600e80890022013c5ef401d8022336c0298057003a02b4102803523d20b9c5f9401d80a600746368025010e4a2c4238723002203f42938fec803b014c325928b108a1c4c02b80290022016c00f80ad130e1ccc1868a9913fe17cc7c883110039016e02b8f370022015c029899700b624e40438df280b7004496c88bb07161c0c4d540538022014c03e805700b6014c945883f002201ac238805d0cee31a202ec0111406149c945883f0d82058c02e406b80220274029405d884e304a02dc0111aaa231c0f54057903a014e008840080a30bc4930820922aa1c5438e86bd0d622cdc3d9404f80220e2c61c402980a2013c209807b17a201e4014855d00f6323c209893909e204dc45c404f809e01460088a62809f28cc0278957082601441be8a1080a302ac1238037082601e4014855d00461bac029893909e205bc017818f193601441c586b7072a0d649168a6480a7104c014855d004622e449c404f802206740278bd106fe104c51d404f94660674014855d0046004452e84c5009e28d41c58a4b115e058c1ca8a2a809f013c5338a5d071600a4262855d004628d403c80ab082600dc2fc824709e2250c0b9801b13c9013e01480110cfe013c53884130d9222e43c9404f8052131433f855d004628d40088a63082622e2026c0ad00ba028a014c04d0686013403c801b009e02ac209824f048e22dc4a18a671c96286431f81a1004600a449c404f8022392c542404d809a186c08381a1251620fc3f98c6d1c9629dc011810c809b0d6c03c8011009a292c52484130042002c5068a4d14ce18fc0a2404d802201341c58a3a809b207403c841312a22984445800b117231f449c403d8046014c1ec806a806f093c055402986fa2f7200ac51d1a2a008a008c0150342004200ac0370c7a004400a803d019e0814731928b047220fc35088130b4e478c2c180290ae2076448986e5064240fc3364029806e18f41028239251620fc40985a70b06004400a864700521af4230845f021e0554045819a805300543238707006e18f401e820504724a2c41f88130b560f3473186a10a3a19fc00884890e421bac0148736807b0374190803c808f1c1c6df8260807b168c008928b00da20fc40980110a6a005437580370cfe1cdc20a803d014e30f201eca3d23c500de01b8011002a00f48c780470c9605ec02688ed186630ec945883f107a204c89a804f1b4e30dc2a0915d2266193c61e80e100ae045c1e691d70e1a083202bcc3722f60832027c7070e1230f4009854522650136751814a808f004401e8037009a30fa01ec03d019d00de1c580370e0e004400a8be51cae00442d186eb002a0e7c0ba8bd917ca4a2c4238723107e204c5ee8541097e37544c6817b17c2161403c820302160ffa01bc0a7251620fc4098036807b1de40084037823e478a014c4dd00f1004606e804700520044027803d06420054323808d17ca02bc5f085990b964a2c41f8bb10fd2263438388450e8e200401b801302aa14849978a33076a11145ec864f0a8a42fc89440378e0e2f940578be10b321b9435f80151762172c323808d251621143a386eb0a5e174c39b805b006e015c32780e1094a078414781fe80b7166438386e50d7e2ec40c68301073a193c02bd27b1465011e01485a30cee4a2c41f8813009e011c08f85a6808f161c5f1401180224a2c41f8813008e013c11c91e317c5011e725803d0052013c2e5928b107e204c00a87070c8e016c02382390b4e1a943f990630a3611e2027c01500ae1c1c323804f00b600f4945883f0fe60054360861b103a31b408381631e2e0fb202dc51d1142008a027c02900ae0054323808d007a4a2c41e9135108a1d1c027870d0a42004c1c58c91187e02bc61d86e50b32024c740805b052246dc327839d08660c840c240938642090c12480d480b714e400a928b108a1d1c04c82ed0e4e4b12027c38b0e0e4a2c41f8801002a30fc05781f91876398c372859906424cbc35f845502b2013c0f08c33002615142804057807a00a4945883f239621042d186c10cee015c02d80930c1e0dec61f836f26a1024e945883f0d9220f48e58473071630fc1b9935080b70e2c61e4057805200f402d83bd0c36041c00a824306b2469c19085a30cee4a2c41f88130472169c2c187f30d8233cc48980af19da1b9406a8013267e110c66f8211139900f65eb803d19760e2c02d8c30807b00543238029197a2f5c0578cb912060e2c6188011048603ba014c029007a30c41c58bd6807b207402b80a1012600f494540a180ae1494014928b107e1fcc050405780523d2c945883f103a1fcc02b8c9101433a5c63681070aa9015e945883f102608e48f180a1139a271c9a0851d00ad029e1c58be2814314a402bc38b251620fc3f98e9718da041c78b8bd8807b211c39184c5099900a60438015807a))) (q (ReplayFast.packedGroup 6 0x13ac088803305120ad41d24033838e0572015c00b0036009c20980090c864a2c41f88010e0e0044375910f0056004c1ad877918da3a5c088853711ea154408387db21da2224210820b044100ae00d835b0016006c1908009005606fc71781788057002c00d91a3040a090c190802708260024321800d0e0e00a400886eb006600ac017859f11f61d2c51380d9056a0d340a4843a8067006c8d18107040a090c013841300221bac02181fd01e600cc63688888087006c00680090846202a012c0110091002e005928b10921ce40148011004a010c024c04b09422bbc4e48c6f1871010e102801b00f2010c0044025801600243218205003601e438391a7174e14740128043a5aa010612380190ea10096102801b251620fc00480110d8237dc07386170c9e31b4250915d00490066017816f11f9002e0048643040a006c03c8707001623f42208067021e1ae435685a10f6600643a8403d877a186c39988e2805b0f5c1ca82d48037065c1b28029001201e4006802d0156104c0cb803d007200dc00d82470b264b54249864510da06840298013026241cc12c83d71c961f540208385152d01060148fcf001201040d389fd1a6a25b2020c9df1a6a259a00dc01b032d00f60cb802d0156002496a8079036a00f401680ab047200343648009005233bc4e586ef070a20fc42287450e8e025201ec02d0826003457840398bf205ca016c03900220034014805f005a003407a403980222da201acc8d173a13746c1402580223312006c011001a00941c68034804b0c8401c800d004a00f4002804100860122025c01103310126008881d1216443c662884b19b5010e020800d007200f40028025002220740d085e51bee220451a40419c96003401e80110072001400485990dca4a2c41f86c1103a242c0208891191a185a020c01112162e741e3403d807200242f085f300f100e601c80091ef2191c01285990dca1c1c35f8049008612d403c8041007a20541ce880b06b63d2c339806f027a17643bd4049801200347bc85990dca1c1c35f8011011e0104693404380123de432380250b321b9438386bf251620f489a883f0fe60034008808f0082004c01e839d0c9e010c40b8339065a479467d40438012166437287070d7e191c020813f056a003484d803d073a19c41478f79011e0fa4013815900720a7c012804908de0edc03c840500220d6c08484eb219a3d44146902300860202024c02f0de900f600485990dca1c1c35f8159029d00e60048647004a166437287070d7e1154945800d007a008c01c80418b321b9438386bf08da3de40ac80270a7500e641e9135107e2004008801311ea13fc2108039073900f67bc85990dca1c1c04786be8073193c8db402784920812012c00d00950076874841125f90036004864500f202ac20980e31cce00e42098079001200dc96a864501c602ac1238033031e129c04d83bf1cce0f344a4801b085d002601381a1003a104c012801d007a22dc0138009001a01e40558247112e0104733871b05e1010600d8492804b007401e8009009e003436480790156010401286ef107e1fcc0118a350c6a103c9158e67079a0e548b88b8480831f2c1128ac8801b003401492e3155e4a2c41e913500524b8c0278009007a00741ca8a9f00f202ac1238c5d0f962ba2006c03d009e008c0068939081e0e54916400d801200f4027801d00922f740068bf500f202ac12388350f962ffa006c01d009e2f74945883f001200f401180270d8219240068733246217ac8b18565044e0f346e9805b0ba601047c782470f9626446b68ab280b74a2c41e9135002614f4639864f17461462024c03d06fa0e4a004c03d009e008c013801d005202ac11c8797009200341b585f924ce016c945883f108a20f48e58713226a017403580090c761f541be865b1f3a44cc54c8c7322ba108429c8b2f033e23940094009804601b44138b390faa096400492c280db0e545b6406b80d62a941ca8abc80d74a2c422871307262a64548405d95e2008c56787d506fa2f8202dc6c917ba486415f81328093008c360928b107e012430b841325162114389805b00ba088c69a8af280bb2cec02e83951835017654c8b3a80b70aec02d8c19072a2cea02dd2e315e1012620991b2807b20740138079003a0d640108413009e00f4945883f004600a436080492366185a024c89704ce267201ec027009e0074324873300f202ac19083590c3617e401080771cee06ec012872113da43a4930801b1b3e05340b7877b0a6e00ac05d8396804f013c00e80270c6a00f40558247006e01e449c81db002900f6024801c804f007420980270a3a00f449c80498826195201ec0490d6d009e013801d0156091c01b841300f2013c02d803d10e601e40558247082602b449c84f1156e05ba01ec1db0079016e375873723661c84384887302e224e2027c01d001600a436480c5009e016c056805d236601ac719809b09e501ae2568075189d017602d804f018a00740148079194a02b4364800b0136014c8d984f31c65016e3648029003a0314027805b001646cc719899d0d9200a400e80c5009e016c00591b31c66037c2f1889680b702ac123803700f2002c02d84751c5e390443e405b8386309c9718dc080a7070c1e28f67184d013e209801d80a6013c00e8057017200447ca81d080a7) (q (ReplayFast.packedGroup 6 0x13bc09c81930046017c3b1871b0e2a1c7411c80071bfa08946f884a924a602f4165876f002e04844ee915b03ae0e947b8889d00fa0544042800d001e004400980152156408c7fe800b02fe016200ac0730581004e8698073203d00461fc8068801f314c07e86fb00e900360028cc701063e1c8738d1d096e3562004c0010fbe000a002c3271de2000604081a10102000400480050cfe00441ac800f0042018c32b800d0d8a019c73c8e75004e41543f782f51cb500360028011010200041ac800f0042018c32b86d10642186c004801500ae00340188617247a059c41785390e3a1cd434182ed075a051c4218d732656004a007c081001200441de801506420d64002800d0472015c007807500c646a44374013809a004a00bc0c723290056040836522aa082408e82f1262e1f641d6400d809602043ee8022801300dc002808100220ef430d81070486469c00a800900f6191c02a800d002e392c018802d006601c422b823d0fe9005e040807b077a092c007823906420d6400286e7007208740314015800a020400883bd0496003c11c86530cca0054011801f06de3aea00ac005010200441de824b001e08e48f1881306b21cd40e9400d8e0e195c006804500c618a407b401180d600d2006c64f0cae01ba002c081005e1ccc018804f008e005c008833b020e00140068029030601e400a40058102000441483bd116e0ccc4cc800f063a005c95580530062018c002802b0076007403080a8802300bc027804701020004414803d116e00640088247049e157a008c02f009e011c0208017004602043998829006207cc01280110052005430a837d00350096017804f008e00f400b803f0076010c012403f81021ccc01e8abf116e00fc0004043805e02040278047008207cc3998023105200c430a82f100ad01060408001007a22dc3998abf002e01940c1803f800a106c5e0403d810220a401e8081000220a400b861b020e01040408733006200fc02482ff00f2010a00bc0810002005c2fc8076802f020400084d900a235e49438017028e203a028c0811052083c0288057001e000401180310472016c02980630b0a0ec202dc081000220a4028833500ae1364407815b001e008c04080010062058403f806d00c5014e2f981d4809f0d940404039a34e00e2023ce4b010100e6190804702b20efa018c031009e014c02e803900020202018c01f0716016c414803080b702040ee805a810715146634081803e0e2c018401389fa004a03ec4f500250156238805480f7191c08d40798a4a1aa203ac6c30731017e09684e280ab008c29087eb002500e601c934e8097017c02a826b009501be1ce806280db0f34303406b872a007a002c0050165003e002800e80cf00140414045800a0112032c0051289018e0028cf080c30014461405f800a26c202ec00510a1016e002849880af00140e74055800a0182029c00526bd013e0029200809b00148c0404b800a4562024c0051295010e002893e807f0014495403b800a2e2201bc005197d00d60028b70806700146664031800a3102017c00519ed00b60028ce2805700145be4029800a2a22013c005160d00960028b9e803f00145f3401d800a2aa200dc005147d00560028a7a8023001450f400d800a29ca004ccf5000b0024209805700090026004801500222da4004800500220e541c7805117750026002807b0036007c37580050012007401880ab04720054012800d00520df45968bf501a22fc200dc01f004a0014004801d05de0df45ee84c50dd600c405580a525aa213400d8012804b2abc00a8392803f0014004801d05de008c3758005001200740188015005a24e200ec005003a14cc0068009002a013405585930c8a4b5438386eb00f200dc123803b0e420a8c05b80c7013e007c119802f10da087c032857502b6106200fc3310ecd00763758015000a0134004928b107e1cdc32285d3002601ec0118593003a069c2a7401d802a1b0443d802d0c2d006e219818f0771005640e80048017036c01f400580120014006801b001619142c984130316005400e8873003e002400292d5006e08141238079002a11d4209800b001a00a40298938803f1e841c582d4803b0d6430d873505d5005600680090036002c00286450b26062c10282470826005430d82a3109e015200ac01d040a0014123803700124b54945883f00f21b0400f80150c2d007e002841310e500760058009000a4b54383801b040a164c17d841304724a2c41e9135108a1d1c41f87450e1a007404b8cca803b1c3c006800900522c2404a821524962ba2002c00b000a00a400d928b10921ce4015801100120094013864717021c1c37587370e420814121800d0bfe01e400f852d06b631b474b811101b205943f1886d0316389c00e401f8ef214da002c0330056002c00686eb0bfe004400d928b107e01e400486c11be6185c31a800500c6023400f8c6d06b613ac874838b0a9100ce015800b001a1bac2ff820500f20044646830f187200d400f82f706621da2015c0112516210400486c1005618d43238df7059a183a015c011003600248d3800b040a4a2c42086c1011a00ac002933911fa37dc23b82990c1e043c3f5910e805700240b4801a8017006c1ad800b0056003403c82050012190c39884ab0486006c190802705a606cc8d182570c86) (ReplayFast.packedGroup 1 0x20da4000817d0002065c00187d10002065c19086e106a20024002812d069e000c19e8e01028220740488363027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36934 : (runProg 6 (evenMask 217) (s36934,get4 s36934 0) p36934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h40 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7360 u28 28) u52 52),(R u1 Z4 1)⟩,⟨(R u76 Z790 76),Z5043,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1790,(R Z5557 u93 93),Z1790,Z1790⟩,⟨(R Z2715 u84 84),(R Z6288 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4086,(R (R (R Z7613 u40 40) u99 99) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5169 u84 84),Z1023,Z1023⟩,⟨Z2171,(R (R Z5661 u38 38) u102 102),Z2171,Z2171⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z6620,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4514 u38 38) u102 102),(R Z7813 u52 52),(R u65 Z430 65)⟩,⟨Z1206,Z5272,Z1206,Z1206⟩,⟨(R Z2318 u61 61),Z5758,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3120 u122 122),(R (R Z6867 u52 52) u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z618,Z4956,Z618,Z618⟩,⟨(R u62 Z1515 62),Z5474,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2506 u104 104),Z5972,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3430,(R (R Z7077 u40 40) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R (R (R Z7448 u28 28) u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z5088 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨Z2746,Z6356,Z2746,Z2746⟩⟩,⟨⟨(R Z297 u102 102),(R Z4197 u93 93),(R (R Z7678 u40 40) u104 104),(R Z297 u102 102)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨Z2210,Z5689,Z2210,Z2210⟩,⟨(R u57 Z2939 57),(R (R Z6688 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4562,(R (R (R Z7848 u40 40) u52 52) u104 104),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5300,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2354 62),Z5781,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6922 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z654,(R (R Z4980 u38 38) u102 102),Z654,Z654⟩,⟨(R u31 Z1614 31),Z5495,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u121 Z2551 121),Z6048,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,Z7173,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,Z7511,(R u1 Z41 1)⟩,⟨(R Z888 u26 26),(R Z5115 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1990 7),(R (R Z5606 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),(R (R Z6432 u40 40) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4350,(R Z7728 u52 52),(R u71 Z327 71)⟩,⟨Z1121,(R Z5233 u93 93),Z1121,Z1121⟩,⟨Z2250,(R (R Z5717 u38 38) u102 102),Z2250,Z2250⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6774 u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4627,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u31 Z1358 31),Z5433,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u63 Z2407 63),Z5817,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3323,(R Z6972 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5002 u38 38) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5518 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),Z6140,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3572,(R (R Z7243 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,Z7563,(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,(R (R (R Z5141 u38 38) u84 84) u102 102),Z941,Z941⟩,⟨(R u121 Z2117 121),Z5630,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2842 63),Z6512,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u93 93),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5252,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2281 76),(R (R Z5735 u38 38) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3048 121),(R Z6829 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4923 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,(R (R Z5454 u38 38) u102 102),Z1427,Z1427⟩,⟨(R (R Z2475 u40 40) u64 64),Z5850,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3382,(R (R (R Z7029 u40 40) u52 52) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),Z5021,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u102 102),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2661,Z6220,Z2661,Z2661⟩,⟨Z3645,(R Z7292 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R Z7388 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u76 Z796 76),(R Z5058 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1822,(R Z5562 u93 93),Z1822,Z1822⟩,⟨Z2719,Z6304,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,(R (R Z7624 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5176 u84 84),Z1046,Z1046⟩,⟨(R Z2183 u122 122),Z5668,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2908,(R Z6640 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4524 u38 38) u102 102),(R (R (R (R Z7825 u40 40) u52 52) u99 99) u104 104),(R (R Z461 u12 12) u26 26)⟩,⟨Z1217,Z5277,Z1217,Z1217⟩,⟨Z2326,Z5763,Z2326,Z2326⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6876 u40 40) u52 52) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z625,Z4961,Z625,Z625⟩,⟨(R u31 Z1555 31),Z5479,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u57 Z2516 57),Z5988,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3446,(R Z7105 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R Z7461 u99 99),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z5094 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u38 38),Z5593,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R Z6376 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u7 Z306 7)⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨(R Z2236 u99 99),Z5698,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6713,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z484,Z4582,Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5419 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2367 62),Z5790,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6928,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨Z1651,Z5500,Z1651,Z1651⟩,⟨(R Z2584 u52 52),Z6072,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3512,(R Z7192 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z7518,(R u65 Z63 65)⟩,⟨(R u90 Z907 90),(R Z5120 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1996 7),Z5611,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),Z6448,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4374 u93 93),(R Z7742 u28 28),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),Z5238,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2259,(R (R Z5721 u38 38) u102 102),Z2259,Z2259⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6791 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z574 76),Z4666,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨Z2429,Z5828,Z2429,Z2429⟩,⟨Z3337,(R (R Z6987 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5006 u38 38) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5523 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,Z6160,Z2633,Z2633⟩,⟨Z3609,(R Z7253 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3899,(R Z7578 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R (R (R Z5146 u38 38) u84 84) u102 102),Z958,Z958⟩,⟨(R u121 Z2125 121),Z5640,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2854,(R Z6528 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4426 u38 38) u102 102),(R (R Z7764 u28 28) u52 52),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),(R (R Z5259 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2285,(R (R Z5740 u38 38) u102 102),Z2285,Z2285⟩,⟨(R Z3069 u127 127),(R Z6840 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z590 76),Z4928,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5458 u38 38) u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2481,Z5869,Z2481,Z2481⟩,⟨Z3388,Z7042,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z5026,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1763 u102 102),(R Z5542 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2665 u99 99),Z6236,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3663,(R Z7300 u99 99),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R (R Z7406 u40 40) u104 104),(R u1 Z16 1)⟩,⟨Z800,(R (R (R Z5062 u38 38) u84 84) u102 102),Z800,Z800⟩,⟨Z1859,(R Z5570 u93 93),Z1859,Z1859⟩,⟨Z2731,(R Z6324 u99 99),Z2731,Z2731⟩⟩,⟨⟨Z268,(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7630 u52 52),Z268⟩,⟨Z1056,(R Z5208 u93 93),Z1056,Z1056⟩,⟨(R Z2188 u122 122),Z5673,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2917,(R (R Z6656 u40 40) u104 104),Z2917,Z2917⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4535 u38 38) u102 102),(R (R Z7833 u40 40) u104 104),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1228,Z5282,Z1228,Z1228⟩,⟨Z2339,Z5770,Z2339,Z2339⟩,⟨(R u62 Z3193 62),(R Z6891 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z638,(R Z4970 u93 93),Z638,Z638⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5484,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u121 Z2535 121),(R (R Z6012 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,(R (R Z7147 u40 40) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R (R Z7479 u40 40) u104 104),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z5103 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R (R Z5598 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2770,(R Z6396 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z318 71),Z4319,(R Z7696 u28 28),(R u71 Z318 71)⟩,⟨Z1101,(R Z5225 u93 93),Z1101,Z1101⟩,⟨(R Z2240 u99 99),(R (R Z5708 u38 38) u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z2957 121),Z6732,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4596,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 Z1328 90),(R Z5423 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2386 126),Z5798,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3304 126),(R Z6939 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z680,Z4988,Z680,Z680⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2596,Z6092,Z2596,Z2596⟩,⟨Z3524,(R Z7200 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R (R Z7529 u28 28) u52 52),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),(R Z5124 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),Z5619,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2826,Z6472,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4382 u93 93),(R (R (R (R Z7749 u28 28) u40 40) u99 99) u104 104),(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5242,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2273,(R (R Z5726 u38 38) u102 102),Z2273,Z2273⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6802,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4904 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1390 u95 95),(R (R Z5443 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2448 u127 127),Z5835,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3355,(R Z6997 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5010 u38 38) u102 102),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1735 u38 38),(R Z5528 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2638 u52 52),Z6180,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3615,(R Z7270 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3939,(R (R Z7590 u28 28) u99 99),(R Z162 u12 12)⟩,⟨(R Z968 u84 84),(R Z5151 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2136,Z5647,Z2136,Z2136⟩,⟨Z2863,(R Z6553 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),Z4434,(R (R Z7768 u28 28) u52 52),(R u1 Z398 1)⟩,⟨Z1189,(R (R Z5263 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2289,(R (R Z5745 u38 38) u102 102),Z2289,Z2289⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6844 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4932,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u31 Z1450 31),(R (R Z5462 u38 38) u102 102),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2490,Z5906,Z2490,Z2490⟩,⟨Z3415,(R Z7058 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z774,Z5031,Z774,Z774⟩,⟨Z1770,(R Z5546 u93 93),Z1770,Z1770⟩,⟨Z2697,Z6252,Z2697,Z2697⟩,⟨Z3707,(R Z7333 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R Z7437 u99 99),(R u65 Z20 65)⟩,⟨Z808,(R Z5066 u84 84),Z808,Z808⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5578 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2740 u61 61),Z6340,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z290,(R Z4167 u84 84),(R (R Z7650 u28 28) u52 52),Z290⟩,⟨(R Z1073 u93 93),Z5212,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2198,Z5678,Z2198,Z2198⟩,⟨(R Z2927 u104 104),Z6672,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4547 u38 38) u102 102),(R Z7840 u52 52),(R u90 Z476 90)⟩,⟨(R Z1233 u84 84),Z5287,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2346,Z5776,Z2346,Z2346⟩,⟨(R u126 Z3198 126),Z6906,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4974 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5489,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u121 Z2544 121),Z6032,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3489,(R (R Z7164 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R Z7494 u99 99),(R u1 Z37 1)⟩,⟨Z864,(R (R Z5108 u84 84) u93 93),Z864,Z864⟩,⟨(R Z1921 u102 102),(R (R Z5602 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2777 62),(R Z6412 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4330,(R (R Z7723 u40 40) u104 104),(R u71 Z322 71)⟩,⟨Z1108,(R Z5229 u93 93),Z1108,Z1108⟩,⟨Z2244,(R (R Z5712 u38 38) u102 102),Z2244,Z2244⟩,⟨(R u121 Z2961 121),(R Z6757 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4603,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5427 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2401,Z5805,Z2401,Z2401⟩,⟨Z3317,(R Z6957 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z689,Z4993,Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5514 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6112,Z2605,Z2605⟩,⟨Z3545,(R Z7225 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R (R Z7557 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z926,(R Z5129 u84 84),Z926,Z926⟩,⟨(R u57 Z2089 57),Z5626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2833 63),Z6492,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u93 93),(R (R Z7753 u28 28) u99 99),(R u7 Z340 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5247 u38 38) u102 102),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u76 Z2277 76),(R (R Z5730 u38 38) u102 102),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3033 57),Z6814,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4913 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u90 Z1421 90),Z5448,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2452 u127 127),Z5843,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3375,(R Z7009 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1752,Z1752⟩,⟨Z2646,(R Z6196 u28 28),Z2646,Z2646⟩,⟨Z3633,(R (R Z7284 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4074,(R (R Z7595 u28 28) u52 52),(R u76 Z185 76)⟩,⟨Z982,(R Z5159 u84 84),Z982,Z982⟩,⟨Z2159,(R (R Z5656 u38 38) u102 102),Z2159,Z2159⟩,⟨(R Z2875 u127 127),(R Z6565 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4482,(R (R Z7808 u40 40) u104 104),(R u65 Z422 65)⟩,⟨Z1200,Z5268,Z1200,Z1200⟩,⟨Z2306,Z5754,Z2306,Z2306⟩,⟨Z3115,(R (R Z6858 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z598 76),(R Z4952 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1472 u61 61),Z5468,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2502 u104 104),Z5956,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3424,Z7068,Z3424,Z3424⟩⟩,⟨⟨(R Z783 u12 12),Z5036,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1782,(R Z5551 u93 93),Z1782,Z1782⟩,⟨Z2704,Z6272,Z2704,Z2704⟩,⟨Z3716,(R Z7356 u28 28),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R (R Z7372 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u76 Z791 76),Z5044,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1791,(R Z5559 u93 93),Z1791,Z1791⟩,⟨(R Z2716 u84 84),Z6292,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R Z7615 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R Z5170 u84 84),Z1027,Z1027⟩,⟨Z2173,Z5663,Z2173,Z2173⟩,⟨(R (R Z2900 u52 52) u64 64),Z6628,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4516 u38 38) u102 102),(R (R (R Z7818 u40 40) u99 99) u104 104),(R u65 Z431 65)⟩,⟨Z1207,Z5273,Z1207,Z1207⟩,⟨(R Z2319 u61 61),Z5759,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3121 u122 122),(R (R Z6869 u40 40) u104 104),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z620,Z4957,Z620,Z620⟩,⟨(R u62 Z1516 62),Z5476,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2507,Z5976,Z2507,Z2507⟩,⟨Z3441,Z7078,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R Z7449 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),(R Z5089 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,Z5589,Z1885,Z1885⟩,⟨Z2757,Z6360,Z2757,Z2757⟩⟩,⟨⟨(R Z298 u102 102),Z4206,(R (R (R Z7680 u40 40) u52 52) u104 104),(R Z298 u102 102)⟩,⟨Z1078,Z5217,Z1078,Z1078⟩,⟨Z2212,Z5690,Z2212,Z2212⟩,⟨(R u57 Z2940 57),Z6692,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4564,(R Z7849 u52 52),(R u76 Z481 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5303,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2358 62),Z5783,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6925 u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z655,Z4981,Z655,Z655⟩,⟨(R (R Z1632 u28 28) u64 64),Z5496,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2560,Z6052,Z2560,Z2560⟩,⟨Z3503,Z7177,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨(R u90 Z895 90),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1992 7),Z5608,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2800 126),Z6436,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4356,Z7729,(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),Z5235,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2253,(R (R Z5718 u38 38) u102 102),Z2253,Z2253⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6783 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z535,Z4628,Z535,Z535⟩,⟨(R u31 Z1360 31),Z5434,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u63 Z2409 63),Z5818,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5003 u38 38) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5519 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u122 122),(R Z6144 u99 99),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3591,(R Z7246 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,(R (R (R Z5142 u38 38) u84 84) u102 102),Z942,Z942⟩,⟨(R u121 Z2119 121),Z5633,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2843 63),(R (R Z6516 u40 40) u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4414 u93 93),(R (R (R (R Z7761 u28 28) u40 40) u52 52) u104 104),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5254,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2282,(R (R Z5736 u38 38) u102 102),Z2282,Z2282⟩,⟨(R u121 Z3058 121),(R Z6832 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4924,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R (R Z5455 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2477 u64 64),Z5860,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3384,Z7031,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),Z5022,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u102 102),(R (R (R Z5538 u38 38) u93 93) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2662 u99 99),Z6224,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3647,Z7293,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R (R Z7389 u40 40) u104 104),(R u1 Z13 1)⟩,⟨(R u76 Z797 76),(R (R Z5059 u84 84) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1827,(R Z5563 u93 93),Z1827,Z1827⟩,⟨Z2722,Z6308,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4114,(R (R (R Z7625 u40 40) u52 52) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R Z5180 u84 84),Z1047,Z1047⟩,⟨(R Z2185 u122 122),Z5669,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2909,(R Z6644 u99 99),Z2909,Z2909⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4526 u38 38) u102 102),(R (R (R Z7826 u40 40) u99 99) u104 104),(R Z462 u12 12)⟩,⟨Z1222,Z5278,Z1222,Z1222⟩,⟨Z2330,Z5765,Z2330,Z2330⟩,⟨(R u62 Z3190 62),(R (R Z6877 u40 40) u104 104),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z626,(R Z4966 u93 93),Z626,Z626⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5481,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u57 Z2518 57),(R Z5992 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3447,(R (R Z7123 u40 40) u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7463 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z5096 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5594,Z1897,Z1897⟩,⟨Z2766,Z6380,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z314 7),Z4239,(R Z7693 u28 28),(R u7 Z314 7)⟩,⟨Z1092,(R Z5222 u93 93),Z1092,Z1092⟩,⟨(R Z2237 u99 99),Z5699,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2954 121),Z6715,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4584,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1316 90),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2377 126),Z5792,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3301 126),Z6932,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z667,Z4985,Z667,Z667⟩,⟨Z1652,Z5503,Z1652,Z1652⟩,⟨(R Z2586 u52 52),(R Z6076 u99 99),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3519,(R Z7195 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7520 u52 52),(R u65 Z64 65)⟩,⟨(R u90 Z908 90),(R Z5121 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1997 7),Z5615,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6452,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4376 u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z332 71)⟩,⟨Z1129,Z5239,Z1129,Z1129⟩,⟨Z2269,(R (R Z5722 u38 38) u102 102),Z2269,Z2269⟩,⟨(R u57 Z3020 57),(R Z6796 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4668,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1377,Z5438,Z1377,Z1377⟩,⟨Z2432,Z5829,Z2432,Z2432⟩,⟨Z3351,(R Z6990 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z705,(R (R Z5007 u38 38) u102 102),Z705,Z705⟩,⟨(R Z1706 u99 99),(R Z5524 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2634 u52 52),Z6168,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3610,(R Z7254 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,(R Z3903 u84 84),(R Z7581 u99 99),Z141⟩,⟨(R Z964 u84 84),(R Z5148 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2126 121),Z5641,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2855,Z6532,Z2855,Z2855⟩⟩,⟨⟨Z387,(R (R Z4427 u38 38) u102 102),(R Z7765 u28 28),Z387⟩,⟨(R Z1177 u95 95),(R (R Z5260 u38 38) u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u76 Z2286 76),(R (R Z5741 u38 38) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3071,(R (R Z6841 u28 28) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z591 76),Z4929,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1439 76),(R (R Z5459 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2484,Z5874,Z2484,Z2484⟩,⟨Z3390,(R (R Z7048 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),Z5027,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u102 102),(R Z5543 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2693,Z6240,Z2693,Z2693⟩,⟨Z3665,(R (R Z7302 u40 40) u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R Z7416 u99 99),(R u1 Z17 1)⟩,⟨(R u76 Z801 76),(R Z5063 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1860,(R Z5574 u93 93),Z1860,Z1860⟩,⟨Z2732,Z6328,Z2732,Z2732⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7641 u52 52),(R Z269 u38 38)⟩,⟨Z1062,Z5209,Z1062,Z1062⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨Z2922,Z6660,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4540 u38 38) u102 102),(R (R Z7834 u40 40) u104 104),(R u76 Z470 76)⟩,⟨(R Z1229 u84 84),Z5283,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2342,Z5771,Z2342,Z2342⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6894 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4971 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u31 Z1564 31),Z5485,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u121 Z2538 121),Z6020,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,Z7149,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R (R Z7481 u40 40) u52 52) u104 104),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R (R Z5599 u38 38) u102 102),Z1914,Z1914⟩,⟨Z2771,Z6400,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R Z7705 u99 99),(R u71 Z319 71)⟩,⟨Z1102,(R Z5226 u93 93),Z1102,Z1102⟩,⟨(R Z2241 u99 99),(R (R Z5709 u38 38) u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z2958 121),Z6733,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4599,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5424 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z5799,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3305 126),(R (R Z6941 u40 40) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z682,Z4989,Z682,Z682⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5511 u93 93),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2598,Z6100,Z2598,Z2598⟩,⟨Z3525,(R (R Z7210 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7541 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨(R (R Z2024 u99 99) u104 104),Z5622,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u63 Z2827 63),(R (R Z6476 u40 40) u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4386 u93 93),(R (R Z7750 u28 28) u99 99),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5243,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2274,(R (R Z5727 u38 38) u102 102),Z2274,Z2274⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4907 u84 84) u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨Z2449,Z5839,Z2449,Z2449⟩,⟨Z3357,(R Z6998 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),Z5012,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5529 u93 93),Z1740,Z1740⟩,⟨Z2640,Z6184,Z2640,Z2640⟩,⟨Z3616,(R (R (R Z7273 u40 40) u99 99) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4062,(R (R (R Z7592 u28 28) u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z971,(R Z5155 u84 84),Z971,Z971⟩,⟨Z2141,Z5648,Z2141,Z2141⟩,⟨Z2864,(R Z6560 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R Z7797 u99 99),(R u65 Z415 65)⟩,⟨Z1193,(R (R Z5264 u38 38) u102 102),Z1193,Z1193⟩,⟨Z2295,(R (R Z5747 u38 38) u102 102),Z2295,Z2295⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6845 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4933,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u31 Z1458 31),Z5464,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2493,Z5910,Z2493,Z2493⟩,⟨Z3417,(R Z7061 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z779 u12 12),Z5032,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,(R Z5547 u93 93),Z1771,Z1771⟩,⟨Z2698,(R Z6256 u28 28),Z2698,Z2698⟩,⟨Z3708,(R (R Z7338 u40 40) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R (R Z7439 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5581 u93 93),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2741 u61 61),(R Z6344 u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z294,(R Z4170 u84 84),(R Z7651 u28 28),Z294⟩,⟨(R Z1074 u93 93),Z5213,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2204,Z5680,Z2204,Z2204⟩,⟨(R Z2928 u104 104),(R (R Z6676 u40 40) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4548 u38 38) u102 102),(R (R Z7843 u40 40) u104 104),(R u76 Z477 76)⟩,⟨(R Z1234 u84 84),Z5288,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2347,Z5777,Z2347,Z2347⟩,⟨(R u126 Z3201 126),(R (R Z6912 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4975 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5490,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u121 Z2547 121),Z6036,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3495,(R (R (R Z7165 u40 40) u52 52) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R (R Z7496 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z877,(R (R Z5109 u84 84) u93 93),Z877,Z877⟩,⟨(R Z1922 u102 102),(R (R Z5603 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2781 62),Z6420,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4334,(R (R (R Z7725 u40 40) u52 52) u104 104),(R u71 Z324 71)⟩,⟨Z1109,(R Z5230 u93 93),Z1109,Z1109⟩,⟨Z2245,(R (R Z5713 u38 38) u102 102),Z2245,Z2245⟩,⟨(R u121 Z2962 121),(R (R Z6759 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4610,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5428 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2402,Z5811,Z2402,Z2402⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z691,Z4995,Z691,Z691⟩,⟨(R u1 Z1666 1),(R Z5515 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u122 122),Z6120,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3547,(R (R Z7233 u40 40) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R (R (R Z7559 u40 40) u52 52) u104 104),Z88⟩,⟨Z930,(R Z5136 u84 84),Z930,Z930⟩,⟨(R u57 Z2095 57),Z5627,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2836 63),(R Z6493 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4397 u93 93),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2278 76),(R (R Z5732 u38 38) u102 102),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3034 57),(R Z6816 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4914 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5449,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2453 u127 127),Z5844,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3376,(R (R Z7011 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5016,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1753,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1753,Z1753⟩,⟨Z2648,(R Z6208 u99 99),Z2648,Z2648⟩,⟨Z3641,(R (R (R Z7285 u40 40) u52 52) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4078 u38 38) u102 102),(R Z7596 u28 28),(R Z190 u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5163 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2161,(R (R Z5657 u38 38) u102 102),Z2161,Z2161⟩,⟨(R Z2876 u127 127),(R Z6568 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R (R Z7809 u40 40) u104 104),(R u65 Z424 65)⟩,⟨Z1201,Z5269,Z1201,Z1201⟩,⟨Z2310,Z5755,Z2310,Z2310⟩,⟨Z3117,(R Z6861 u52 52),Z3117,Z3117⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨(R u62 Z1504 62),Z5470,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2503,Z5960,Z2503,Z2503⟩,⟨Z3425,Z7069,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z785 76),Z5038,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,(R Z5552 u93 93),Z1787,Z1787⟩,⟨Z2706,(R (R Z6276 u40 40) u104 104),Z2706,Z2706⟩,⟨Z3719,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R (R (R Z7378 u40 40) u99 99) u104 104),(R u1 Z6 1)⟩,⟨Z794,Z5045,Z794,Z794⟩,⟨Z1818,(R Z5560 u93 93),Z1818,Z1818⟩,⟨(R Z2717 u84 84),Z6296,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4094,(R (R Z7616 u52 52) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5172 u84 84),Z1032,Z1032⟩,⟨Z2177,Z5665,Z2177,Z2177⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R Z6632 u99 99),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4518 u38 38) u102 102),(R (R (R Z7823 u40 40) u99 99) u104 104),Z436⟩,⟨Z1210,Z5274,Z1210,Z1210⟩,⟨(R Z2321 u61 61),Z5761,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3123 u122 122),(R (R Z6874 u40 40) u104 104),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z621,Z4958,Z621,Z621⟩,⟨(R u62 Z1520 62),Z5477,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),Z5980,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,(R (R Z7090 u40 40) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R Z7450 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z5590,Z1888,Z1888⟩,⟨Z2758,(R Z6364 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4211 u38 38) u102 102),(R Z7683 u52 52),(R u7 Z302 7)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨Z2219,Z5691,Z2219,Z2219⟩,⟨(R u57 Z2945 57),(R Z6704 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4567,(R Z7852 u52 52),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5310,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2360 62),Z5784,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6926,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z657,Z4982,Z657,Z657⟩,⟨Z1649,Z5497,Z1649,Z1649⟩,⟨(R Z2581 u52 52),Z6056,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3505,(R (R Z7183 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R Z7515 u99 99),(R u1 Z44 1)⟩,⟨Z897,(R Z5118 u84 84),Z897,Z897⟩,⟨(R u7 Z1993 7),Z5609,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2803 126),Z6440,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R Z7732 u52 52),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R (R Z5236 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2254,(R (R Z5719 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6786 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z545,Z4630,Z545,Z545⟩,⟨(R Z1365 u28 28),Z5435,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2413 63),Z5820,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3326,(R Z6980 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5004 u38 38) u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6148,Z2613,Z2613⟩,⟨Z3593,(R (R Z7250 u28 28) u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R Z7576 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R (R Z5144 u38 38) u84 84) u102 102),Z943,Z943⟩,⟨(R u121 Z2121 121),Z5634,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2848,Z6520,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),Z4422,(R (R (R Z7762 u28 28) u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5256,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2283 76),(R (R Z5738 u38 38) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3059 121),(R (R Z6834 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4926 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5456 u38 38) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5864,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3385,(R Z7032 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z5023,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u102 102),(R (R (R Z5539 u38 38) u93 93) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2663 u99 99),(R Z6228 u52 52),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3649,Z7294,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,Z7394,(R u1 Z14 1)⟩,⟨Z798,(R Z5060 u84 84),Z798,Z798⟩,⟨Z1833,(R Z5564 u93 93),Z1833,Z1833⟩,⟨Z2723,(R Z6312 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4133 u84 84) u93 93),Z7627,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z5181 u84 84),Z1049,Z1049⟩,⟨(R Z2186 u122 122),Z5670,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2911,(R (R Z6648 u52 52) u99 99),Z2911,Z2911⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4528 u38 38) u102 102),(R (R Z7828 u52 52) u99 99),(R (R Z464 u12 12) u26 26)⟩,⟨Z1223,Z5279,Z1223,Z1223⟩,⟨Z2332,Z5766,Z2332,Z2332⟩,⟨(R u62 Z3191 62),Z6887,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z629,(R (R (R Z4968 u38 38) u93 93) u102 102),Z629,Z629⟩,⟨(R u31 Z1558 31),Z5482,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u57 Z2521 57),(R Z6004 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3452,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R (R (R Z7469 u40 40) u99 99) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5100 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z5595,Z1908,Z1908⟩,⟨Z2767,(R (R Z6384 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z315 7),Z4248,(R Z7694 u28 28),(R u7 Z315 7)⟩,⟨Z1098,(R Z5223 u93 93),Z1098,Z1098⟩,⟨Z2238,Z5700,Z2238,Z2238⟩,⟨(R u121 Z2955 121),Z6716,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4590,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1317 90),(R Z5421 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u126 Z2380 126),Z5794,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3302 126),Z6933,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z677,Z4986,Z677,Z677⟩,⟨(R (R Z1653 u94 94) u95 95),Z5504,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2589,Z6080,Z2589,Z2589⟩,⟨Z3521,(R (R Z7197 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R (R (R Z7526 u28 28) u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z909,(R Z5122 u84 84),Z909,Z909⟩,⟨(R u71 Z2018 71),Z5617,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),(R Z6456 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7744 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5240,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2270,(R (R Z5723 u38 38) u102 102),Z2270,Z2270⟩,⟨(R u57 Z3021 57),(R Z6799 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4679,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1388 u95 95),Z5439,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2434,Z5832,Z2434,Z2434⟩,⟨Z3352,(R Z6995 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5008 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5525 u93 93),Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z6172,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3611,(R Z7256 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z157,(R Z3918 u93 93),(R (R Z7583 u40 40) u104 104),Z157⟩,⟨(R Z966 u84 84),(R Z5149 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2128 121),Z5643,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2857,(R Z6548 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4428 u38 38) u102 102),(R (R Z7766 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z5261 u38 38) u102 102),Z1182,Z1182⟩,⟨(R u76 Z2287 76),(R (R Z5743 u38 38) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6842 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4930,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u31 Z1448 31),(R (R Z5460 u38 38) u102 102),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2486,Z5890,Z2486,Z2486⟩,⟨Z3412,Z7054,Z3412,Z3412⟩⟩,⟨⟨(R Z754 u95 95),Z5029,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1767,(R Z5544 u93 93),Z1767,Z1767⟩,⟨Z2694,Z6244,Z2694,Z2694⟩,⟨Z3668,Z7303,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R (R Z7418 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),(R Z5064 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1864,(R Z5575 u93 93),Z1864,Z1864⟩,⟨Z2735,(R (R Z6332 u40 40) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R Z270 u38 38),(R Z4154 u84 84),(R (R (R Z7647 u28 28) u40 40) u104 104),(R Z270 u38 38)⟩,⟨(R Z1070 u93 93),Z5210,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2194,Z5676,Z2194,Z2194⟩,⟨(R Z2925 u104 104),Z6664,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4543 u38 38) u102 102),(R (R Z7836 u40 40) u104 104),(R u90 Z472 90)⟩,⟨(R Z1230 u84 84),Z5285,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2344,Z5772,Z2344,Z2344⟩,⟨(R u126 Z3195 126),(R (R Z6896 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z647,(R Z4972 u93 93),Z647,Z647⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5486,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u121 Z2541 121),(R Z6024 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,(R (R (R Z7153 u40 40) u99 99) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R Z7482 u40 40) u104 104),Z35⟩,⟨(R u65 Z856 65),(R (R Z5106 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u102 102),(R (R Z5600 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2772,Z6404,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4327 u38 38) u102 102),(R (R Z7707 u40 40) u104 104),(R u71 Z320 71)⟩,⟨Z1103,(R Z5227 u93 93),Z1103,Z1103⟩,⟨Z2242,(R (R Z5710 u38 38) u102 102),Z2242,Z2242⟩,⟨(R u121 Z2959 121),(R Z6741 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4600,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5425 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2393 126),Z5800,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3306 126),Z6942,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,(R (R Z4991 u38 38) u102 102),Z683,Z683⟩,⟨(R Z1658 u94 94),(R Z5512 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2599,Z6104,Z2599,Z2599⟩,⟨Z3528,(R Z7217 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R (R (R Z7547 u40 40) u99 99) u104 104),(R u65 Z69 65)⟩,⟨Z919,(R (R (R Z5127 u38 38) u84 84) u102 102),Z919,Z919⟩,⟨Z2083,Z5623,Z2083,Z2083⟩,⟨Z2828,Z6484,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z337 7),(R Z4390 u93 93),(R (R Z7751 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2275 76),(R (R Z5728 u38 38) u102 102),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6811 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4908 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1392 u95 95),Z5445,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2450 u127 127),Z5840,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3372,(R (R Z6999 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z5013,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5530 u93 93),Z1741,Z1741⟩,⟨Z2643,Z6188,Z2643,Z2643⟩,⟨Z3619,(R (R Z7276 u52 52) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,(R Z4066 u93 93),(R Z7593 u28 28),Z164⟩,⟨Z973,(R Z5157 u84 84),Z973,Z973⟩,⟨Z2151,Z5650,Z2151,Z2151⟩,⟨(R Z2872 u127 127),(R (R Z6561 u28 28) u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4474,(R (R (R Z7798 u40 40) u99 99) u104 104),(R u65 Z418 65)⟩,⟨Z1195,(R (R Z5265 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2297,(R (R Z5748 u38 38) u102 102),Z2297,Z2297⟩,⟨Z3102,(R (R Z6846 u28 28) u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z596 76),Z4934,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u31 Z1459 31),Z5465,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2499,(R (R Z5934 u40 40) u104 104),Z2499,Z2499⟩,⟨Z3418,(R (R Z7063 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R Z780 u12 12),Z5033,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,(R Z5548 u93 93),Z1773,Z1773⟩,⟨Z2700,Z6264,Z2700,Z2700⟩,⟨Z3710,(R Z7341 u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R Z7442 u52 52),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5068 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u99 99),(R Z5582 u93 93),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2743 u61 61),Z6348,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4182 u84 84),(R (R (R Z7668 u40 40) u99 99) u104 104),(R Z295 u102 102)⟩,⟨(R Z1075 u93 93),Z5214,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2207,Z5687,Z2207,Z2207⟩,⟨(R Z2929 u104 104),(R (R Z6680 u40 40) u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4554,(R (R (R Z7844 u40 40) u52 52) u104 104),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1235,Z5289,Z1235,Z1235⟩,⟨Z2348,Z5779,Z2348,Z2348⟩,⟨(R u126 Z3202 126),Z6918,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,(R Z4976 u93 93),Z652,Z652⟩,⟨(R u31 Z1574 31),Z5491,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 Z2548 121),Z6040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,Z7167,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,Z7497,(R u1 Z39 1)⟩,⟨(R Z885 u26 26),(R (R Z5111 u84 84) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1923,(R (R Z5604 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u62 Z2783 62),(R Z6424 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4342,(R (R Z7726 u40 40) u104 104),(R u71 Z325 71)⟩,⟨Z1114,(R Z5231 u93 93),Z1114,Z1114⟩,⟨Z2247,(R (R Z5714 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u121 Z2963 121),Z6764,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4614,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R Z5429 u93 93),Z1341,Z1341⟩,⟨(R u63 Z2404 63),Z5812,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3319,Z6963,Z3319,Z3319⟩⟩,⟨⟨Z693,Z4998,Z693,Z693⟩,⟨(R u1 Z1672 1),(R Z5516 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u122 122),Z6124,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3548,(R Z7236 u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z7561,(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R (R (R Z5138 u38 38) u84 84) u102 102),Z938,Z938⟩,⟨(R u121 Z2112 121),Z5628,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2837,(R Z6496 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),(R Z4399 u93 93),(R Z7756 u28 28),(R u71 Z361 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5249,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2279,(R (R Z5733 u38 38) u102 102),Z2279,Z2279⟩,⟨(R u121 Z3046 121),(R (R Z6824 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4919 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u90 Z1424 90),Z5450,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z5847,Z2454,Z2454⟩,⟨Z3378,(R (R Z7027 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z5017,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1754,Z1754⟩,⟨Z2657,Z6212,Z2657,Z2657⟩,⟨Z3642,(R (R Z7286 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4080 u38 38) u102 102),(R Z7605 u99 99),Z194⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5165 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2162,(R (R Z5658 u38 38) u102 102),Z2162,Z2162⟩,⟨(R Z2877 u127 127),Z6608,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R (R (R Z7810 u40 40) u52 52) u104 104),(R u65 Z427 65)⟩,⟨Z1203,Z5270,Z1203,Z1203⟩,⟨Z2313,Z5756,Z2313,Z2313⟩,⟨(R Z3118 u122 122),(R (R (R Z6864 u40 40) u99 99) u104 104),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z606,Z4954,Z606,Z606⟩,⟨(R u62 Z1509 62),Z5471,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2504 u104 104),Z5964,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3427,(R Z7072 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z787,Z5039,Z787,Z787⟩,⟨Z1788,(R Z5553 u93 93),Z1788,Z1788⟩,⟨Z2709,Z6280,Z2709,Z2709⟩,⟨Z3722,(R Z7358 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R (R Z7383 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u76 Z795 76),Z5052,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1820,(R Z5561 u93 93),Z1820,Z1820⟩,⟨(R Z2718 u84 84),Z6300,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4099,(R (R Z7623 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5173 u84 84),Z1044,Z1044⟩,⟨Z2180,Z5666,Z2180,Z2180⟩,⟨Z2905,(R (R (R Z6636 u40 40) u99 99) u104 104),Z2905,Z2905⟩⟩,⟨⟨Z440,(R (R Z4520 u38 38) u102 102),(R (R (R Z7824 u40 40) u99 99) u104 104),Z440⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨Z2323,Z5762,Z2323,Z2323⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6875 u40 40) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z623,Z4960,Z623,Z623⟩,⟨(R u31 Z1554 31),Z5478,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u57 Z2512 57),Z5984,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,(R (R Z7102 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R (R Z7451 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5093 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),Z5591,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,Z6372,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4212 u38 38) u102 102),(R Z7685 u52 52),(R u7 Z304 7)⟩,⟨Z1082,Z5219,Z1082,Z1082⟩,⟨Z2222,Z5694,Z2222,Z2222⟩,⟨(R u57 Z2946 57),Z6708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4568,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u121 Z1276 121),(R Z5418 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2364 62),Z5786,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z6927 u40 40) u104 104),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z658,Z4983,Z658,Z658⟩,⟨Z1650,Z5499,Z1650,Z1650⟩,⟨(R Z2582 u52 52),Z6060,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3509,(R Z7186 u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R (R Z7517 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u90 Z899 90),(R Z5119 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1995 7),Z5610,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),(R Z6444 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4371 u93 93),(R (R Z7741 u28 28) u99 99),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),Z5237,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2256,(R (R Z5720 u38 38) u102 102),Z2256,Z2256⟩,⟨Z3018,(R (R Z6788 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z573 76),Z4651,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨Z2428,Z5826,Z2428,Z2428⟩,⟨Z3335,(R Z6982 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5005 u38 38) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5522 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R (R Z6152 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3608,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,Z7577,(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,(R (R (R Z5145 u38 38) u84 84) u102 102),Z954,Z954⟩,⟨(R u121 Z2123 121),Z5636,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2852,Z6524,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z368 71),Z4424,(R Z7763 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z5258 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2284 76),(R (R Z5739 u38 38) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3060 121),Z6835,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4927,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u90 Z1433 90),(R (R Z5457 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5866,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3386,Z7033,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z5025,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1762,Z1762⟩,⟨(R Z2664 u99 99),Z6232,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3651,(R Z7297 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R Z7404 u99 99),(R u1 Z15 1)⟩,⟨Z799,(R Z5061 u84 84),Z799,Z799⟩,⟨Z1858,(R Z5566 u93 93),Z1858,Z1858⟩,⟨Z2729,Z6320,Z2729,Z2729⟩⟩,⟨⟨Z247,(R (R Z4135 u84 84) u93 93),(R Z7628 u52 52),Z247⟩,⟨Z1053,(R Z5190 u84 84),Z1053,Z1053⟩,⟨(R Z2187 u122 122),Z5672,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2913,(R Z6652 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4532 u38 38) u102 102),(R (R Z7830 u52 52) u99 99),(R (R Z466 u12 12) u26 26)⟩,⟨Z1224,Z5280,Z1224,Z1224⟩,⟨Z2336,Z5768,Z2336,Z2336⟩,⟨(R u62 Z3192 62),Z6888,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z632,(R Z4969 u93 93),Z632,Z632⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5483,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u57 Z2522 57),Z6008,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3469,(R Z7133 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R (R Z7472 u52 52) u99 99),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z5102 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1909,Z5596,Z1909,Z1909⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z317 7),(R Z4314 u93 93),(R (R Z7695 u28 28) u52 52),(R u7 Z317 7)⟩,⟨Z1099,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1099,Z1099⟩,⟨(R Z2239 u99 99),Z5703,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z2956 121),(R (R Z6726 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4594,Z493,Z493⟩,⟨(R u90 Z1322 90),(R Z5422 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 Z2384 126),Z5796,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3303 126),(R Z6936 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z679,Z4987,Z679,Z679⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5509 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2590,(R (R Z6084 u40 40) u104 104),Z2590,Z2590⟩,⟨Z3522,Z7199,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7528 u28 28),(R u65 Z66 65)⟩,⟨(R u90 Z910 90),(R Z5123 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2019 71),Z5618,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R Z6468 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z334,(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7745 u28 28),Z334⟩,⟨(R u7 Z1135 7),Z5241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2272 76),(R (R Z5725 u38 38) u102 102),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3022 57),(R (R Z6801 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4688,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1389 u95 95),Z5441,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2438,Z5833,Z2438,Z2438⟩,⟨Z3353,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5009 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R Z5527 u93 93),Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z6176,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3613,(R (R Z7267 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3923,Z7584,Z160⟩,⟨(R Z967 u84 84),(R Z5150 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2131,Z5645,Z2131,Z2131⟩,⟨Z2858,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z392 1),Z4430,(R Z7767 u28 28),(R u1 Z392 1)⟩,⟨Z1187,(R (R Z5262 u38 38) u102 102),Z1187,Z1187⟩,⟨(R u76 Z2288 76),(R (R Z5744 u38 38) u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4931,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u31 Z1449 31),(R (R Z5461 u38 38) u102 102),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2487,Z5894,Z2487,Z2487⟩,⟨Z3413,Z7055,Z3413,Z3413⟩⟩,⟨⟨Z758,Z5030,Z758,Z758⟩,⟨Z1768,(R Z5545 u93 93),Z1768,Z1768⟩,⟨Z2695,Z6248,Z2695,Z2695⟩,⟨Z3670,Z7304,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R Z7421 u52 52),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),(R Z5065 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5577 u93 93),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2738,Z6336,Z2738,Z2738⟩⟩,⟨⟨Z287,(R Z4162 u84 84),(R Z7649 u28 28),Z287⟩,⟨Z1072,(R (R Z5211 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2196,Z5677,Z2196,Z2196⟩,⟨Z2926,(R Z6668 u52 52),Z2926,Z2926⟩⟩,⟨⟨Z473,(R (R Z4546 u38 38) u102 102),(R Z7838 u52 52),Z473⟩,⟨(R Z1231 u84 84),Z5286,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2345,Z5775,Z2345,Z2345⟩,⟨(R u126 Z3197 126),Z6897,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4973 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5488,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u121 Z2542 121),Z6028,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3488,(R (R Z7163 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7491 u28 28),(R u1 Z36 1)⟩,⟨Z859,(R (R Z5107 u84 84) u93 93),Z859,Z859⟩,⟨(R Z1920 u102 102),(R (R Z5601 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2774 62),Z6408,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4328 u38 38) u102 102),(R (R (R Z7713 u40 40) u99 99) u104 104),(R u71 Z321 71)⟩,⟨Z1105,(R Z5228 u93 93),Z1105,Z1105⟩,⟨Z2243,(R (R Z5711 u38 38) u102 102),Z2243,Z2243⟩,⟨(R u121 Z2960 121),(R (R Z6743 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z519,Z4602,Z519,Z519⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5426 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2396 u102 102),Z5803,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3315 u127 127),(R (R Z6954 u40 40) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z687,Z4992,Z687,Z687⟩,⟨Z1659,(R Z5513 u93 93),Z1659,Z1659⟩,⟨Z2602,Z6108,Z2602,Z2602⟩,⟨Z3534,(R (R Z7222 u40 40) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7549 u99 99),(R u65 Z70 65)⟩,⟨Z922,(R Z5128 u84 84),Z922,Z922⟩,⟨(R u57 Z2086 57),Z5625,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2830 63),(R Z6488 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4391 u93 93),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5245,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2276,(R (R Z5729 u38 38) u102 102),Z2276,Z2276⟩,⟨(R u57 Z3032 57),(R (R Z6813 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1393 u95 95),Z5447,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2451 u127 127),Z5841,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3373,(R Z7000 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5014,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1746,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1746,Z1746⟩,⟨Z2644,Z6192,Z2644,Z2644⟩,⟨Z3620,(R (R Z7283 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4069,(R Z7594 u28 28),(R u76 Z182 76)⟩,⟨Z976,(R Z5158 u84 84),Z976,Z976⟩,⟨Z2157,(R (R Z5655 u38 38) u102 102),Z2157,Z2157⟩,⟨(R Z2873 u127 127),(R (R Z6564 u28 28) u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4478,(R (R Z7803 u40 40) u104 104),(R u65 Z421 65)⟩,⟨Z1197,(R (R Z5266 u38 38) u102 102),Z1197,Z1197⟩,⟨Z2304,(R (R Z5750 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3114,(R Z6847 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z597 76),Z4935,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 Z1461 31),Z5466,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2501 u104 104),Z5942,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3422,Z7064,Z3422,Z3422⟩⟩,⟨⟨Z782,Z5034,Z782,Z782⟩,⟨Z1779,(R Z5549 u93 93),Z1779,Z1779⟩,⟨Z2703,(R Z6268 u99 99),Z2703,Z2703⟩,⟨Z3713,(R Z7354 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R (R Z7446 u28 28) u99 99),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z5071 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5587 u38 38) u102 102),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2745 u61 61),Z6352,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z4195,(R Z7672 u99 99),(R Z296 u102 102)⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨Z2209,Z5688,Z2209,Z2209⟩,⟨(R Z2930 u104 104),(R (R (R Z6684 u40 40) u52 52) u104 104),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u76 Z479 76),Z4556,(R (R Z7845 u40 40) u104 104),(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),Z5780,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3207 126),Z6919,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,(R Z4977 u93 93),Z653,Z653⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z6044,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z7168 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7510 u52 52),(R u1 Z40 1)⟩,⟨Z887,(R (R Z5113 u84 84) u93 93),Z887,Z887⟩,⟨Z1977,(R (R Z5605 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u62 Z2787 62),Z6428,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4347,Z7727,(R u71 Z326 71)⟩,⟨Z1115,(R Z5232 u93 93),Z1115,Z1115⟩,⟨Z2248,(R (R Z5715 u38 38) u102 102),Z2248,Z2248⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6769 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z526 76),Z4616,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u31 Z1353 31),(R (R Z5432 u38 38) u102 102),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2406,Z5814,Z2406,Z2406⟩,⟨Z3322,(R (R Z6966 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z696,Z5000,Z696,Z696⟩,⟨(R u1 Z1675 1),(R Z5517 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2610 u122 122),Z6128,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3550,(R Z7238 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7562 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R (R Z5140 u38 38) u84 84) u102 102),Z940,Z940⟩,⟨(R u121 Z2115 121),Z5629,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2839 63),(R Z6508 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4405 u93 93),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2280,(R (R Z5734 u38 38) u102 102),Z2280,Z2280⟩,⟨(R u121 Z3047 121),Z6828,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4922,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),Z5452,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2461,Z5848,Z2461,Z2461⟩,⟨Z3380,(R (R Z7028 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5018,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1758,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1758,Z1758⟩,⟨(R Z2660 u99 99),(R (R Z6216 u40 40) u104 104),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3644,(R Z7288 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4082,(R (R Z7607 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5167 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2164,(R (R Z5659 u38 38) u102 102),Z2164,Z2164⟩,⟨Z2878,Z6616,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R (R Z7811 u40 40) u104 104),(R u65 Z428 65)⟩,⟨Z1205,Z5271,Z1205,Z1205⟩,⟨(R Z2316 u61 61),Z5757,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3119 u122 122),(R Z6865 u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z609,(R (R Z4955 u38 38) u102 102),Z609,Z609⟩,⟨(R u62 Z1510 62),Z5473,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2505 u104 104),Z5968,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3428,(R Z7075 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z788,Z5042,Z788,Z788⟩,⟨Z1789,(R Z5556 u93 93),Z1789,Z1789⟩,⟨(R Z2714 u84 84),Z6284,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3733,(R Z7359 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36934 ok36934)
