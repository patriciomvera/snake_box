import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s45089 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 102266124582956) (lf 96218610196643) (lf 96218610196643)) (node (lf 696389) (lf 1130494776270176282) (lf 696389) (lf 696389)) (node (lf 61029808136231) (lf 8560036929110215540756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1216014783430770704) (lf 1376296) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1433647) (lf 8043618185729653817398) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 1130514570432561222) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235950) (lf 8781650060673777647638) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985488019) (lf 126458065109076) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550856883) (lf 112163071557696) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 6125039683181291503624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 8191237165519779430438) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805829787) (lf 119857237147676) (lf 10805829787) (lf 10805829787)) (node (lf 1126002723126591642) (lf 1130484879457419272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 5534689831825006821388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 7969885260326791331908) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 117659287601196) (lf 2751782921) (lf 2751782921)) (node (lf 117661570228418) (lf 1130514567882424352) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407143297191) (lf 999880487445594132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 116560312827956) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 8043735279319965663286) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 1130534362850115672) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 8560145018799807512602) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10404368998033204142098) (lf 136354475212896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307680295) (lf 8265096220299510841420) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 6494019600652427411464) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 7969849217236121141290) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225552) (lf 100066832859176) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11732417495893935505438) (lf 1103463281961631756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 7453160222693544607756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522869) (lf 999907975236288582) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2751602697) (lf 3416479) (lf 2751602697) (lf 2751602697)) (node (lf 128104984289417) (lf 8855256909476329340980) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047094341) (lf 1130507971483648042) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 747680006884605974) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 7896071256936496496698) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192781) (lf 5534689829625983565832) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 8560145022098342395936) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 1107989974220062870) (lf 9150566961834990714964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401685) (lf 7305766411889671651336) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 7969876242132420296752) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 9150539916047970631720) (lf 3422871587) (lf 3422871587)) (node (lf 4362592317) (lf 1130491477332590612) (lf 4362592317) (lf 4362592317)) (node (lf 1008928926440472734) (lf 765688907835981836) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227975) (lf 8781695132953935151192) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350187) (lf 8043735278220454035508) (lf 33538393350187) (lf 33538393350187)) (node (lf 12175256455500821782594) (lf 1130531061630828592) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 24294309962) (lf 8781505945485701529622) (lf 24294309962) (lf 24294309962))) (node (node (lf 117110136283283) (lf 123158187999296) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030800529) (lf 117660227125306) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569875) (lf 7231799291609604079624) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7453277330577507614758) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 7527109337371195686940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1405189058732654632) (lf 123159932829786) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136354006221012) (lf 7969885227341442498568) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277083) (lf 891817185193279550) (lf 3277083) (lf 3277083))) (node (node (lf 12148121733) (lf 7822230229749414133804) (lf 12148121733) (lf 12148121733)) (node (lf 5033730115) (lf 1130534358286712852) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095008) (lf 999876089399083020) (lf 123709958095008) (lf 123709958095008)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 127005875314855) (lf 8043645201829859950636) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 1130511268944838682) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643271) (lf 7453277320681902964756) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 7822284278442500816950) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 1130534361642156102) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 7305631313796454940698) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117658348609682) (lf 119861129461846) (lf 117658348609682) (lf 117658348609682)) (node (lf 12550824083) (lf 9150539929242110165056) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 7969714090555602108424) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3113020) (lf 8560199068592405823526) (lf 3113020) (lf 3113020))) (node (node (lf 10671579287) (lf 9150666010240467468316) (lf 10671579287) (lf 10671579287)) (node (lf 4094124077) (lf 1130494775062216712) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 6272559594774731063308) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 7969903274725300846660) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 7046832169) (lf 119858310889516) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575865442498) (lf 1130534359092019232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8781695141208057757862) (lf 6272586621870053474326) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715085) (lf 126455917625396) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8486466144289054965814) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957360) (lf 972862187813601306) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 102815008792731) (lf 136355548954736) (lf 102815008792731) (lf 102815008792731)) (node (lf 65425170161687) (lf 8043744298613848326220) (lf 65425170161687) (lf 65425170161687)) (node (lf 122609976631447) (lf 7969759126551875895304) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 882798990822244394) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454623) (lf 102265856147496) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405487) (lf 1130491476795719692) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913148743045081579550) (lf 7231817308207136849932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277113) (lf 8781623065464292442182) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9664798852) (lf 3539325) (lf 9664798852) (lf 9664798852)) (node (lf 3154485291) (lf 8264979113515059462196) (lf 3154485291) (lf 3154485291)) (node (lf 7046995977) (lf 138000118448170) (lf 7046995977) (lf 7046995977)) (node (lf 8121098345) (lf 6494019608349008805910) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161207443) (lf 112162668904506) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 8855301948771138011194) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 6493920521460625080328) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 891800692518862880) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 8855211860285916020764) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623157) (lf 123159530176596) (lf 8120623157) (lf 8120623157)) (node (lf 8120901719) (lf 8191210127429340741640) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 972874282441506864) (lf 3326223) (lf 3326223))) (node (node (lf 1859747) (lf 117659019165736) (lf 1859747) (lf 1859747)) (node (lf 4362592289) (lf 1130496974890811412) (lf 4362592289) (lf 4362592289)) (node (lf 53332689952801) (lf 8560145011103226118156) (lf 53332689952801) (lf 53332689952801)) (lf 3408201))) (node (node (node (lf 112711552966797) (lf 98967321215016) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351112876580225036) (lf 8043744285419708792884) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 120410416439491) (lf 1130514569895690302) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177901) (lf 7969876227838769135638) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136283269) (lf 1572928) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855301943827497320592) (lf 8486511182484352008250) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257522516036) (lf 7969669054559328321544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130743) (lf 8560081975002093977638) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489035404) (lf 8855274910680699322396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905995) (lf 909801896888844296) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490077) (lf 8781541996272953114686) (lf 3490077) (lf 3490077))) (node (node (lf 98967322116228) (lf 9150395803058917769260) (lf 98967322116228) (lf 98967322116228)) (node (lf 14161584323) (lf 1130496975025029142) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 675621313334919188) (lf 15504007331) (lf 15504007331)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487970) (lf 105564659515436) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 116561454579844) (lf 1130525562596212762) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777063) (lf 7305793440084505690132) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 119858310889516) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150449851752004452406) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097464460) (lf 1130531063375659082) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856716849) (lf 6494001596149522546714) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1753174) (lf 1269787) (lf 1269787)) (node (lf 4094074901) (lf 117660629778496) (lf 4094074901) (lf 4094074901)) (node (lf 52232641372183) (lf 7231871349203642138632) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 1071947978161913894) (lf 1941725) (lf 1941725))) (node (node (lf 14966579351) (lf 8264916056523206393896) (lf 14966579351) (lf 14966579351)) (node (lf 4362575901) (lf 1130511267736879112) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 7305577262904345001996) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 1044942872669454404) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 11342766217) (lf 126455380754476) (lf 11342766217) (lf 11342766217)) (node (lf 4765294601) (lf 1130511269750145062) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 6125039690877872898070) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 102266795671606) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622121) (lf 9150566945342316298294) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714443) (lf 6124949611188743929864) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 8560262112390119358490) (lf 2023669) (lf 2023669))) (node (node (lf 120409073885339) (lf 6862945485923151052828) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 9150593979034708475980) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 7305703361494888349704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 8781541985277836836906) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454609) (lf 8043699242826365239336) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015911309487) (lf 1130507969470382092) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 7010483400919983849484) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 1071967769371213898) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92368641532036) (lf 98966515908636) (lf 92368641532036) (lf 92368641532036)) (node (lf 102816082665643) (lf 7822284277342989189172) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047159817) (lf 1130534359763107882) (lf 7047159817) (lf 7047159817)) (node (lf 136904835915945) (lf 7453277321781414592534) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 8265060181606887161914) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 666607517010395144) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 6494019617145101828134) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397525) (lf 7896017197248293535772) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362510377) (lf 136353669906516) (lf 4362510377) (lf 4362510377)) (node (lf 8120967257) (lf 7453367386077380771848) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 8781623053369664536624) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 9150593959243499175976) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 1103490770289606676) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738332016672) (lf 8560172032700990390284) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342667))) (node (node (node (lf 918828892453732493) (lf 112161460944936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577771) (lf 119858847760436) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860459299010) (lf 1130531062570352702) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584211047) (lf 7969885235038023893014) (lf 7584211047) (lf 7584211047))) (node (node (lf 954862087049461892) (lf 123158993305676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 6125012661583527231496) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028512710705334) (lf 7453340380972290916390) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4228128799) (lf 7822284264148849655836) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051482) (lf 131956428636256) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558297154224275530) (lf 999873890375827464) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244321) (lf 999903577189777470) (lf 3244321) (lf 3244321))) (node (node (lf 30239321546787) (lf 100067101294636) (lf 30239321546787) (lf 30239321546787)) (node (lf 15235342531) (lf 1130512368188047382) (lf 15235342531) (lf 15235342531)) (node (lf 23891607620) (lf 7305604288900155785236) (lf 23891607620) (lf 23891607620)) (lf 3440987)))) (node (node (node (node (lf 1597603) (lf 3260783) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 8265096202707324796972) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511682) (lf 1130496975696117792) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407143526567) (lf 8781532965983954173972) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 1409068) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 8486421108292781178934) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 138004279394384) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792259289136) (lf 747682205907861530) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 7969741112153366380552) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 7305703380186586021930) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 7084369471799921393704) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 1130522262853320712) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8191020978444014092300) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 8781695121958818873412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 7084369478396991160372) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047159879) (lf 1130525563401519142) (lf 7047159879) (lf 7047159879)) (node (lf 66528037642343) (lf 6494001593950499291158) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 126456051843126) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071978770998051014) (lf 7305541231908302716936) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007219) (lf 7969786161343779700768) (lf 2007219) (lf 2007219))) (node (node (lf 981871590655615122) (lf 8855193845887406506012) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855784546461073558) (lf 136353133035596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061472918) (lf 8191147077034557440008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 7969849220534656024624) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453079184) (lf 112161460944936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 864796144299262110) (lf 1130525561656688652) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708973774) (lf 6494001588452941152268) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3350935) (lf 1071975465952673872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887652997286160605188) (lf 112160655638556) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102266259734699) (lf 105565196386356) (lf 102266259734699) (lf 102266259734699)) (node (lf 5167996995) (lf 1130514568956166192) (lf 5167996995) (lf 5167996995)) (node (lf 136355080093864) (lf 7453340372176197894166) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10182981059645083369476) (lf 112163071557696) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132504104607917) (lf 8265096210403906191418) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698602707) (lf 5903633718300100444168) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 765703201487142950) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230805) (lf 7084369465202851627036) (lf 121506572230805) (lf 121506572230805)) (node (lf 1405158271735988264) (lf 123159664394326) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 136904298930389) (lf 8560172030501967134728) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 7969876249829001691198) (lf 3293463) (lf 3293463))) (node (node (lf 12148121763) (lf 9150666016837537234984) (lf 12148121763) (lf 12148121763)) (node (lf 106115624206496) (lf 137998642053140) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179297) (lf 7969885229540465754124) (lf 123710025179297) (lf 123710025179297)) (lf 3178833))) (node (node (node (lf 647185) (lf 123156577386536) (lf 647185) (lf 647185)) (node (lf 15906250925) (lf 136351522422836) (lf 15906250925) (lf 15906250925)) (node (lf 44535388921869) (lf 138001863278660) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 1044917583902015510) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1252047977422446610) (lf 1671244) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12282405043) (lf 8043699256020504772672) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 7305604282303086018568) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264484952) (lf 7305793449980110340134) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8560262102494514708488) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 8560262132181328658494) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794660253730) (lf 8043618180232095678508) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1613893) (lf 1130525562327777302) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 7010483405318030360596) (lf 61029942616135) (lf 61029942616135)) (lf 3244383))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 7527136367765052981292) (lf 100616656707747) (lf 100616656707747)) (node (lf 5704884293) (lf 1130496975293464602) (lf 5704884293) (lf 5704884293)) (node (lf 13208400242012188368966) (lf 6494019607249497178132) (lf 13208400242012188368966) (lf 13208400242012188368966))) (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 8486340043499488362550) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 138001997496390) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 6125039693076896153626) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782145171) (lf 131955623329876) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 7896161332227578953792) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 7231844327605877866504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905574121688) (lf 8560172046994641551398) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10805829783) (lf 123155772080156) (lf 10805829783) (lf 10805829783)) (node (lf 9224227823600260169882) (lf 1130485978969063432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 5682263784414951669772) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 8191246189211708604484) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 8265123224305089069100) (lf 7046766631) (lf 7046766631)) (node (lf 126457663250626) (lf 137999447359520) (lf 126457663250626) (lf 126457663250626)) (node (lf 135805189808295) (lf 1044916484390387732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 117659824472116) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 9150539923744552026166) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 1130531064717836382) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990184) (lf 7969876230037792391194) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10404369013426501156891) (lf 1835104) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638307680279) (lf 8486457149184428113996) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 7231889363602151653384) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 8560145027595900534826) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516209168) (lf 8043618178033072422952) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 11732417495893667069982) (lf 1130484879725854732) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 675616915288408076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178809) (lf 1044943972181082182) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188972292932182020) (lf 3441021) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1044931881915957384) (lf 100067638165556) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436383241) (lf 1130511270018580522) (lf 5436383241) (lf 5436383241)) (node (lf 991337) (lf 7969741119849947774998) (lf 991337) (lf 991337))) (node (node (lf 14161191059) (lf 136351656640566) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645356941328) (lf 8043645209526441345082) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 7584096337) (lf 5682263782215928414216) (lf 7584096337) (lf 7584096337)) (node (lf 2056419) (lf 7305793446681575456800) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 119860995244116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 7453340364479616499720) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 891809488611885104) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 116559507521576) (lf 1368227) (lf 1368227)) (node (lf 35738356260913) (lf 1103473178103300116) (lf 35738356260913) (lf 35738356260913)) (node (lf 1004422578034032798) (lf 792710505600253964) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260743) (lf 8781695136252470034526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 8265096207105371308084) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 1130534360165761072) (lf 113813212455107) (lf 113813212455107)) (node (lf 24294309930) (lf 7305793441184017317910) (lf 24294309930) (lf 24294309930))) (node (node (lf 99516339626117) (lf 126456722931776) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 8265123232001670463546) (lf 132504104607889) (lf 132504104607889)) (node (lf 8043744303020015894674) (lf 7305586267904576503816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 792724799251415078) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084564) (lf 7822257242551085383708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1531963) (lf 8855473103149164445786) (lf 1531963) (lf 1531963)) (node (lf 136354476007638) (lf 8191246156226359771144) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293467) (lf 7969885257028256448574) (lf 3293467) (lf 3293467))) (node (node (lf 810742502202294404) (lf 7896017206044386557996) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 5033746499) (lf 1130488178931875862) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062240) (lf 1044912086343876620) (lf 123709958062240) (lf 123709958062240)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 8486367059599694495788) (lf 127005875298467) (lf 127005875298467)) (node (lf 116561924366530) (lf 1130512368456482842) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608643239) (lf 8560081965106489327636) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 112161729380396) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 7896071254737473241142) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097464516) (lf 138002265931850) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 7969714100451206758426) (lf 1974385) (lf 1974385))) (node (node (lf 117659959222418) (lf 123159664394326) (lf 117659959222418) (lf 117659959222418)) (node (lf 6863008549520194945170) (lf 116561118134336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8560009900915381501960) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 972868784883367974) (lf 2056429) (lf 2056429))) (node (node (lf 12819095707) (lf 131951865233436) (lf 12819095707) (lf 12819095707)) (node (lf 4094124061) (lf 1130496974085505032) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 6493920523659648335884) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 8560199085085080240196) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 8855446056262632734764) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436399685) (lf 1130496976098770982) (lf 5436399685) (lf 5436399685)) (node (lf 9076843046387410583718) (lf 6493947550754970746902) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 131953475846196) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 5534653800828964536328) (lf 7449862223) (lf 7449862223)) (node (lf 132506990739632) (lf 999883785980477466) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 120407194837147) (lf 1966192) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 117661435084876) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 8560054936911655288840) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 8560172049193664806954) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893777) (lf 105564391079976) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405471) (lf 1130494775330652172) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195735) (lf 7305604284502109274124) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309881) (lf 8781695123058330501190) (lf 3309881) (lf 3309881)))) (node (node (node (lf 92368641532036) (lf 3383707) (lf 92368641532036) (lf 92368641532036)) (node (lf 3959791659) (lf 9150422829054728552500) (lf 3959791659) (lf 3959791659)) (node (lf 7047159889) (lf 1130522265135022122) (lf 7047159889) (lf 7047159889)) (node (lf 8121032745) (lf 7010528442413815775254) (lf 8121032745) (lf 8121032745))) (node (node (lf 12013756563) (lf 116560715481146) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 7231790284410349322248) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 999887084515360800) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362526761) (lf 126458065109076) (lf 4362526761) (lf 4362526761)) (node (lf 6510288981) (lf 8560145008904202862600) (lf 6510288981) (lf 6510288981)) (node (lf 3195157) (lf 1044931877553176624) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 9150566937645734903848) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 1103478675661520916) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 7453367388276404027404) (lf 53332287299617) (lf 53332287299617)) (lf 3490121))) (node (node (node (lf 774704907479523460) (lf 100066832859176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351112876781576204) (lf 8486466143189543338036) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 981897982156300482) (lf 138001460625470) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 8560172038198548529174) (lf 15906480301) (lf 15906480301))) (node (node (lf 810733704834072708) (lf 116561923440716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497287824) (lf 8855446063959214129210) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531272257522515988) (lf 8559964864919107715080) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 8781442903887011250214) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 9150422815860589019164) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 8855473106447699329120) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 7969903241739952013320) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522845) (lf 7969903271426765963326) (lf 3522845) (lf 3522845))) (node (node (lf 98967590551684) (lf 98967589650476) (lf 98967590551684) (lf 98967590551684)) (node (lf 15235326147) (lf 1130500273559961622) (lf 15235326147) (lf 15235326147)) (node (lf 126459072495778) (lf 6125012668180596998164) (lf 126459072495778) (lf 126459072495778)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999074) (lf 7822338316140471222316) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 116561924366468) (lf 1130531060154433562) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805324288199) (lf 7453367392674450538516) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140957193) (lf 126455380754476) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 1130534361910591562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 7010510430214329516058) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 32437673631771) (lf 123159932829786) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387141674136125460) (lf 9150566950839874437184) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 103367511432038939215151174) (lf 7305658325498614562824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 137455329968348) (lf 8191327237512327004198) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14966841503) (lf 94569274638376) (lf 14966841503) (lf 14966841503)) (node (lf 4094074925) (lf 1130512367248523272) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 7453151215494289850380) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 8191327254005001420868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 15637749927) (lf 9150666019036560490540) (lf 15637749927) (lf 15637749927)) (node (lf 5973352519) (lf 1130512369261789222) (lf 5973352519) (lf 5973352519)) (node (lf 7584161895) (lf 6493974572352735019030) (lf 7584161895) (lf 7584161895))) (node (node (lf 792721505079361672) (lf 105565330604086) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416605737) (lf 119858981978166) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 6493884492663606050824) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 7231871362397781671968) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 7527028272577902870556) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 8855473095452583051340) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 7453277314084833198088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 8560262121186212380714) (lf 3293449) (lf 3293449))) (node (node (lf 864779649745649808) (lf 8265060171711282511912) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911309471) (lf 1130512367516958732) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162911) (lf 7231844329804901122060) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 8560289160376162697290) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 8043645206227906461748) (lf 102816082649251) (lf 102816082649251)) (node (lf 12101532535098593296452) (lf 1130507971886301232) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136905372803241) (lf 8781442895090918227990) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390276241) (lf 8486421110491804434490) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 8559955857719852957704) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 7010528451209908797478) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397517) (lf 8264952078723155656732) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705077) (lf 8855419057754612645974) (lf 8120705077) (lf 8120705077)) (node (lf 123709622509781) (lf 882780299124572168) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211543) (lf 7305793463174249873470) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 123156577386536) (lf 15235113123) (lf 15235113123)) (node (lf 106115624206496) (lf 1130512368053829652) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401054597152) (lf 8781532961585907662860) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391821))) (node (node (node (lf 918828892453707908) (lf 116559507521576) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611234445) (lf 123157382692916) (lf 11611234445) (lf 11611234445)) (node (lf 119860593516738) (lf 1130534361105285182) (lf 119860593516738) (lf 119860593516738)) (node (lf 7584211023) (lf 909809593470238742) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087519248516) (lf 126457528238156) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959873587) (lf 131953878499386) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 6272586614173472079880) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 7969849215037097885734) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 8043645193033766928412) (lf 6375612447) (lf 6375612447)) (node (lf 11584825526706189451290) (lf 136354475212896) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558297154224275482) (lf 1044909887320621064) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 1044939574134571070) (lf 3277089) (lf 3277089))) (node (node (lf 30239724216359) (lf 7084387488397454164012) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161633475) (lf 1130514567211335702) (lf 14161633475) (lf 14161633475)) (node (lf 2916420) (lf 693635711844433940) (lf 2916420) (lf 2916420)) (lf 3473755)))) (node (node (node (node (lf 106663500726404) (lf 3285391) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288670247) (lf 9150539918246993887276) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 1130500274231050272) (lf 118211393151171) (lf 118211393151171)) (node (lf 127008828350631) (lf 891794095449096212) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 102266661453876) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 9150503894947532996662) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 138004682096720) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107241) (lf 7305703371390492999706) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738740763) (lf 1785946) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309031) (lf 9150666030031676768320) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 8191102041038283653128) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619))) (node (node (lf 10625612834976808796176) (lf 7527091329569755938856) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244535) (lf 1130525561388253192) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 8559955859918876213260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326257) (lf 8560199086184591867974) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 11879653513) (lf 7527091336166825705524) (lf 11879653513) (lf 11879653513)) (node (lf 5973270537) (lf 1130531060959739942) (lf 5973270537) (lf 5973270537)) (node (lf 7584161895) (lf 7231871356900223533078) (lf 7584161895) (lf 7584161895))) (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 131953610063926) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7583965263) (lf 7453115184498247565320) (lf 7583965263) (lf 7583965263)) (node (lf 2056439) (lf 8191147090228696973344) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952629915) (lf 6715389547731715719196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1107989974220161190) (lf 8043744303011894837332) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 8560081958509419560968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 8560145030894435418160) (lf 3260685) (lf 3260685))) (node (node (lf 1008911880453062800) (lf 7896161319033439420456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 864796144030826654) (lf 1130534357749841932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265145767599913156766) (lf 7231871351402665394188) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 1044957166320730192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797112474236461060) (lf 116558702215196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 102266125508770) (lf 9150503893848021368884) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107537483) (lf 138000521101360) (lf 6107537483) (lf 6107537483)) (node (lf 1117024664621465768) (lf 7969849206241004863510) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10182981059645553156100) (lf 116561118134336) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 132503030833297) (lf 9150539925943575281722) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 6124994647185017716744) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 8560054953404329705510) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 7527091322972686172188) (lf 88521223348365) (lf 88521223348365)) (node (lf 11511308769138041061416) (lf 126458199326806) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1117015867454570708) (lf 8781532959386884407304) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162395) (lf 8191237178713918963774) (lf 3162395) (lf 3162395))) (node (node (lf 12148121769) (lf 131952670539816) (lf 12148121769) (lf 12148121769)) (node (lf 12953452704) (lf 1103500665894404116) (lf 12953452704) (lf 12953452704)) (node (lf 123709890961569) (lf 8191246158425383026700) (lf 123709890961569) (lf 123709890961569)) (lf 3244369))) (node (node (node (lf 385055) (lf 126455112319016) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 7084387493895012302902) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1130522266879852612) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058063) (lf 1071939182068891670) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1252047979033059346) (lf 117661971955796) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12550840499) (lf 8265060184905422045248) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237781) (lf 693629114774667272) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775456473) (lf 7453367402570055188518) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 1126004372998078634) (lf 136355548954736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 8781623031379431981064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 8781623061066245931070) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912192706764834) (lf 8486340038001930223660) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5704818755) (lf 1130531059885998102) (lf 5704818755) (lf 5704818755)) (node (lf 61029942616103) (lf 7231844334202947633172) (lf 61029942616103) (lf 61029942616103)) (lf 3277151))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 7822284272944942678060) (lf 127004935774371) (lf 127004935774371)) (node (lf 5704818693) (lf 1130500273828397082) (lf 5704818693) (lf 5704818693)) (node (lf 13208400238713586106406) (lf 8560054943508725055508) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (node (lf 130305886871693) (lf 1130525565549002822) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436039342) (lf 7010483408616565243930) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8043735284817523802176) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 7305631303900850290696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056411) (lf 891803991053746214) (lf 2056411) (lf 2056411))) (node (node (lf 12819112095) (lf 9150620974244193681436) (lf 12819112095) (lf 12819112095)) (node (lf 4362575931) (lf 1130488177992351752) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956382669815962) (lf 5903624713299868942348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 8560181070686570725444) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 8855419034664868462636) (lf 57727112241161) (lf 57727112241161)) (node (lf 126458200121538) (lf 1130525562998865952) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266394310) (lf 8191327227616722354196) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 119858847760436) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1130534363252768862) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919587504) (lf 8560172040397571784730) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10404369013426501148690) (lf 131956831289446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638307581975) (lf 9150539935839179931724) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 7305676339897124077576) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 8781505956480817807402) (lf 3416479) (lf 3416479))) (node (node (lf 106113677910173) (lf 8264979106917989695528) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732412989545260630046) (lf 1130485979237498892) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 6125012663782550487052) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211577) (lf 8191327255104513048646) (lf 3211577) (lf 3211577)))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 7822257255745224917044) (lf 1400875) (lf 1400875)) (node (lf 7047159877) (lf 1130512369530224682) (lf 7047159877) (lf 7047159877)) (node (lf 8121032745) (lf 8191102048734865047574) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403111059) (lf 1490998) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 8265006138411358617658) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510223377) (lf 5903624711100845686792) (lf 6510223377) (lf 6510223377)) (node (lf 2056403) (lf 882793493264105504) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 7895981168451274506268) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362526773) (lf 8855446078252865290324) (lf 4362526773) (lf 4362526773)) (node (lf 6510288983) (lf 855758701360300040) (lf 6510288983) (lf 6510288983)) (node (lf 3260687) (lf 7969885249331675054128) (lf 3260687) (lf 3260687))) (node (node (lf 1400995) (lf 8043744278822639026216) (lf 1400995) (lf 1400995)) (node (lf 35738356260897) (lf 1130494775867523092) (lf 35738356260897) (lf 35738356260897)) (node (lf 1843297) (lf 7231979437793722482700) (lf 1843297) (lf 1843297)) (lf 3293511))) (node (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351112876781576234) (lf 9150539922645040398388) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 120410416455883) (lf 1130511271360757822) (lf 120410416455883) (lf 120410416455883)) (node (lf 24294015018) (lf 7453367393773962166294) (lf 24294015018) (lf 24294015018))) (node (node (lf 117108525670533) (lf 131954281152576) (lf 117108525670533) (lf 117108525670533)) (node (lf 7084346957107568115856) (lf 9150566947541339553850) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1744981) (lf 7453160220494521352200) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 7969786164642314584102) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489084556) (lf 8043618171436002656284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638710399003) (lf 126458467762266) (lf 34638710399003) (lf 34638710399003)) (node (lf 136354476007636) (lf 8560181037701221892104) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326235) (lf 8191246185913173721150) (lf 3326235) (lf 3326235))) (node (node (lf 98967590600866) (lf 8043591158634331406380) (lf 98967590600866) (lf 98967590600866)) (node (lf 13356277955) (lf 1130491477466808342) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844512) (lf 8560262104693537964044) (lf 123709823844512) (lf 123709823844512)) (lf 3473749)))) (node (node (node (node (lf 1161964990027153412) (lf 3506533) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 127005875364007) (lf 8855301941074556616748) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 1130514567479771162) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726957799) (lf 8781442893991406600212) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8043645207327418089526) (lf 4228243499) (lf 4228243499)) (node (lf 990904631520952460) (lf 1130522267282505802) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 8191075029336124031002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117659959279767) (lf 131955757547606) (lf 117659959279767) (lf 117659959279767)) (node (lf 1482805) (lf 8043744292016778559552) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 6272640657369000624136) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056413) (lf 999890383050244134) (lf 2056413) (lf 2056413))) (node (node (lf 14966579355) (lf 136349911810076) (lf 14966579355) (lf 14966579355)) (node (lf 4362575925) (lf 1130500272620437512) (lf 4362575925) (lf 4362575925)) (node (lf 14832853149) (lf 7010429357724455305228) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 972885277557784644) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 123156845821996) (lf 7046766601) (lf 7046766601)) (node (lf 5973270597) (lf 1130500274633703462) (lf 5973270597) (lf 5973270597)) (node (lf 9076870068535266164902) (lf 7010456384819777716246) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715081) (lf 136351522422836) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 8486484158687564480566) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 5682227753418909384712) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 1044919782925271066) (lf 974931) (lf 974931))) (node (node (lf 102814874558611) (lf 2031736) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 9150566957436944203852) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068487) (lf 8781415865796572561416) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 891806190077001770) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938193) (lf 7822338313941447966760) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691372719) (lf 1130496974353940492) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 7969687071156861091852) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359035) (lf 999910174259544138) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11275411588) (lf 92369446043676) (lf 11275411588) (lf 11275411588)) (node (lf 3959808043) (lf 102266661453876) (lf 3959808043) (lf 3959808043)) (node (lf 5973352457) (lf 1130525563669954602) (lf 5973352457) (lf 5973352457)) (node (lf 136905372803303) (lf 7453250300183650320406) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849705) (lf 7822338323837052616762) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107603027) (lf 7305577260705321746440) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 1044923081460154400) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 94568469331996) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705079) (lf 9150666041026793046100) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769429) (lf 8781505937789120135176) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 8191327243009885143088) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 119858042454056) (lf 12013854883) (lf 12013854883)) (node (lf 4362575921) (lf 1130500273425743892) (lf 4362575921) (lf 4362575921)) (node (lf 1585320401457315920) (lf 882782498147827724) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211))) (node (node (node (lf 918820095555379332) (lf 102265856147496) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (node (lf 113263389532354) (lf 1130522266477199422) (lf 113263389532354) (lf 113263389532354)) (node (lf 131957301805228) (lf 8781532967083465801750) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 954848892909928580) (lf 117661435084876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 8781325793804024987656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 7231979452087373643814) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 102265050841116) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 126458870415456) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 8560199052099731406856) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 8560199081786545356862) (lf 3178785) (lf 3178785))) (node (node (lf 98967590600836) (lf 6863008545114027376684) (lf 98967590600836) (lf 98967590600836)) (node (lf 13624729795) (lf 1130507970141470742) (lf 13624729795) (lf 13624729795)) (node (lf 23891607620) (lf 7010456383720266088468) (lf 23891607620) (lf 23891607620)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 1035927981531660455) (lf 9150503889449974857772) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630279) (lf 1130534358689366042) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 882786896194338836) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 131952938975276) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097415308) (lf 138003205521488) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662138960) (lf 7231871359099246788634) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 32437539397651) (lf 126458467762266) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170901) (lf 119859653066816) (lf 12148170901) (lf 12148170901)) (node (lf 122610110882003) (lf 7453232278088559411208) (lf 122610110882003) (lf 122610110882003)) (node (lf 3187075) (lf 8560262118987189125158) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094074909) (lf 1130514566271811592) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 666609716033650700) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 8560262135479863541828) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 97318121824393) (lf 131952938975276) (lf 97318121824393) (lf 97318121824393)) (node (lf 7047094343) (lf 1130514568285077542) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 8191075027137100775446) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 112162400469046) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 123157516910646) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040714439) (lf 7010393326728413020168) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 747685504442744864) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 8043537106642709839900) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 126457528238156) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 792708306576998408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 8560289142783976652842) (lf 3178765) (lf 3178765))) (node (node (lf 1008894837821505680) (lf 8855355982071061905448) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 864796144299327662) (lf 1130514566540247052) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245099727) (lf 7305631306099873546252) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277119) (lf 999917870841004112) (lf 3277119) (lf 3277119)))) (node (node (node (lf 24740152582149) (lf 102265050841116) (lf 24740152582149) (lf 24740152582149)) (node (lf 837765199746654370) (lf 8855301945472603127860) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1663051) (lf 1130511270421233712) (lf 1663051) (lf 1663051)) (node (lf 136355549880550) (lf 7231979443291280621590) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10182836931262867980292) (lf 136351925076026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833321) (lf 8855355991966666555450) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916739) (lf 8781316786604770230280) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 7231889380094826070054) (lf 2007221) (lf 2007221))) (node (node (lf 121506840682651) (lf 9150395794262824747036) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120606761) (lf 119861129461846) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043093) (lf 7969876220142187741192) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 7453367415764194721854) (lf 3227927) (lf 3227927))) (node (node (lf 11611218083) (lf 9150620980841263448104) (lf 11611218083) (lf 11611218083)) (node (lf 12953567408) (lf 1130514567077117972) (lf 12953567408) (lf 12953567408)) (node (lf 123710025212121) (lf 7453376395475658784780) (lf 123710025212121) (lf 123710025212121)) (lf 3457357))) (node (node (node (lf 253969) (lf 117659019165736) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 972859988790345750) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 131955086458956) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (node (lf 121510330785941) (lf 6493947543058389352456) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147497) (lf 8191210143922015158310) (lf 8121147497) (lf 8121147497))) (node (node (lf 2080595991) (lf 105563585773596) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 9150666050922397696102) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 1071931485487497224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293473) (lf 1071961172301447230) (lf 3293473) (lf 3293473))) (node (node (lf 56628540153895) (lf 7527109346167288709164) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235375299) (lf 137998776270870) (lf 15235375299) (lf 15235375299)) (node (lf 23891607620) (lf 7969687075554907602964) (lf 23891607620) (lf 23891607620)) (lf 3490139)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044291) (lf 1130507970812559392) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 7969885233938512265236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 105565196386356) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 112162400469046) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 1103509466550960216) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 8191147086930162090010) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738707987) (lf 126458870415456) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309015) (lf 131954281152576) (lf 4228309015) (lf 4228309015)) (node (lf 135804653084887) (lf 8560036922513145774088) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260675) (lf 7231979454286396899370) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164884652048) (lf 7896026211044618059816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356244527) (lf 1130531058946473992) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 8781316788803793485836) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 8781560015069509140550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 7822239241346715402292) (lf 15637815465) (lf 15637815465)) (node (lf 7047012361) (lf 1130534359494672422) (lf 7047012361) (lf 7047012361)) (node (lf 8121098345) (lf 7305658333195195957270) (lf 8121098345) (lf 8121098345))) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 136351656640566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510223437) (lf 630578719991365640) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 7231979448788838760480) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403986) (lf 6862963500321660567580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1107989974220161174) (lf 8265105231896812109908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 8781442887394336833544) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7305793455477668479024) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 8043735271623384268840) (lf 1335331) (lf 1335331)) (node (lf 860289795624386718) (lf 1130485979774369812) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973726) (lf 747674509326467084) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162439) (lf 1071978764487606352) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102266259726498) (lf 112162266251316) (lf 102266259726498) (lf 102266259726498)) (node (lf 6107553867) (lf 1130522265537675312) (lf 6107553867) (lf 6107553867)) (node (lf 136355549880488) (lf 8191210135125922136086) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751733905) (lf 116560715481146) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134419) (lf 6272568599774962565128) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7231916401692590342182) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682645) (lf 100066027552796) (lf 121506840682645) (lf 121506840682645)) (node (lf 1405189058732671028) (lf 131955757547606) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123159866687700) (lf 7453376393276635529224) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195163) (lf 8560172060188781084734) (lf 3195163) (lf 3195163))) (node (node (lf 11611218053) (lf 136350717116456) (lf 11611218053) (lf 11611218053)) (node (lf 1597507) (lf 1130522263658627092) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 7969903243938975268876) (lf 123709958095064) (lf 123709958095064)) (lf 3342673))) (node (node (node (lf 647199) (lf 131952670539816) (lf 647199) (lf 647199)) (node (lf 15906218125) (lf 7527109351664846848054) (lf 15906218125) (lf 15906218125)) (node (lf 44535388872717) (lf 1130525565414785092) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 8560262110191096102934) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1252047979033116695) (lf 119860995244116) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12148170915) (lf 8855355995265201438784) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 7969687068957837836296) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437736) (lf 882796791798988838) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6375596055) (lf 117658213859356) (lf 6375596055) (lf 6375596055)) (node (lf 1126004372998078618) (lf 1130480481410842632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675210) (lf 8560289124092278980616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 8781695118660283990078) (lf 3227943) (lf 3227943))) (node (node (lf 10847144912193109426215) (lf 8855274919476792344620) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5704884293) (lf 1130534358420930582) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 7305631310497920057364) (lf 57731273252903) (lf 57731273252903)) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 7896071249239915102252) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289283) (lf 1130507970409906202) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777123) (lf 7231916391796985692180) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 102266124582956) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 7527136373262611120182) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 1130531063107223622) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317645164718) (lf 7231844337501482516506) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 100066162565266) (lf 1736788) (lf 100066162565266) (lf 100066162565266)) (node (lf 12550824099) (lf 8855392024062220468288) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 720650712538939400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 7969885243834116915238) (lf 2056379) (lf 2056379))) (node (node (lf 14966595743) (lf 126454307012636) (lf 14966595743) (lf 14966595743)) (node (lf 4094124085) (lf 1130491476527284232) (lf 4094124085) (lf 4094124085)) (node (lf 15101305051) (lf 6124985642184786214924) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 8781541999571487998020) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 3288670217) (lf 9150566939844758159404) (lf 3288670217) (lf 3288670217)) (node (lf 126458200178887) (lf 1130531060557086752) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076870068535266394278) (lf 6125012669280108625942) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731940489) (lf 123157382692916) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8043744286519220420662) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1130534363923857512) (lf 6375989319) (lf 6375989319)) (node (lf 132507124990128) (lf 7969885237237047148570) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 87421711769747) (lf 1884262) (lf 87421711769747) (lf 87421711769747)) (node (lf 65425170161703) (lf 116561923440716) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631495) (lf 765686708812726280) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 7305793452179133595690) (lf 3482023) (lf 3482023))) (node (node (lf 123705863954589) (lf 8855274917277769089064) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405495) (lf 1130488178260787212) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393488019486) (lf 7010456379322219577356) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227961) (lf 8560262136579375169606) (lf 3227961) (lf 3227961)))) (node (node (node (lf 92368641532036) (lf 3506557) (lf 92368641532036) (lf 92368641532036)) (node (lf 32438747504683) (lf 7896044232040197341236) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973254153) (lf 1130514568553513002) (lf 5973254153) (lf 5973254153)) (node (lf 860201) (lf 8781397859094644441110) (lf 860201) (lf 860201))) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 8486367067296275890234) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298487312) (lf 6272559592575707807752) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056371) (lf 8560172043696106668064) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477275) (lf 8043555121041219354652) (lf 33537319477275) (lf 33537319477275)) (node (lf 3691421737) (lf 9150593983432754987092) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769431) (lf 7969849198544423469064) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 8781541988576371720240) (lf 3293455) (lf 3293455))) (node (node (lf 1466531) (lf 8855401018067335692328) (lf 1466531) (lf 1466531)) (node (lf 4362592305) (lf 1103475377126588436) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 8191210129628363997196) (lf 53332690018385) (lf 53332690018385)) (lf 3342663))) (node (node (node (lf 112710479093893) (lf 1277980) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068316686594672508940) (lf 116560312827956) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 120410282221763) (lf 1130512370872401982) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 882787995705966614) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136348821) (lf 136352327729216) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855234388183685070992) (lf 119859250413626) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 46734814781461) (lf 675614716265152520) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 8191147093527231856678) (lf 16712130775) (lf 16712130775))) (node (node (lf 990878240020267148) (lf 8264979100320919928860) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 33539064422427) (lf 131956025983066) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 8781541966586139164680) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 8560181067388035842110) (lf 3391773) (lf 3391773))) (node (node (lf 94569275605124) (lf 8855247897879028072492) (lf 94569275605124) (lf 94569275605124)) (node (lf 13624713411) (lf 1130494776001740822) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7305586274501646270484) (lf 15504007363) (lf 15504007363)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 819750800968704162) (lf 9150449846254446313516) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 112163408068740) (lf 137999044706330) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777095) (lf 8781505944386189901844) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113261375897744) (lf 117659287601196) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468971) (lf 8486367065097252634678) (lf 7449468971) (lf 7449468971)) (node (lf 1062962225558880396) (lf 1130525565817438282) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 8560009910810986151962) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870386419851410) (lf 136353804124246) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3557187605) (lf 8486466149786613104704) (lf 3557187605) (lf 3557187605)) (node (lf 65427317907527) (lf 6494001586253917896712) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007277) (lf 1044926379995037734) (lf 2007277) (lf 2007277))) (node (node (lf 12819095703) (lf 6862963506918730334248) (lf 12819095703) (lf 12819095703)) (node (lf 4362575917) (lf 1130507969201946632) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 7231790286609372577804) (lf 15101305045) (lf 15101305045)) (node (lf 3522861) (lf 999906875724660804) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 11879653543) (lf 8855473077860397006892) (lf 11879653543) (lf 11879653543)) (node (lf 7047012421) (lf 1130507971215212582) (lf 7047012421) (lf 7047012421)) (node (lf 9076870067985174806694) (lf 8191048005539336503318) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456905) (lf 1474612) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688749) (lf 8855419040162426601526) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966972619) (lf 5903588682303826657288) (lf 14966972619) (lf 14966972619)) (node (lf 203417570656306) (lf 1071941381092147226) (lf 203417570656306) (lf 203417570656306))) (node (node (lf 120407060603027) (lf 6346436651858344083484) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 119860458373196) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 7231916385199915925512) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 8560181056392919564330) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 7896125290236420390952) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691372703) (lf 1130500272888872972) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 6125039685380314759180) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473723) (lf 1044946171204337738) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11275468937) (lf 94568469331996) (lf 11275468937) (lf 11275468937)) (node (lf 10994520702001000833058) (lf 7527136372163099492404) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 7047094281) (lf 1130531061228175402) (lf 7047094281) (lf 7047094281)) (node (lf 132506789404841) (lf 7305703369191469744150) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7748434236364146507923) (lf 119859250413626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 8043699252721969889338) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 7453151213295266594824) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 8560262115688654241824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478020867438799962132) (lf 7822230220953321111580) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120623145) (lf 131955623329876) (lf 8120623145) (lf 8120623145)) (node (lf 8120901717) (lf 7305793433487435923464) (lf 8120901717) (lf 8120901717)) (node (lf 3277077) (lf 8560262124484747264048) (lf 3277077) (lf 3277077))) (node (node (lf 15235080355) (lf 8855446054063609479208) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 1130507970007253012) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315872) (lf 7969876222341210996748) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293515))) (node (node (node (lf 918828891648401540) (lf 105564391079976) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 8855419039062914973748) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860593524939) (lf 1130525565012131902) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 891795194960723990) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248530) (lf 119860458373196) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421747) (lf 8855473085556978401338) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 5903651732698609958920) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 7305766428382346068006) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 7527136358968959959068) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051498) (lf 9150666047623862812768) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 50033349713947) (lf 972852292208951304) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 972881979022901310) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 1130511268676403222) (lf 14161600707) (lf 14161600707)) (node (lf 2916456) (lf 7231817312605183361044) (lf 2916456) (lf 2916456)) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 7896161321232462676012) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6912925767) (lf 1130494776672829472) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526599) (lf 7969876226739257507860) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8043699250522946633782) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 138003608223824) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138928) (lf 7453232287984164061210) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 50029725442067) (lf 131956025983066) (lf 50029725442067) (lf 50029725442067)) (node (lf 134152566751380) (lf 123158187999296) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748167) (lf 747672310303211528) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 8781695105466144456742) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 6863008542915004121128) (lf 1318945) (lf 1318945)) (node (lf 4094009373) (lf 137997836746760) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 7969660049559096819724) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 8781623064364780814404) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 136350985551916) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436399625) (lf 137999850012710) (lf 5436399625) (lf 5436399625)) (node (lf 860263) (lf 6272640665065582018582) (lf 860263) (lf 860263))) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 8855473083357955145782) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 7231754255613330292744) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 7305703374689027883040) (lf 2007251) (lf 2007251))) (node (node (lf 837756402579759250) (lf 8264898035527627112476) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135801968320663) (lf 9150666036628746534988) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 7969786148149640167432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 7231979457584931782704) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079196) (lf 9150503887250951602216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 864796144299327646) (lf 137998105182220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610245099679) (lf 7969714092754625363980) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309887) (lf 1044953867785797712) (lf 3309887) (lf 3309887)))) (node (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (node (lf 95669055742114) (lf 9150449850652492824628) (lf 95669055742114) (lf 95669055742114)) (node (lf 50032947060803) (lf 1130512369932877872) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957033582760) (lf 7305766419586253045782) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10182981046450943836164) (lf 1523770) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 9150503897146556252218) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 5682272789415183171592) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7453250308979743342630) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 6863008536317934354460) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120705065) (lf 9150593984532266614870) (lf 8120705065) (lf 8120705065)) (node (lf 136904298930391) (lf 8191237149027105013768) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 882809985938522174) (lf 3277079) (lf 3277079))) (node (node (lf 12148088995) (lf 126455112319016) (lf 12148088995) (lf 12148088995)) (node (lf 12953567392) (lf 134700107169812) (lf 12953567392) (lf 12953567392)) (node (lf 123710025212065) (lf 891789697402585100) (lf 123710025212065) (lf 123710025212065)) (lf 3490125))) (node (node (node (lf 385041) (lf 119858042454056) (lf 385041) (lf 385041)) (node (lf 11879686285) (lf 131953475846196) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 1130514570298343492) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 999881586957221910) (lf 7449927759) (lf 7449927759))) (node (node (lf 1252030385236402194) (lf 136353133035596) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3691405331) (lf 7822338327135587500096) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 7010456377123196321800) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 8781505954281794551846) (lf 8121032793) (lf 8121032793))) (node (node (lf 4228112411) (lf 9150503880653881835548) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 131956831289446) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 8191327221019652587528) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326241) (lf 8191327250706466537534) (lf 3326241) (lf 3326241))) (node (node (lf 10846928735012546469922) (lf 7822257251347178405932) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8338874188302428700867) (lf 1130522263792844822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455)) (lf 3211615)))) (node (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 8043744281021662281772) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023109831) (lf 1130512368859136032) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 909808493958610964) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 112162266251316) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 7896161326730020814902) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 1130531064315183192) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 8191210137324945391642) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10404224882845128286226) (lf 131956428636256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691307031) (lf 136352327729216) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 8781397851398063046664) (lf 122610110881943) (lf 122610110881943)) (node (lf 3285391) (lf 7453340383171314171946) (lf 3285391) (lf 3285391))) (node (node (lf 87046201075363972919820304) (lf 8043600163634562908200) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96111964126363120197550110) (lf 1130534357481406472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 972886377069412422) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 8043600170231632674868) (lf 15637749897) (lf 15637749897)) (node (lf 5973352517) (lf 1130500274902138922) (lf 5973352517) (lf 5973352517)) (node (lf 925801) (lf 7453232285785140805654) (lf 925801) (lf 925801))) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 7822284280641524072506) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7583965261) (lf 7969624018563054534664) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 7969849211738563002400) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621714) (lf 7084324429206577840156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1107986125593821334) (lf 117661971955796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 7231979435594699227144) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 882802289357127728) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 8855392010868080934952) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 1130488178797658132) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 7231889365801174908940) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211591) (lf 1071984262045827152) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9887797121271134814221) (lf 119857237147676) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1417261) (lf 7896161325630509187124) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 1130525564072607792) (lf 6107521091) (lf 6107521091)) (node (lf 7449698347) (lf 8560145016600784257046) (lf 7449698347) (lf 7449698347))) (node (node (lf 117108525670547) (lf 119859653066816) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607913) (lf 8265105217603160948794) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569923) (lf 7010438362724686807048) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682637) (lf 7084387479601361141788) (lf 121506840682637) (lf 121506840682637)) (node (lf 1405189058732671016) (lf 136353804124246) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1117015867454570708) (lf 891787498379329544) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 8781532989073698357310) (lf 3244315) (lf 3244315))) (node (node (lf 12148088965) (lf 6715425585324827770924) (lf 12148088965) (lf 12148088965)) (node (lf 4765294659) (lf 1103509461987557396) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 972854491232206860) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375445))) (node (node (node (lf 647215) (lf 136350717116456) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 7896044233139708969014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1495239061920104516) (lf 1130534361507938372) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436235982) (lf 8781623039076013375510) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10256777044239291965458) (lf 123159530176596) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12148170899) (lf 9150503900445091135552) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 8559982879317617229832) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437720) (lf 7969876236634862157862) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6375858207) (lf 9150566931048665137180) (lf 6375858207) (lf 6375858207)) (node (lf 1126004372998013082) (lf 1103463281693196296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675162) (lf 8781695088973470040072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 891820483728162884) (lf 3260711) (lf 3260711))) (node (node (lf 10847144912193109418018) (lf 9150422824656682041388) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 630853) (lf 1130491477735243802) (lf 630853) (lf 630853)) (node (lf 65428391780391) (lf 7969714097152671875092) (lf 65428391780391) (lf 65428391780391)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p45089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42bc14d90b9002a070c86a8c3d182a0a2c0a290e91776420c87b90ed1852005486a8c15028a43ec62881c3187a0a2c00c8095215e1c140458193031e11cc6528bfd1926426c05d856d21e543f641d875ca1f7420c13690f78e161c1c13f90f5854243aa85cd0830e161c1c041808507720b5c85c827f21d7071412e50b9a1061c1c041808507720b5c05483daa10743046288899210643b46318263177602a48608c51210643b4631889904c62eec01a806b02a6305444c90c118a2420c8768c6304c62eec01a806b02b62f840378283017242e487a8bfd02ea43ac07b87550e361d0c04090f7192643e624c8c9aa1eb22648608c51210643b46318263177600d4035806f21ea43dc649856d194a326c87c851f194210cc2978c88a1f3061438387050b8616e404681af077143de38290f68f7b20e43de50f7a056120c6448c7f0856326a87ac7070e0a092c46750f3824243c63ae871921df1d0404050ed830a1c1c14d83d1077142e684181850e0e43b41dc829b217143b684183d1217342e463150eba10606143838319063e0ef41528c3ca10722648608c51185242bc84180830326063c0c58ca517fa305484d909f217e435c1248080a1c31c543b6819ca1af02ec86b50bd85060f3c05090e6a10730a438390830282438486f83db182a0ee4042909ea16f42dc3a350898e0e4222841d0c118a243748418331187a0a2c0df8319185242bc38390bd010a02441dc83bf07b6066c057876d173e1c54110877903ed42f68608c5121ba420c1988c3d051606fc18c8c29215e42f487590e90536318a875c21b079e07dc0cd877910721db2874c7070772023c1df849721cf066c04090e5a1461db285ecc29012a026c85e5083a1ba0c6461490af0e0e1b1c35d8bfd067e0a941dc83bf07b6420c07b87510e2a1db4870819b0122025404d8bbb173e08d4871c02b009543860a090df182a427c0a280ab1775437e38387050275437638383b5077a0a6c1ed50db8e2a1cac02150d98176020486bc73f0e821d0c38a87190e361db43ae8755033a04842cf80f8a1ab062c83d50d3817a041a38fc21d014242bc0cd876d0ee61c5438f873f0f2e020416084bb1935434610e80f703ee433e3ab90cd90361dfa865c0f7008643263a888390e55431e3b790c590761d2a861c84b1051430638381eca17f028c64d50bd97762e7c85dc02b009142e60528c9aa10702d405d9082a16f07dc85ac7210f0142ce3c080810e421d1a858c3cf18c542ae3838705215507b6150825883cb079400881eca15f05ac383870502da05bc60a90ab17f942b60df81f6a157031409f50a98576429e04090a58f22428e41c873ea1431c1405282bb0f221c5439f80810932126c84c509f8282050c0a28be117764276019806aa1371c1425384a3213332248158c92a12f1c1c84ac083212702141de5091854a423e0e1820ea11b1aec35986fca1170a94412c1c304211c9e3938824a1130214057908787b60ee2842c0310095420e83d8c14a103029c025507f8a92223a83ec0ad008d41ee3838705027d41e636286bb084610942598534a0ef0f94386842320eb12cc2ee43b78d8e1aec19f43b5876e02241da50738e0e0aa4344808b077141c6385906f85be1aaa37fc6d30aaa1bfa836c1cd039e1b3a822c599208941ae3698712a0d31be4833c7251065418e36a90628e531ca441ec83d0e11419641f85cc8a271b7c20b8512a0c70be418b5061811a170282fc6e920ad41762e7883f8ffe1c96392883f0e11416e806801aa0b31b44268855501ce140a82bc6d10dfd20ae41586ae8fc720d43f150558da2193437286fca0a71f7c3f6c84b0fd941460d785e4a09f1c1c1be837f060e095a3cec8350f3941361ec904b85c60b3c0475049802a005c2f550478b32018c0d68164a08b06ac0318164a0870a8412a5041853e095a81fc541099613a281ec00f002e10320e3c1c7038a0e0281dc37d070240e60e290378542095a816c4b3205940d62978527019d40ce11f804ca06316440db81b5030a0f52817c315018203aa7f5c3ed1fd540b628d85baa05712b41f68472a05302f407550278c121b3a812d0251ade10d46b05025a03635cc21c8d5ea04703ac00a81e8a0430af480fc77910721e421c0c70707014076043808b0369406e22584331ac9406621186eb0841405e40d8756a02b108c809c6090c261b3a808c5f5201f1c244048835108540360e381c90d9d14ce3758533095a108a805c4ad084140262578472a00f02b40c181b2a00b1a8c355829d200712dc04750018b2212427ffc6bd0d9214d22ddc1870b753ff637287009ff712642634ff9815a060c0da4ff7815a01227fac0bd01d906ee2c88494836f06ec04181b69fe719ac38947038da21c0a7f8c65d0cae1b9437f4fef815e08ec0254fed847e012a7f5c4ad08d514e629c86bf0a653fa638685e49fcf2e542b68b9a8baf061c0da85d70e2516f61f284228b7316f404585b89fcb16643894fe388b615c438487ed1fc3212c41e4fdf854609627eec1cb04a93f6e41988079082201a7ecc7090f1a209c4224fd78cd63f562c887129fa7116c2bb4fd18c423f227e7c4d509ae006a33ac6730cea02027e6c2b70d313f2e179839b070a0dba7e4c1cb053e085a7e3c59f099e15c27e2c545097a3f12598c4bf09862cc27e2c41708a5) (q (ReplayFast.packedGroup 6 0x51449f5163851e02043a1871b0eaa03dc8b080bb1821458638280f701fa02ec288865f22bf302c8158c0ca2af2ea45d28bb9174e0284255914aa25f453408983cd21ee0a943858707030a0ee41de8319066244bc8ab86a7176e1a448a98b7d044e092c4d3515d813a089c040873f0e861c5438d872b0eaa456e021800101ed45660178fec857f0afc04051578e161a9c5db8691112944be131912f132645568959153815a4546017804aa25f098c1df912f02ea264c1139151015a44c6898849f172d454604b828f011e02ec0ba8497226944be89d8993044e2e14056802f225d453e02c82bb0e6e20ec3c9514d82260f3487b82a50e0e2ebc87f8185077a0c641988beb051e316c04c849f2276301488a914b817644d28a4c71b228b1d5407b513b8d8e1acc83d90df02a2003c00a831703c5447e0168046a22f026462d50ff851e0a9438383db18360ed41dc8095066205ac0c9818b17d6317c6028ac18956051486c43cd806a0a9487f81130e161c1c843911702d6064c0c7818b030a0f6c1da831915820f3411882330d4a44ec5f28beb17f60f3c88f513ba27612ac1ed91451836301461f8b8d01760a3c04d9134a28f44dc0405145851245141e79141163a097c347806b189e050485e514597fe2e1c05d809d226b44d40405143905e1d5289dc3db18be328c89e911f8d1e2c721e6cac121fe070c01a8211223e0a24871913b0c6218540f3825f079a309464284a922810f36255828922822e1c60f809d21520f342189010a28302841e790a8a27f2f945fc80a1079e12ac88e513d879e309289dc3db0e0a1b0c35d8625205626ac1e78c192273197c61051378eaa44b6417874295830f6c87f81c3006a0864108911f225a185402586c50d7614ec38387052256089c5c38b8517262e2c5cd83cf095214445608b0d023242f289ac7452267405c07b512d8432012c11382291739447e60d8c05187e2fac62f828f017612ac07b87550e361d0c040809b2269445e1529087006a43fc089870707720ef404783bf07b60c641988497221a445c12f911f043244b48979133187e2fac14780bb00962e3407b87550e361d0c0208080a26b012c5c651338432012c113849722630a2488c8b9701021a4415fc747057e1c863908798a25f0864602822700962e12896c219222a012c8958175044e2e12895c2271705447e88f9113224e12bc8948175223544a632f8c0ca24f4484608817d17c544860ba817917f1447e18c8705223e301461f8beb01764484892d02b2247197c62c512198ae44841188233171a10f46305121838603dc3a887150f460d6418681e8a23f125c88e911f0462446288fc04b2231447614490a8a237197c5f95119814a02745cb5117838600d436386b322220c5c0f55115980a05d45f55113980605d45f4511182b64272887c7a3221320e43a850a380860204851872a8ec3206c3b050878e0e020c0549086a20b1c1c12589a8a2030ed41de818507b543fe38381cb04b942fe2fb8418a1730efc0cd50af86320efc87d5083a17e30a238fc2850e0e02048548743077e1c6c1da877d063207da089d0af2106097c383827304ee31446318283022605ac0c98185194a30a484d80a101021d0c38d877d0e3e30f410d90a9215a42c61df831907691c7e089816b215e420c1398c5104ee318c1418193194a426c0c78bfd030a30a405080810e861c6c3aa873f0e2a1e440c58c150176022412f81c30e3e0aec3c1c219041e0c6407b471f8226061461490af210609dc8584113a15e420c13b8c6304e63144141825f0e0e1c7c0a090df182a440408982a5077a0ee419883bf17fa05d48504113a20a2e7c61e8113185243fc86e4113a15e420c13b8c63220a2e7c1398c51187a06fc880871f2172097c0a090df182a0a0c0d99109077e1c543c1824f022642868508c9aa20342bc841827718c6440410d8c3ca20342bc841827718c6089c8808b9ea21705d407b471fa2160c64857908304ee318c8828b9f0e3e30a41398c51050642e412f8707221e0ee41528c3d043a42b43bc87152211443e857871f1852443460a910b0632420c13b8c63220a2e7c04e827318a20a0c85c825f077e0eb41139109011e1c5424b8779215242b40ba8c3d06622ff2886c15321bd4426113809d0e561e4415d83bf0366056c884510ba15e420c13b8c63220a2e7c04e827318a20a0c12f8707076a0ef41df82a5187a089c0df82bb0f221e5438a871b0ef21cbc0fb831f17fa041c05e910997c2441e0108042a20b42bc01a90b90091440685780352172435e118804a8e3f435c1528c3d0e3e44045cf471fa15e420c1398c5121ae0a9461e827718c60a0c38390ff076a0efc38f50ffa15e420c13b8c63043a09cc62881bf01420a0c12f90fea2070f3c15d5101a15e420c1398c51037e09dc63180a1032e0a0c01a90b904be011c10c90dd21ff0f3c18c90fb8576407c0fb50f390721de286bc197215e420c13b8707210d42be5dd908321ee43b46148095053643ec62890f321fe064c0c7818b194a2ff460a81450176426c85790d701020a2c61e822f041e0c6407b87530e321d74126811ea1ff420c87b90ed18520a6c5dd825f0e0e0ee41df90ff0282051486f8c14a1ff0254857819b0ede1c6439b8059003a007c7f78b9ea1e7420c87d8c51177643dc8768c29012a) (ReplayFast.packedGroup 6 0xa2410c87070e0a17ec8dc902b22d2324464784ab02f208fc5ca809d01021cfc3a187150e361e443be91a7215946e60df91b9237546f63488c82a377044c30086770ce20edc10c870b0e0e1c143538c8316ce2bcc052811b0e3d46e60898601076e1c2c38386a719061a441258af2a36f0c6485651b58e0a300460686012056302a8d9d1850cbe044a8d8d18d1ff13f8635787091fc220a28d7cc8322d2325a8d6cbb322d22ee28d5c5ef21871abc8618804a353403c2f7484390861c228c2c18f21561c6408983cd0e0a30ac6018601188a40ac8b48c47189a15b48c251a786320ed41df867105814616382870b0ce21a9c5b34aef806a01aa38cc18f2156044c1db828904320f343828aef205645a48c29173185631346018c470956469c0c79169189a1c1c0bc8719010242a43a183bf0e360ed43be831903f9469e048809d012e2e2c8d2d0bb17591c660c79169189a15b40bc90ab04be1c640408091013a025c5c58bad231a464238cc25f0e821d0c38c871b0eba1f343be81fd03f20c64003800b212e0484230814108ea015c0388baca34700ac8c95185831e2bbc08983b7079a46128d0c83b0f09467e04e8097172a42ec5da512da25a1df28cec1af07b5461610c865f22d21c1481590ab0512303461a8c8f158212ac0bc877d0e361d0c04080a5191545a6259916895df0f3436186bb0c5e2bbc8c2824b231d461657783cd0d761b0c317818f2156044c1db828904321c2c8ce8c0115821de438a87910d4e303c0528691230946763858aef079a1aec361862f02260edc10c87050d4e2ddc348868f231e30dc6418c99037e12a411f91190e3e046c5b25021986a2e54560809d2041466e39f88390e69466601b806e95df2bbc8b99197971631148cac437189145ce38382a104b245cc87b4aef8e0e2bbc150825904ba43dc0089193814e01228c8c02b00d5463e3838af0a31b01248c1c70d005600b40b34aef8226311425483cd0d761b0c31783b70512086438587070e0a1a9c62480a50d222d8c5779183085602148b08c428e9312942548c808e4702043918748a3171c6c8c4c7430101461e41787c0a307063c855870707720ef41df831905821e4438a873f0ef202040fe91828f8b1e043fe87c4a30b1c1c577824b0579460e08d8c00a30312bc2e15179837a0972560c1bf03f10ede1db8ac1012242ec8bc517f98ae45f6300917b87c610628bccb8d22ef027c62d517583ee45be05d9133a2661dfa8b6c24b15dd459e38386c70d760cfc1ed83b4a24b0f8c891c51108312b06089912f079a30b41498219158205ac0c7916717d52b061db83cd185a044c8b98c3f22460234560911722dd2b060df829304321c1456081f90c02449462b51698e0a45a2560d0ab180a44bc149877d0e361d0c040916d02f2306c62f8ac118b5448e1e68c2d02260edc8b98c3f037e44bc14982190e0e1b1c35d83bd0632421c19f81f7011e42ac3be8c050e361d0c04081792246317a8b9c707054209cc12c5171802a09728b7cbeb225e0a4c10c916781021d0c38d877d063e1c1c0fb90ad037a30fc8abc2a104b9445e8b6911518bb443460d43b7822644bc1e68c2d05260864383870521ee2ebc8608c3f076e0ed488b916722ae02041de808d22da306c62e8beb222a05f486f8c5f22d706bc2df4c5d837e0a4c855916b180a315c0bc860118be07e462e8c5aa2db05b40b78c0521562faa8b5c705215630140bc8c5f22d314bc2e15167837e0a4c10c873f0e861c5438d872b0efa07e42fd8c61047e2e348b2c01f0085445e88b8baea2c300c402443b7879a0edc089515782d60614040809518350ede1db8c5aa25f1c1425284a921ff31648158c56876f30b487b90c1187e06fc1498219063207dc3be871b0e862ebc04c849f010205ac1db90ab180a05e40b68c5f1836317624f82930efa1c6c3a18099010205ac8918ac18e0a16fc2e185d90a5e31742198c56879b044c3838705054a0f3487b912f158243fc0b583b9077a0cc41ed915717d644540be90df18be06bc2df9123895e448a8abd15704c61c2c3538a350d221a3c1198c98a2af1c2c3538bb7223b1a4449550ff82262b04147912f04320f34152870721fe06141dc83bd06320cc48ab911d174a08c45be915d093e2eda88ec3bf0e0a447424b849f0956023c0d885bf192d455e1478219175e316c24f913f04622e3289fc01f0126428a89ec02d1fed43fe87b82a50e0e0f6c1da83b906320cc40c9818b227a43fc5d7513d8e1a0594147821922ae098c04b913d227e12ac04087430e361d548b0511d84c6025c88e514da0563212560d12f079a43dc8608113187e2eb48a68ac105120a94383818522c60ef418c833117d245741188b8aa29b0f3487b90c1175a30fc15281130e1a1c2c383870502d60ee41de833115822fa4889817d21be31340d785bf0d4e312425786910922311c89dc47911e944be1e690f721820a940898707225e30fc5d68289012e2b040c283bd06320cc45f4914d22c644d489d9112a2c7127c624514d816a02ec86a8c02958330fc04b8289054a1c1c1ed8c19076a0ee4198816b0326062c5f48c4d1582300a897c113079a43dc152870d0e0e0a3c8a6912f07b60ed41dc8319066205ac0c9818b02ca455c131913d0956025c131916317ca2f8c1e79164a27b3094608913d22cb))) (q (ReplayFast.packedGroup 6 0x494e0e29252a4f7064428f8108a4f30dac628526f82ee49ba93bc1c504fd49d6383826f04b149ce24b916b187a0a74938c69f0d0949be1cf811f0f6e49b63fe8762a337466c040474b8e9603528aac09b0126305c8aa8baaa4d702e405b8c0121562f9a934c16b21be471a933cc3f06d6314a929c70724a5476e8ed819aa4cb0dac08f526381060b92930d1d10e71497e05d80f6a4bb0dac127525b899e167c2b95233a466020292cc70d0e0a1c1c14c82e5010602ac09d9257a0f602fc0b45255827e06040b45253852e0972928c7072475493e04d816f033603dc926d1430ee1492e057804aa493142c2dc8c10a48f1b1c35d833aa48b10dc60552438ffa1cf2920c0ab04ee0b92577c0ab04ee2bba91fd0ed18091c8e39187dca47b1c340b39183210148ee0e5829f04b948e62188c08a46f0a641075235801e00ac0b4813ca467206c3a2511f8106447a90ec70d0d661b1490e52318532423a916c70d0112020c0c0922d05c948be0c290ed0d661b1c8fa90d5221a0c5c00a800f21ee078a916c27702d148ae30a82148fdf21043f752298e8e0202913cc0721562fb2912d0ed21ed488e5f191f517791f8642087e0a4431c2c34286890c9e1aaa90fc25d188148762a98502a4371c1c85681f722f2300a90cc70b0d4d485e63484a518e548463839210a42b1c1c510921383160ef2908c25b04b20054044907aa41f06f412d520d817e04fa905c31b180145560c0910ca2531eb41ed50ab831242aa838c7050e0e41c2888c7050e0e007c0108bb1179e41c605f815702792886154829b076d264e0c590ab0d8e1aec38382ad076e0aa41de83b920e20cfa3d6c0a922211ca639487ac8e971d2c41d872c8f9f1f3c5108992a11344a46014a21855a28841e687cf0436089c5c4802f0096020c056908894431f3c51091550436089c5c49209805e01327f3cfe7170947ee260845b191545563e7899294431c1c15491fb07720ef43e78331104a0ab41ed86bb0d8a188430892070a76264c8aa9101144214441148c86a40f1c2c25b92058d561a128fdc2a90f9e0ab4045818f030a1a241ed91670c2228448fd8992a40702ec38d51fb84520f3c61351018452328a3e7c2ad0e0e0edc1549101218247ec15683b705521b1c35d870706320cfc0c783b9077e0f6c3e784b50d12183c1219201815a465e01780488f9f42ac8f88219232e024403c8097014a31248ff84b1096e446461b8bb7181e325c6458c83215a00ac03783e30ada1e0423a87fd0f9e11828ffc6c30d761a24342864f0c5547c614182851855465e85582190d861aec15d8795105e1df48cb91b9215a30048f8823f0c5547c634491f1096e47fa8dcc219185631140fe85fd047e313a8cbc21905761e54417877d237242b48cb51b9a37230ca8ffc179187147f625b85bea3f70ab41db82a90e0e47ec1ed8185077a41c61048681046641c28fdc707076a082483951f9805a0132889c4a70946444a8fbc0a7232147d605f90d4a13b020c84e51f3a3e647d45d18143174d47d60a58145177d47ce5e08bff02922ea28f8c6810d121a2c24b82bea3df30840b78bf2a38f471c5f1816d17c947b60b58c1902da05bc60190ab17d140ce0179032a3d71c14623902b188944160df91050e3d47a6150870704b2097412f81bd0e3d479e0df860103fd479685681fd0c0231128f1c081225a42b28f0c82f0ef9477e07b8be8a3bb027404b8b7ca3b71dc48e8c82f0e5d46fe3828b9520562e4a8d9c21d220d1c6638c87070e0a03dc07c83190a160ed41df81a10b8a16e461c8511186640ac32f8c34a2d71c1425284a9222730d48158c328e37020489b80fe8e3302d405d91d08e2b1c148b543b7879a044c10c83b70e321c6c8898715186945ae28585110b8630e238ac705205630cc2548be7237e0a2438386c70d760cfc8b383b5030a45cc1df808d22d6020439f8c370e2a1a448cfc7910581444e38c8113076e0f3438387050d8e1b0c35d833f22ce0ed484b9173011a0a848cf902b08e618bc009801707ce43548898bf117de10c40248b82a2c702940405113877e0a2410c831f2366444c8b1915d00922e2a8d9c289215a1de438a879123b602948e686011571467e1e687190e0e1aec363833f076a0efc84b871b02260edc144821917e646cc18f81bf03ee1de438a8791233e476e1448707057647661258a84a3af212c3d651d58bf6180464351d387ce12528e8d0d51801473e04583bca36746cc62351cd8e0a472e8158c82a393028404e8b86a38f05bc0ba8bfe8e37044c38c83cd22ce45cc150871b238b197c5f4471b879a1c648b39173054202340c287070d761b1c19f83b502261c6c0be91c50cbe444a8e2c70521be06bc2df91bb8cbe313238dc3cd0e32459c8b982a10d761b1c19f91bb022612941db828904320c7c8ae91c5047e2e2c856877d0e361d0c88c8080a38b1c2c36186bb0d4a189c32f8c4f0d1e17ec55b51bb82261c641e691b30cbe30aa8b5c70502ea05f46008c3922d6437a8d9c2a122ce45ce38386c70d76061419f83bc8e3345cc38c5185986a180464047198e320f348d99185237630d28e1c83b0e6d470685382bca3770f340898705205630cc2fc91bb187546fe0528c36a3770f34382902b186608fc8dccb89234f10dc61b518582260f340c790ab0e3246cc8da9185076e) (q (ReplayFast.packedGroup 6 0x41c45e052d783024a7292cc1410302062c0b5809325aa097c12480810e7e20e4395804304320f5c92c52d581264b4c90291d9031605ac04580590e721cdc417883b0eaa1d0407e80810a161444146828f18ce31cc3108426a5a7494490291d9030206340c5816b18de3094626809b051a4b4c040873f0e8620e4417876d0eaa0f240f952d3831a022c38292cf25a3323c8158c7d88e632141f3843118f948168ec818d0316481418e8c6ea59f022c04484a1094a321465292cd8c421a22902c1f101121c1c90292c721d630aa963c1f1222647640c58c2f22aa05ac0458089051a02043a1882f0f824b1c61a865f187a1a242fb91251866183c965cc3b089e30da964c01f00422eac8388bc4a58f07c40458705205611cc61983e7258b10c461851138e0a444a961c4ab093a129c84d92c18d12188464152bd852a3142902c18b23b2494495b83190116022438581c3041e085c1178233257a4aec32f920525694afe1e582c0a57b022c04487050d861aec385902b240a189295dc31d18d142fe04580890e0a31a4815847318ce00641ee8511217e085a95cc51115c14ade18e8c40a56b0c7463952998386085a8ecc1f121562f9c9288be9251e2fcc32f91d917f94a3e0458705205611cc5f88bef87ce10c45f7522d87920e8a8ecc08b01121a24310845917f610f45f8512382d6020c044867907461a2c1df82ea88b3022c04486110d1107c60c0818d031642ac0b587050d8e1aec38381ef068607c48918be517da2fe404d829125264a3c9168081174a1cfc3a0801f107220ec39a871724a62fa40df8459027a05048ec8058a2f3022438390ad03ee45e45f4528fa156062c8918bed052206045f2809b07b24a645f55123830200fc891928f2563026c8e48c1aa51f448c0f890ab03161b1c35d81ef068606040c6816b01160224947821d18be306c93e928710364a9c956528f83e205ac947829121954a6e0448707215a07dc8bc8c18a197456c3fe878103ee001c00190caa24707c40c6816b01121c1c891928f05224ac494d915b0ffa1e0485681f7256745e4626515b8e661d648ad52b1a2464a3c14881f1030205ac044809b01262ea483892751782306405b913321594a6e891928f052207c40b5808b01124a6c40d87450efe07f42fb80810d124aae255909aa537448c947829103e242ac0c586c70d7607bc1a1818102d6022c044929b254e268495582d50d0a2aec61486710cea4abe89681fca5571c1c542921113e2092c60c529b83e242ac0c586c70d7607bc1a192aca51f07c4855818b0d8e1aec0f78343030206343829111183a31bc04d80430e62206c9538ab2a247062c10c822522464a3c94d8c70a51f0224041821922460bac0c08225253a07c4855818b0d8e1aec0f78343031a05ac045928f250e206c95692af24824aaa957c181031a309c9538ca50d3e328a613cc270d3e30a2956c70515654aae0c0929d0112022c0b5818d03e242ac0c586c70d7607bc1a1928f250e206c0df870d0e0a1c2c32f92ab23a6323a955c29103e242ac0c586c70d7607bc1a1818102d61c14255808115661d0c417877d03fe180495392a9984240ac60f52a78ee61d5c0b587050e0e03dc07e80b50b3e04f40a0819ca51f1c34953929ea247060494e81f12156062c36386bb03de0d0c1df9123251e4a7c0c0818d0e1a4a9e9298c4d189217842e48ab4a54b12ac04083a325471d14950c81b0f694a7e9298c18a53b026c948c09f18454a3e14881f1031a05ac0458089250e206c3da83a283e705ac382870703e5448e0f88181031a062c0b5808b01121c143838c1d0136494c620928710361d5c3b981f381ee066c05a929083e306040c6818b02d6022c044870503e20c949478c1d18de086410e822503e607d404d8c5318e2494c620929b077e4a743428c730956197c0408c690e8640ac239882f18ce0f743e09122a53b1a7c6398c6b09561724872c08121ca068294dd2531882022c04180890e1a1c1438582eb24821a7c639865f18d2474e23791d308e507c60c0818b21562f945f6809b052207c41ec928b2533087494bd0ab03022f940c58bed079606345fc929302d61c1c854825f24222fa41258aca83e342ac9168ba5003e06345fc929303162fb4148818117ca026c0b5808901021d0441d87170e7e20e43b6872b0e6a020c3828707008608640f88459027a05040cd8059077e4a5612f82e488b342ac0c08be501161c1400b80b5017e11cc0068bbd17e611640a5805aa45b42ac0c68bf92526062c5f6829103022f9404d816b01021cfc41c876d0e5641c45de8021008608649168aeea5271c1425184a717e640ac5f8528f8302062c04487050e0e0c948888c1d0136010c395872d107220ec39f8737251e0a141458c531882484493a825d04be2ec400a80592523050409e528f8316060460e809b031a31bc0b58081251b128c24e84a7239a31a2945cc53064a2faa916c141030242ac0b58be5217248b2943c28b037e1d143bf808103fe17dc33b8689250d4a260b790df0e0a1c1c09f80bf0e1a065c0b480ab016a050414581bf01ee1d443ab883910361db43a2877f033a02040ff85c50e0a125c33b808f0b7e0a74943d09b19494a1638392138536484a941c11f24be4a068a1875e8f131ff43c4527f8d3e1a0293ec70721d630fa93cd2791829) (ReplayFast.packedGroup 6 0x30ac2e48991049626925e2c1f303f60ac40c98c3903e2300404d816b24be1d4441c876d0342172461b439d83f6065c07a916685630c7c04d81f102d645541588c0524a6300c145822121950ac60b59155013602ec92f924f0ea21d5c0a2883910361cac3a2877f073a026c0b582b124a608845d6828b21950ac6110914483f74a0c0b582b1178a45540f9809b032e0224383829121960864112928704b246d405d925f249e1d540a08145105e07ec3d983d9073e0dac5778baca36b07c4044870704b205ac0418c051826300c17381bf0d3e303c60a849f0cbe02048da874323c207fa943cbc502d60ac48aa80f50d8e1aec1a181f303e2022c04487050d864a1c6029253180607ec16c8685182a422432f902b236a18bc55c528782d6026c14881970116022438280bb24be493c3ab8755103620bc0fd87450f660f6416c8081073e1a141b5811923b219cc5574bc58562065c07a81f1032a07cc0b58c01185e02ec92f9287249e1d545d58141028620bc5e287b3213a09cc615828d258f0dac1cf42b1863e0ac2961c08b01121a243268684a563010c953d1d10f294a1e0f88c0103e6026c0b580890e0e05140cd87c30ee60dac40d8c2b0e76096412f801f00b11f0e05d9241023d07ce38383bf03e60c641da87c3064a4a0a90fc0890e0e06f40df921ea507065c07a81f1032a31ac21b844d2506319c28d8c6ca507022c21b844318ce3194939c3e5084149ae6339267886e31aa920c7050ebe1d74417883b0eaa1dbc902c0f9033a142c2e285b88f870efc38381f306320ed4158c31d185d07ce1df809b01ea07c40b581f303f6300492f87510eae20e440d87350e561d143e180810136020c1588043003a007c5d58aef00d630b413991f0856307c460083bf0136020c0448219056230b457782e51756097c8e9c01f24811f0e04580890e0a1b1c36186bb22d6444c61e8c390d12064c1a18c2f255a0f2c22e8c2d186a49cc815862a83f7026c0f8816b0116020c044870d0e0a1c2c3e1915503f630149298c030516432c10c822505d6304c34f8c1523a642220fdc16b22aa026c92f875710361d143bf81fb0739455604d821d050a432a0fdc16b24be1d5c40d877f0ea220e439587350f86026c045808922aa481486580430526000c8ec81fb24b317dc34452058136020c0448219044a0b94175825f24b2481414991d90d3e494c627525981121c1c0de800304ba2eb4920c14500b148163a2816b01021dfc045808903fe17dc344867723b3494c628515582d6497c3ab881b0f0e1dfc3a2809b0116020c04481bf0516020486581ff043217dc172868904be093c943867706d6064c63947c3813605ac04487c324be1d443ab883910361cac3a2877f228a086410e9241073b05ac045808924fa06fc145808103fe44bc2fb868918c507ce1df81f30e1a065c0f8816502d61f0c92f875110721cac3ab881b0efe451410e82190eaa20bc3af80bb028202241ce8121023e15b48aa927d18be09140c99266a2ab02249205145813605ac04580892196010c142828b0526000c93e81fb24ea17dc3448c508f87026c0f8816b01121f0c86582850516301493a8c028f8707c40448219043a45121cec141013607c40b58705073a206c3ab877324be03f40ce8c0d0a16171481585b918161444608439d8e1a065c0f881650282026c07a816b01121cc43e18043043208748a2839d01764a0a8a2d24118091f0e3bf87450e1a065c0f88165013605ac04580890e0a1c1c01187c3205611bc241806918ea31e412c849b18860a2c04047c3800602248a28219043a1f0a8a2c09b02d6022c04490cb03f60a4414985f718d21a24089439d8e1a07c40b280890086086410e839d0f87490462c439d81160224382870708de01a4920825922ce499a0f9c1f10282026c0b58705180202ec92f87570eaa206c41787450ebe047c09081f3186a40ac8d38c3283e705ac2b68c39032630bc1ce845d010107c60b580890e0a1b1c35d87072156062c0c6818103e2476490281f3068645546178c39182e4b249638c2b2422097412f8015027a05043e183cb255a30b4953927510362eac39d80588f874b248aa819b249e1dcc935881b178a1cec8388059175507ce045808925a64b0c9699251240a47640c0818d031642ac0b587c31882306404d925901021d0c0f9882f0002451292cd2511832022c044870d0d761b1414a8c510d1218842f08c490a7631142e4851116b107ce8ec818124a2306404d818b18824b4c902816b0106022438287070e7e1d0c41c882f0e6a1cac3b68755008603dc0f98219016a0efc1e5813d187e050417292d904be01623e1d2d7240a47640c5816b0f86000488880f7051a451a3e1d2d725a648148ec818b02d6022c04487050e0e496409e8015002e02d423980f70ea21d5c41c881b0e561d143e1804301020864146828f042231a463985f70c4244946335259830200fc92c92b10316496496d814125a648140b580810e8a4b6440d92d50f6a098c12583a518a54b6e146828318a5496696991d9030206340c590ab02d6022c044870d0d761c1c362925925ae4b64040828d051e093460e8c730d1218842f08c6b0a76319c56fc5c90a222b7a96cd20523b206040c590ab02d61c1436386bb0e861d14417881b0eaa03dc05b92d9254e0cf455952d99752)))) (q (q (ReplayFast.packedGroup 6 0xf160fd83c522f145368a68c8ea2f345e4626808b0e0a197c96851798112143e38390ea878b1de433a8183031e1c1428783d9078a4a1c8bc927d182e30bc61a928f18594a0e1e58b14a4fb02249499283043a49f2949c18f03060f6404487050e0e06f490f825d24fa3064623928f879615b458a5283895605ac040874510361fec3a1882f0efa063c0c183d90e3207dc300831925264a3c9418c210ada0e72949c5f7095605ac04580890e0e31a46338c410ada097400c84290a1616a2947d28307964a3c1ce528389561c1458a9283251f15b462c52878cea063c0c184ab03e205ac04487071802301c5ff8c05180608741e5825d037a4a0a1e2c675031e060c28784ab03e205ac1e28c01180e2ffc60281bf043a0f2c941450f83e2022c382850f24a6422481584731816474e1f392388a1f19d40c183c5253e12ac3bc816b01020f148bc874510361fec39f88390e6a0224383850f0ada311c12c927504be474c5da450f82d616942e4925318911436287850d1fc149c63828c470ada2d928bcc08b01121c14383845508e600641f3825d219b310c21891ea878b12ac3bc816b01021d1440d87b50cea060c0c787050d861aec1e2902b0c5e1c1433a818f030612ac0b580810e8a206c3da83c5205643346118437183d43360fd867503061c342f08705031e12ac0b580810e8a206c3da83c520561c1c935836b15e22bb42e491cd2167180461b4bfb886e319a1e2c16b22720f144d2c65f18d10f16382870706d60e8457383a5078a15b42b58c3513230c9c1908fe08ef319d40c1929c8ceb07cc04487070cea43ac5f44719a16607e233ac1f303f62fe49498be70cea05ac045808905161c645fe86890bee1de40fc87810ffa1d1c040809f17e91de610e822517d61cf45fd471983e64a3c88d41fb83e607c436386bb0e0e064c0c8834317da2f8c5f381fb043a2fac9298be906d61c640fa8a848e3307cc0c88be703f608745f5822517f61cf40f88be303262fb49298be906d61c1c38c8af08e7b022c04492708e331c1436186bb17fa18bc32f902b17e507ee0f9819103262fb40c38be5079207cc0c88be70cea064c5f68291030e2f9404d816b0116022438281fb03f217dc39e868917d62ff43008bf120562fcc25280810e7e20e439a871923891cf633a8be5013605ac9218bfd0cee4a0a33ac0890e0e06f40df825d17d107ee0f9819103262fb40f88be317ce061c5f2809b03f60a440b5808b01121e043bc87fd10721d1c3c8873d25160b0434586750d0a2ff239ec19103e607c45f18be703262fb4148816b0f021ff43be882f0f661cf438c8be906d60e8238cc1f103222f8c0c38be501360224383825924ea097c8e98ba483f70a440b5808b01121c1438391790f021df43fe882f0e8e1ecc040839f06d62fa412e801908e62fcc24c8bf483e705ac04486c70d7603d40f981fb132243341cc8291064a0d0c1109287254a4b4c0498719030e269494d8ba90efa49d44178c190f664b1a38cc39901ea07c40ca832505220224383871906d645bc0fb81bd04ba49f45d68aef034a2a4a8b7c16b22dd4b4e1928221052205ac86552ad8e0a129425492a8a54b07cc0fd8991219a0c9407a86c70d760e641a18221250e0a44156809d255a4a944d292d3194926961928221250e0e640c383d913494b4e148870725a6313496ac36b15094b4e0b5808b01121c14383825d04b2006412f84732152129464752a585220c94110809d255a07c40b580890e324a9496952a3a5460202969c707214249e412f8258a55b022c04486890d0a17dc3459167a2ce07f2943c29103e205ac044921b22df1df441787b3074543360fd822103e2433460381fb01ea1b1c35d916ea5070a4c04e80810e7e1d0c41c882f0f221df4160867103f1490e142808b01121a2434285f70d1607e48b3d01f0581433604480f503e646d48aa81fb03e2022c8b98bff044243348b3828505160a4c60d8c191852430416c8684a2cf07c45ff831f22cd45d612e8c18932307cc07a81f1011226448da9175180e45cc5ff51b5830e064c60e517583f6088404480f503e626448aa83bf03f61b1c35d90cd22df0d0c18f921f02d645d404580890e1a1c143858707050a0a2c1498c53188231cc12e825924ea1a1400c8bb105aa11cc635849118d211e44cd50cd817607ec0f980f50116022438687050e161c1c8b983b506324334610856d22ce0a1414582931836306461490c124ea1a145d482d51846124423c89b0a2cf05ac8b7929aa19b05ac04580890e0a1c1c8158473183e0064288825d01fe30643ab828b219a42b28aacc6f22e630924c8c1fb01ea1b1c35d8399068626428a2c09d21952f1602c92430f012696192829102d6020c044818724be1d5c40d877f0f0e4a6c10c821d18364a7c17281bf06d6097c1274991864a231238cc70711610e763828707255a0e6c57342b18e0a2c520fdc1f3182e022407a9173185e07c4600870703f630ac1b588d683f707cc60b81871872022407a9173185e1b1c35d834303e2300404587050e0e097400c8473186a15b418e8ab283e705ac383809b03e607ec0c982b11872444c1ce8bc506320ed44c88c3d0e32494c6154719851e020439f8743107220bc3b687550e31264661c81970116022438687070d0a1a7c16c82df1876096461b85e1045a) (q (ReplayFast.packedGroup 6 0x22c3828bf90ada2fcc5f78472a17f4b9c946812324a2063c4d2cc4118e62694973808b0e0a11cc1d1c43107ce319208ad2e7251a048c9288119022a4c240cb8183030a0e8c5f68c4118e60a3c85f5309a5f6064c94692fb0226063c20a812324a21c1435d86c50a764c0c983c28f17d23134982c51116a94c0e97d818f057e050497392d302d602043a1882f0eaa4bfc0a2930101f214445778bb8a6032bbc5d252ff82d60e8c5f292fd8a2203e297dc14125ce0afc60e814515de2ec297bc08b01061c34382870b00d601c4009803708e6122a973c123057e474c973818307324bda97cc2370d454bde36386bb045e4bd619e9230a3a74a340f8808b0e0a4b848e98472a5e713f42b252f1806e01aa977cc1902862f22973c12324a24b4c0b5928d257a02043a2881b0f6a0afc977836b25cd4bbe09192eda4a24652975c5c915d94ba61f38472a5cf048c92892bd073210540b5808301121c3436386c30d76070c1178211041e189418c839f077e0bac326833d032204142f08563087610dc64a52e5842a0b9418c83bf073d4b8e362859d0d76105429d87050e0e2b9c570856d0a222fca970c12324a207c496fd08918294b760f8812324a2300c0b5819117d2497c3e1839b03354b66382856d13014af614692bca5af10c462152d3a51a12a424d8c9aa5a310f464c52b58a164ace05d80f8a51b048c22c8c61887a10dc64c43a3a36a31bc0c28c24857f048c0458089057e0e8c6298c6107990e8e09182bf011602241d1912f18c6318622c92cd18c210f462b43a38246494415f8c3f0116022438283a318ae40ac62c92cd2137197c631400986d6002422f81248747048c92882bf187e0a340b580810e8a206c3da81f1057e30140919251187e0dac0b583a32136306a852c31d01ed426e9288c3f051a0dac1e483a08747105435d87070d8a060c0c38beb0a764ae462f42bf8246022c044870b07460afc34243a3a14a07c40919251079a07ec94692b3024649441e681fb214a07c4383909b06520e8c5ff8c1907b20dac5654329894a0ca21d1c1f1024649441e681fb02d602043a2881b0f6a060c95983a107462fa41b58be28747048c92883cd03f605ac040874510361ed4959831d0745426e0f8812324a205ac61492790306061c5fe8ca5213602043a2881b0f6a4ad41cf52b383e2048c85283cd24a207ec1e392b286531c1495684ab25a10c8e19483231fc14b46254818722994b2e8158c8ea5674944946d1b5183a301c6398c4118de060c5f680bb217f197c0b5928d01021d0c41787c10e0a31a485f902b0632319c949c5110e3542961e790a50246022c0448685079a065c1ec9293256649440fd816b2596089c85052cb82d619cc11390a8a567022c044868502460adc15a92b318e61a3c4d5823318e14ace15b870715960ad415b808b01121a140f8812324a249e4125868f135608cc62752938246022c04490a50d0a0f340cb83d9079e2c72852c70b214a1a9a3a4c74919121284649529198de06445f6528f828a0f2c4ba50a582461c2c15f47798e7e020233ac3cb06d627ca15fc4590d5507ee96d8287188107ce040873f10721e441e782c0824707c40b5808b01121c3438381fb0cea063c0c181230d0a1a2c0f987791802305c6178c392226026c85283d9185a0f2c15f825f04b230ac2f08c3706d6172456250a58ef2048c39e92ca8ef307cc045808902461a242fb8675030607ec3838779214a309404d929325224aa462f83cb248606f40df928ea553022c04486890e0a1b0c35d873d0c56325c8158499191d4a4e852812303f608741128c5f0e7a328a948c16b01021d0c417877d01121c1c38c8ac125654a3e12e8c4ca14b07cc045808902461a242fb8675030607c40b58707252642945ff809b22be49f412e81bd0e3149f66019175837e1c628afc7050946129c8af50a5a52607cc045808902461a242fb8675030605ac38290a522ea4a4438c84a3094e4aa28bac0890e0e06f40df9174a14b4a4c0f9808b0112048c34485f702d61c1436186bb0e0e026c85286310c561054815927d037a000c0df825d23d6128c851527d8e3212742518c8aa14b026c949877903e6022c04481230d0a1a2c33a818303f605ac93e92d1251e02041e590a505814b4604580890d121c1c25184a7254a0f2c92181bd037e09748f552a598c2183c62b52938ef20874112928f83e2048c94f8675030619bc04580890d0a4a3c949529f980a1cf46095293984e306a947c08b0112048c3448675030607ec93e8c610c1e315c943c43718b549f604580890d121c3438286c30d761c1c39e862b0bc2326481592530b923244627856d06d62b8a3bcc1f30116022409186890bee19d40c1818f03f605ac60e921f18de026c9468719043a0894629873d18e107ce045808902461a1433a8183031e07ec0f981f10e1a1c1c93e8291050a0a2c9138c1d18de310462982590e7a49d416a8c7102ca2ec42f08c6b044a1de293ec675031e30bc14682871856494c6164779828a172449b41238cea063c09183c5878a0a4c14a8c2e878b30f41488c7282471de433a8183031e07ec0448707078a30f46148c73194a048c8bcd0eb18a1048e0f88c1502d6426c040874110761e143ae808b01061c141b581bf049e097c84f81230ada324c815847319120f9c63fc43118fd) (ReplayFast.packedGroup 6 0x31ac21b89a492671c2c4998705096211bc386847307ce12540098019022a023c902c065015648840f351e3a32a47aa499d0d90ada1c7c08e81190236045438387c318d2322c15483bd0772127418c83bf249e30848b990ed24a23164623828322b91c7e08c811b022a1c1c38f90b718de0aa41de83311872088408a82a90e0e0ef418c83b90e1a1c143858c97013e24cc9028c8e9267325c24c8933189a0a2c8f14933992e126422a81110e1a1c2c383825923d2317c93a90ed05a22ee4248816508f224ca85bc70706d6474c626471f8e0e436485b89a5055204541dc856d02361c34382870b0e3e24e4902c4b108de11cc047868507ce0b8c84384949273322c24e89388e3f42dc86c856d0232046c38f819d093a44e464550b7823604642b690d9094e1c7c85b82a924cd42de385811b0ada129c49c8705096211bc386847307ce125408a808f015610dc8438c6a927304543838c6919160aa404f83bd06320cc461a828b037e088449bd0b701011c7e08a870d0e0a1c2c38f84b108de44e42398c4107ce0aa424a808f0156421a38fc111022a1c343858707188e31a464582a124a209641dc809f04ba30d412f81bd04421c7c62c927505b243b41688165092224e42f08937098224ca86cc70706d643640ce91d3854643aa89cc7070546097400c8705096211ca86cc36b0ff142661518c488ff315b43828707024612c42398019086e31240f8c2a304b9048e21b8c8a822b07c408a809f181e4364382870702462b9a0a3c50b01f1048e0a38185022a027c091836b18d5048e04581232132494462287f90842109c1f286151886112462747f9824604549288147030e31340c18be90176436403c816b0a1616a43fc882f0eaa03e286cd099022a027c8e68c8b2132051c0c380890116048c08a809f25820ca4928865f033942fe652851117f942663628147030e1aec0c184150a76061408a809f024649446248bf518d60dac64b87072571051e94e8115824607c404580890e0a04540a38c0b20564b349704147828e0afa22cc7050e0e0c8e1b58ae6857f1c1448d4147822a048c928816b011602243828147030606140c389a5223606748e9836b01021d043a2883b10361d743da8459057e40ac19487c3064602ec08f432386d6197c647856b07420e941c883228f872fe42b68bf2865332942b68bee857f49440ce836b17e20c741d24147822a048c0b5808b01121c1484c81930322051c88d90d9217e0afc81592cd242e0dac89c87c3065144e65fe84a517e50afe0c88193022a048c928816b183e2fc415f80bb248142fe9288c45259a42fa88dd11b051a0a3c63392cd18e5446e9288c41188a4b3495e50d9828e42640c88193022a048c928816b0116022438280810e8220ec3ae82bf20564b3486c9139023e02ec88d8bfca27342640a390d90e8620bc3aa873f10721db40c9859d02d61c1408e836b240a307286cc743105e1d5439f88390eda064c091925118824b7460c42bf97e2311463380bb24c9051e0a38459057e0ca61948c28857f04540a082bf028a436424f84a5239a4a4286cd0f917dd42fe8f584a518a1051e84c81930246494485f814721634af49844147a132064c0c890bf022a0afc0b5870501021d0c417875521b242c48158147227230a20a3c117028206440c982bf02d6051c0a2930101f2497c267928d0cbe0c8c634528d864631ca858c14121614366091925102d602043a1882f0eaa2fa495b925ea17f050408a82bf0246022c04492cd2163307c0a28aef1765426608a81f1024649440b58707033a474c84c819508b2044c14780810e7e1d0c41c882f0eda1d5485f90d917f242c461250d9a17e048c9288115033a07c484c819508b2044c14791d302d61c142b6928d2056308486c8bf2a51b04540b58c1f21b22fc285fc1f10246494408a819d2132065422c81130e0a4a3485f8c84a51b05040f8812324a20afc08a91d302d6067484c819508b2044c14780810e8620bc3aa87050ada4a348158c21028a4a465778bb4a51b045c08c816b0e1a1c1c5f880f90b3e178457650998246045484c91d38116022438291b52556321496792caa36b4b34642849d190542660919251022a06740c789a5051a05ac38280810e8a206c3da84592132321465290bfa056197c6475099934a0a341b587050ada2fbc1d083c9183e40ac89c4bef8e0a426222cc1150246022c0448459259a321c2278c82934b1c146338c6f205615b4634419da3d615b46264115a3a61c140ce81150e0e2b9c0ce8115217e4b9c0b589a517de064c8da87c317d92fbe0ce90bf25a64a340b58bef25fe02025f7c9a5033a4a4405d8bee934b067485f928d022e4bec0c992ff26050676973928d024649440c289a4822b045485f92e725a64a340f8812324a205ac986819d01024c2c20a87050d761b1429d8195260e044a0ced0bf25ce05ac39f8741107220ec3b6875d024202ec5f68be503262fe40ce85c917e94c3608a90bf25ce4b4c946812324a205ac08e929101024bfc985c193261331041478c72a5ff048c92881f101161c140ca8113051e31342b68c4708e60f9c96b5291a5ce05ac382873f0e8620e4417876d0eaa4bfc2ce8193236a48169029290a5ff1d0c41787550e7e20e43b690bf25ce07c40b58707032a4bfc5f790b1833642c492f4befa17e))) (q (q (ReplayFast.packedGroup 6 0x30c4632c6012589269663289a498eb1c14046847307ce0a0435d902b0d8618bc12292ab02f21c1c1cc836b055631d4040809f239a326c8598af098eb0a0435d86c30c5e05e4383874510361ed463f83a515e219c45798c75059a26a40fa8c36a19b433493392cf8136027404f8c6b18b64ade8768c22a4cf0e8c08e90cd18e60a3c382856b20564aac0bc80810e8620bc3be92b7257210dc93352b998ce30cc62b83b724554ade08e92ab02f20e8c8668c73051e02043a1882f0efa1c142b5902b0e1a1c1c95c92b7259710dc63390ed183e178497552b782f20a3c0408119256d4ae69338c82a56f1cfc41c876d22f3045421b8c6722f243b42e48c1ea4cf0a3c08a8707186e31ac0df8601077a0c640ff51798e0e319c1dc90ed077e067c60f50cd823a1aec382856b20561b0c31783a302f21c1c1b5828d130e2bc48bc809f219945e695580810e8a206c3da91790749462e1f380ab092945e638386bb0e0a40ac361862f15e245e430091a6a2f30c6c61949878e0a40ac644871f886e326a1d1c7050ad640ac08e81150d761c1c3628987074649440ce8c41054a0ef41dc83cd06320cc41df90ed17d214ec60c80bb0a22493c08c8ae08747261c2b587050e3e45e404682a108e60e8c4d24c65886231928bcc50f0e3d433661b8601190531ce0898c728e3f261c382856b20560474955817918a230ac62082930e3e499c8c590cc8e3f15ac382808d08e60f9c38f50cd8efa0a4c08a8707077a0c6411091e4930f15ac38290cd011a11cc1f3898724a24b5c0ce49878ad61c14866808d08e600643839179052e261c12d5177813a45da4c3c11d0d761c142b5902b0d8618bc23983e708de261c63f5291820e14ea4c3c70d0e161c1c24a86a700d2261c08c8af10ce22bca63fcc7f1911433693390cd24a24bb40ce5267813a024c04f8c4918b649d45db50cd823a0e641e286bb0e0a15ac81586c30c5e4aac0bc870b0e0e020439f88390e6a43348bc825904ba097c00c847108ea4a4408c8af10ce22bcc353927524ce4a7600f805ca52311d412f80810e7e20e439a86bb0d8618bc385805f24ce49d403486a7130f262c3388986a4cf2edc21b8bb2a2f346540ce50cd8e0e45e285bc0810e8a206c3da83c7074131f60408743105e1df40fe83271fc1264664986c30d761c1c866456b823a15b42b592ab02f2322c04f8991050202043a2881b0f6a42dc6238c7d18d20a9414d8a21186a3164915c21d220931f62b68c8b19261c2c383836b18fa0a649154c7d8ada31f464950cd8c5e461457850b7a55605e4645809f050202043a387fd103a324c38587070542494414b8c69186a1a9c62c869115e619e41b483650bff17fc7f049918ada322c04f811d192615ac9558179022a1c1c866850f188e0a3c04087410e861d1441d882f10361e143aa877d0f6a26449338c69077a0c6485b52679916324c385870706d6023c89080b124571a9c62c869115e54486645870d0e0e17849758c2093230a3c08a8707186a264463483bd063244824c8cc35037e0a3c0bc836b049e0e841d2838f132143362b68c8b013e047464992ab02f204543838087097210542878c47051e02043a18745105e206c3aa877d0f6a43344d283bd0632448485b8c34a243088485650cd8ada324c1478c8b02f21c2c1b583a1074a0efc18c8c7d219a1a9c3518237245543363838af30d221a3462c8c91046e0baa63ec36b02f20a3c1d2856d0ff30c6c61a411d8e0a04743fc902b096231f23fcc11d191e15bc64b809f093243340468281053a0a9c15482a318be30e46378c4d043a06fc0bb87f8a19b047464b809f022a1c1c86686850d16143c626926700f605dc890816d18de30941de83b921da0c6419883bf18be30e4946c21d0582407c85652678d1217dc08e8c8f0932027c21b8c85259a183c61c8ca3051606fc932c2250e31433608e8c97096a10dc64250b78662497c3e14c31894e462c6184c55813a024c5d74c318efa10c46188c55037e08740fc471f8ada433208ec11d0552488408e82a7053a0a04046856b0ada05e4382871f216e1e66815847307ce1e6463ac437088631d23ccc799190549060df9205843a1c6285bcc8b18b230d404f849d037e08743fcc0810e321cfc3a185f7107220bc33f87910efa1a2c15e81f704c2264238fc11d054615b43fc411d822a1c34382870b023a42dc38f4939886e1e662188c788e3f047434486850f321c7c2b68179022a1c1c634893907721f0c05d904b21a3045438383bd06321c2c3558c590c220a0c61a81bf21a1047608e87990e3e15b40bc84b50962320449c92e28e3f15b40bc871f0d0a481489c91e2a40b04543838c691916311c1dc809f093a494412c8c3505b2316410e91e88e3f1c1c258871ea1b310f46274933976a09fc33ac2630ce91e6608a870d0e0a1c2c3cc828d126612c485bc46f08e6023c00c801307ce481424a49338ada05e4645809f093a02043a1882f0efa24cc34485f7086e3204966860f186a32441128ac0926715b464584b5086e32023ccc56d0f3244e43fcc7f923d51e66383871fa1d6311a08ec11b0232047438f89330f320aa485b8c6e8f332fe408a8707216e31bc1de83b906320efc9278c2522aa43b49288c5f189a0274113828322b645743fe84970f321a1434582c09267436449982a92443) (ReplayFast.packedGroup 6 0x41e484c8c93093e322a84cc2a7259941e65f983990d8e1aec3838c35068631961928a848adf117400444578d861aec14e86850d1204742b743c38942048a004c1c1051a05dc02081150e0a02043a1882f0eaa002422b865f190245a425983c317e5115e00481c1051a05dc0408743105e1d5402081150e0a0da42e1850b18ca41e463e8457022e32048b48bf2a0f30a9c3448c95194318449034c658e0a04541b485c30a164acc6324c9585324b0496686850d3e321e2278c8688af1c14020811506d216fc2e285c30a160704146817701021d0c41787550e7e20e43ec859d18fa06fc22d811718ca115c63a867f0d163fec63fd1af17e931d62fb8719043a08949524457853a115a632cc8922d22ff208bc177022d115e1b480810e7e20e43ec811508ae319408e8c8898cb1a14344869f0bee499464c44578e0a04541b485bf0b8a170c7fd868b089a1a14650851b19110da625984b7191100260e080090cbe048a004c0410e16115c0048369192612dc38fc2a70d0a1a2430886aa86d33194153871e8013115c0e0828d02ee02043a1882f0efa002461a8c59043a0c6c856400983820a340bb80810e8620bc3e0874110761d7439f88390f2209141cc8041022a1c14004843706ca0da42e185bf0556142c20c843b0bee19fc3458c3718b6325410e85d9257e308a22bc4570532048c632c1c1051a05dc0408743105e1f043a0883b0eba0104004843706d1115e20a80410d861aec22b8c93096e30c614e86850d1215be34f862a88af0704146817701021d0c41787c10e8220ec3ae8041001210dc1b4829d19350da608a870506ca170c28584190bee1a2464d4365896e326a0e0c17700821c140e08455095e11cc1f3836906ca44e422b8bef093e473222bc705205612a463f43698e0a045425785c30a1611cc1f383dd003240ac1cc870706ca494489c825d078a0a5c0408743105e1f0463f836918ea30ca1b4cc6508310d9622a91e283830d940e0849f094a322a0e0c365052a05dc02081150e0a02043a1882f0eaa070492892ed188a45a425983c317d107061b2829502ee02043a1882f0eaa010408a870508ae494c6188c7d038232048b484b306d22fca0e0c04102ee0a540408743105e1d5463e856f038131f608a8705186645a42598be707874ad42e141c1852a02043a1882f0eaa1cfc41c87910732045438287070a1e02342e1850b18ea45a428d9099043a41e412d825f05760af41e186710e32070463e50798e8620bc3be8019037a07e42fb9078a1334a2c07e8bea98eb1d0c417877d0e7e20e43c88295022a1c1c62b821d18ea097c12d8015037a07dc18c8325020e2fc263ac295237a0af2618c29502ee02043a1882f0efa1f0408a8415186230d48c28c59043a07e40fe800b06320c9420c8bf30a160432618d1a7134b0f8c0408743105e1f0408a87050e0e180421b84190a16170c046825d18b606f4902411d8e1a1c1425985c3023a16fa22bc29502ee04543828c2b232a31148b484b306d22fa21b2c04106ca324c87c8c5124a230f41cc83c502ee0454382871f191245a42598bfd06d3170c05d83250a161c6a1b2c4b706ca494415392cd0d12311430890d886cb045425b817706ca0e841b4845722d20e8c6158c3f17d2261e10e85ff864a432a22bc457190215ae24c8c8288af128424d8c8a87430a1c1488c2c86d304541b284b702ee02043a1882f0f821df41b48457188a0e84151925888af1c1425b85c30a1605dc8b483a31856045c5f443a38e160a8c34286890c1e1aaa1d0c7071866311462b82a304ba08740de81f886d31c1408a84b70b86142c09183e3083217dc21b90990d110d9638284b70b8616fc38686c30d760a7434286890d3e18ac08ec51b0bca02c4047411781760c9438d40418082045c382902b190a10dc64b4117823a01046528c8f022e02740498c5f177246ec193c29724e9045e08e8041194a323c08b8c6f23761c1c87a4117823a0104652811724a246ea08bc11d008232948dd80411872047465284a502ee0a54040874510361ed42b7811718be08741b283a507420c9c19083c31fc10d960bb829506d20d942ff8c7c822f1d0441d87170e7e20e439a80410e0e0a5c93a825904ba2ee412f81bd003e4a7402c8457022e0032020c11d0ad60e8c4d28041130e026c04f8c6b256e0f324c3c3a3023a15ac4d28041130e0f349104987823a4aac0bc83a30ad626940208c73051e02043a1882f0eaa04543838299130e30c463583bd06320cc492f8bf498631c14815870d0e0e4b2a4c3c115053205e414780810e7e20e43b687070232261c63583b921724ada4c3c29901021cfc41c876d0e0a40ac8bc404182f20dac020829922ee010414c828d255602044c3874510361ed463a40418e0a40ac618809d013e326c62d8041013e1c148158c83013a316c2fb85f9193208dc41240418d861aec3838af10c4a08dc02089a898630a3495580810e8a206c3da8c31130e31d61d08c75078e316a63ac7070e0a40ac38586a715e61a4421b8c5698634aac040874510361ed4382902b0e161c1c4c383a5063230c42fb8671042a4be45794c318d861aec3838af10c4a08dc91849a5874615ac08e90cd18ea269404e809f18d60a6c62d49a5823a15ac1d190cd18ea31cc382808d08e60f9c140902b255605e44d2829b2572)) (q (ReplayFast.packedGroup 6 0x4b441488c98a0f3024c04f90789933125c14e800901021d0c41787c1086e303c8f28c99215644945fa52d9801204543828707181645c462252d7801204543828707180245c461552d3801204543828707181a311c8b8d171027d4b460bd817f17f242ac60852cfa4a6311a004c009057d1efe87e87bea59b31642518c5ea5970f2c56152c5a48e0f54158c39d05614536382914ca5830f2c158512fa25e318a87dcc490542045438383bd06320ee41df8c4924a2430412e8c3704be06f410e828521f54ae6043806aa56f096c12f91c0a56b05e488d52af86d60c9454050ff8e0a43fa907c25f241d496662b84b5074642648599259187d49d62278c4ea4cf1a4492f526598be14445f5525f8e0a2d9a241c3c50906044a92cc28b18594886624845918d5480e64d84b5190546563839194a3cb12dc64b51e3a49a06828e6c7050e0e2b9a8decc4d096631128ddc17702f231ba5b0c70d032e17242f08b60a35f30741468c1896c31c145b051a782264aac25491aea2cf125c24d9167190d465608a83b922f3412c34251778b922d828a5c73f0e8620e4417872b0efa44e61108043000607da88dd2af0101445614590aca20b051496c411b8a16046a64cc5f70bfa1a0434f8c98a1b320ec3e64ca1852e023a643c705093a12648a64c7d863607fa625c70704b20b6c04749d7816206d24d3c03700d91f1e61583271755070636386bb02370cec08640418d8e1aec020833b021d01060bb808d0e0e005405a80bd04ba0494090836b25dd002600492cf0082275c4d3811b18960a941e68ca10d11046e08d81c10e0a010408a89d70b7e170c00490d90e1a1f1c64149a782360704020859d134e31f4643866f076e04543828c3718b6320c63f821d205605d464584a5220a47a46244c8798fa010408a89d722cd31f64d3866f038200243828c6722ee40ac90b49a7823607043828041022a275c2df85c3001231cc4d38c4b186e316c14290b29897002408d8c6a934f1c3461890d90f8f146c2f2411b8382275c004811b0f8e31cc24f89a7079a314c1449138934f00244eb80410e0a04542e185bf0382046c3e38c73093e4944285870d0e0e0a644d383bd21da0c64198914b0bca146c6228bf1051e480a4d3c00913ae070408d87c718e6127c88d91388f8f0a9c84c86890c22321a08dc1c10e0a010408a89d70b7e170c28580090e1a1c2c38387c718e6127c8bb91670d4e120c1db917922d2146c2f29173054244543488c4b02ea046c5f3821d134d312e24f80810e8620bc3aa8c7d089a08748828c4aa22b0444616911517d602ec18f871aa2f31c2c3538c3318ae087434889daa2ef0f1489c51678e0a16fc2e1870d0d8e1aec383829b21da0ef42f2851f067d44e60e080410e0a04544eb85c30a160024633916917da44b605d817518f7020489b80f88f8f07044eb800900821c2c3e38c7b05021a1434486ab0c62183c9528285186531ee020800913ae1f1c0e08c7b21670454385870705520ee41de86850d120efc18c868b0d5617dc318860f254a30cc10e916698f707040208705022a275c2e1800918ce146c2268c6c8f8f1c1408a85bf0b861c34618829d0a361a142f2869f21da113c63841c193ae00240e084370f8e1c7c1e68c6a8e3f1c2c38f47c7886e07044eb800900821f1c63984a918f6120c3e0882f0e86020408d86bb082a1b0c3178c3718f318048c747c7886e070438289d721661f1c2508431024611cc1f38c78a16730dc1428c5a8f8f10dc0e080410e0a04544eb85c30a1600243838c6b05520ee43428689077e1a2c2fb90b3186e316c20c821d0f8e0b043dc879aa1670f741f190b9191507063828041022a275c2df80092166070421b912d18e644e432f8c8aa2970444383816d238e307419883bca2734944624512d85321a1434f92d0a16710544eb8009008230c463984a9086e42cc63d87c1105e1d0c040816d21b24adc60e50d9a1da31aa63dcc7b07ba0f8c09190b98e0a11ca859c293186d31ee2548705022a170c28590b30831275e00480410e1612cc25b8c7313ae319c63d90b918ae1a9c1e683b70d2230cc10e89daa173045404687070012010425989d718ce0ef418c84b718e6125c8768c1f02da42e49288331188a43645f850b9808212cc4eb800918ce43b460f816d0e0e023408a83bd063212dc639849718660a4c1109253010244b48f249d78012010425b8c7309661b0c35d843718d642e462d83cd076e30dc3178601043a275a85cc115011a1c1c0048041086e31ac1de8319096e31cc24b90ed184605b485c9251066231245fa90d9851e452a85cc4370082002463590ed184605b425b8c73092e30dc14986010442494c38c81bf1891120e14482931859002602081150012024404e8093013e316c83c848318f643d48e68c7b1916115c85c4c7b8966320a241c0410012026c049809f176e027462d9079012204543828c7b0b7e43d486c846f1846120c2ec83c2a1eb0a640474c7b808212bc63d50d9882a30c4866cc8b2173197c64d5079976e0c9c6244c318d861aec6184c7b8012027c049809d00820d946458c5b176e0c9c3ccc65f189115be385849f0e3e2fba1e1c43b086231ea004c70500820024257879883831c1423983e708de1c2c14c808f015606ea004c1c106d6010408a8009092e0f0c2b78c8122d2) (ReplayFast.packedGroup 6 0x45409f80bf016a42ac0df800d00422f345de821d064a42b24cec7050e0e045409f80bf187e2f248d98c2a92731c143838115027e02fc00b800f002a42ac20a868923fe023c12e85f7012226742e185bf243a104449c499d8742105400486bb0d8a4b4429d908918b230d45f98c8f043a1444192899ca113128421b8c49186e490462d4c61801210dc6074bd38592002408a87050e0e023424b84b7096a4b749689089215604fc00a80b5017e09740fd8c6118ae2fc45e9802101021cfc3a18839105e1cac3aa91b3008603dc61982190632083a630c707011a1c1408a9089027e0054855917125ce184463041fba5b607ec61f51718e0e1c1408a82c9211204fc05f8009096e4b4496e84970742020439f88390e5610dc5ecd2dd186e2f648d98c5aa11300243ccc4b508af491460742c98e0a115c1648c730f32197c634902b24d51e661649171052e3102164c457022a1c34382870b21120b2492882992406472c2378473231643d2164d0890012045438287070f320b2481584731816005c09f42c98f32115c1e29089022a1c1436386bb0e0e4b5c855813f24060d0c00b80b5052e0b242e1850b25564b6432f8c3519022fcc0df8325251203ea96cd0ab188e2fa40bd9148a5572ff46288c3d191205ec19281bf25da4a263ab881b0efe07fc91cc5f708450b2614b87050e0e045409f80b5215600249688c95229247ac61a8bf3037e0c9454280f704961d5c4f8881b05921dfc55d867103fd45263828707022a04fc05a90ab094a197c6158be9064a03dc3ab881b0e8a020404d8093183244345d64c9580124b443828707022a04fc05a90ab194a4bb4955875710361d1464a80808f33422400481150e0a48e48448705022a45242e185bf082a115c35d86c525ae42ac9018537052e176496e9289086e1e640915289822a42ac5fe8c51187a30a41929288a5af494c8e55149a112002408a8705229248e6239801707ce41ec91c51498d76115c36184150c5e0f1484481150d8e1b143a4843725b242ac90183430a760a5c60992750cbe4614647914917e549d63828707022a04fc05a90ab00124b445fe90bf187a0c9438d8c958136024c64a52038e1a1c1438392d6a397002496f50898e0a422493a925125d6480c624865f2396322a975c08d08ae4b6485587050e0e045409f801525ce1b1c36186bb082a4baa977cbe9249e306296cc009181d49d6004908906ca4b440468457022a1c1438383c524ea303c855813f002a02d412e91cb25ba44da1b2c08d00120454382870706ca12bc6078c8b027e197c00a825d189149d635d84570d861054317908900121b1464d8c0f186e325c30090ab17ea14ec8a4c51116b5304e35d86c3082a18bc6258c12a113125c04684570012045438286c30d761c1c04f843725b24b449779251257a4224855813f002a02d4973927520562fc43128237010248dc3a18319229149d62fb9251257a0024968809f092e12e430a927501021d1c3fe881d25f2197c648868d0cf14be62278ca6a5df002421b92d925a2115c1e292eea5b3023408a8369023a12bc96c865f19014bbe04f8497011a04543828707211242ac09f8015016a097489b902b18662fc41929134a26f125c89b80810e8620bc3aa92ed0cbe30d49708bf2a5db2ff49708c3ca26f125c6158be9064a020489b91dea11300243828c0b182a40ac9299088a5d7189411b833d246d4b8e0bd8bfd238a2fca970c32501ed3256614910d1775312e62886011855304e6158be917f70c9455c44578012045438687050e0e0a745fd829d0012045438687050e0e4b8497192e1053a045421b8c951862115c08e8c8688af0a7497086850d3e1a242fb845725ba002408a86c70d7630c408e8c4b20964b441588343215630046098291044a49f2970c45700121c1435d86c5096e12d49708437181e47948558bf50a764c12970c009096e4b4425a849725ba0a7408a87050e0e4b64605828d215604fc0408bf1016a1cfc3a18839105e1cac3aa80f725c20c9461952e78d8e1aec19e8216a0f30a446154c998d3e304a22bc29d0012045438687050e0e115c5fdcc0718d6437c09f80bf20f212d45fd4457a5ba0a7400481150e1a1c143838c9908ae4b8e60792d7a1be04fc05f9079a5ae023a22bd2dd1932002408a870d0e0a1c1c21b84572132302c86f813f21ea02fc96b44578e0a4b7464c8c31205610dc14e86850d3e41e41468009022a115c04792d1190e02c4040873f10721f64971844f19214b8e34f868b25ba19bc22d8ffb089e328c2e48c26a5bb002408a809b0126027c6118bb7221a303a64cc009096e4b4425a849720f20a3408a87050e0e020439f8743107220bc395875519324b8421b8c0f23ca42ac09f92dd17e94b8600481150e0a1c1c60590ab027e2fc400a80b5017e2f4c010804301ee086418c9236a5bb02d497e4c99a0f20a3400484b725a2125c040874110761c5c25a84b125ba10dc61b8c9919154b7600481150e0a1c1c6058c33190204fc0df845f016a02fc006802117a54a4e1929292a0f30a7400481150e1a1c14383907924a2312460190df027e02fc96990f525af02ac0588168a5a712d421b92d8a2e3002408a87050e0e301c8b88c40a0f30a7408a907918621a24342860f189649d46245079a0f20a7400484b1096e12d496b92d925a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc3a18839105e1cac3aa878300850c860048123244e301c3828707022a04fc05f8bcf21be05041648bbd2222314c8d9872d10761cdc190816f183a31ac8868bb108f2016a190c2c90246314c0049227180e1c143838115027e02fc5e78bbd23661cac41c87510e7e0a1405a808101f2125c251850b0b8631ba091c2c900120454382812320560c8492881fb0ad20f0c382902b08aa002408a86bb0e161c1c362856f17de43fc605809d215604fc00b847308e2125c25784750102320c353914d0a761cfc348926710722d743ec859f098d15be38281150e0e15bc630813f177a005c05a8473092e12bc38bc0810e8620bc3aa843717ea4bf464b456fa15631822b4c4b10e3d0c8638281232056002408a832107874b4425785c3217231541f390ab0a3e0f0c605432185920e84382812320561154004832121fe302c619809d2156261a190c1230e0a40ac08a86c70d761c1c3628c61215604fc1a1801708e610dc2578bf5186e325c29d832504e7144455541478e0a40ac0048115096242e400b83e720f630242188c0a82470c840a39251239642ac9718321028e49448e587050e0e045409f80bf016a005c00a82c9177a42ac95e812304e632045f98bd5004215a404084970ade322a2b4c73f0e8620e4417872b0eaa010c07c80f70432142c18c871684e70c840a3925123961c143838115027e02fc05a8017002a0b245de90ab0e2a4af409182730ad20202139d251134a1cfc3a18839105e1cac3aa82730cbe31145e491df00420c6402180f90432142c38bc20f06cb023421042738e8620bc3aa873f10721cac5f08c890042010c07c822b0a16329c30a8424828f048c19082c9022a1c3438583c5028e42ac139817b02e22fac5fe8bf317ca44343538bf509222e94348913a84e70b241908123078a051c5de90ab04e6317487f427386420f141648123028e42ac5de87050e0e045409f8015016a24e436386bb06860d941398569894a43e2139d21104be1c143838115027e02d486f8141177a42ac040873f0e8620e441787350eaa4bb42b48717259201641398baa8e2f02043a1882f0efa1cfc41c87910e6a097c10e82bd215219c41ce871903fa116c001832500ba09cc5d2456997d64b8461643658e0a1c1c08a813f016a005c85591492555051e0048115182a472c6028c0d18163004252814702f64b448b48be2828f087404e80090e0e020439f8743107220bc395877d028e2f8c192911b03ee19c40de92b6828f087404e8009028e02f48d98bbe828f0024021801d0046071400d83e51811048e19082c90ad249448e590ab177a4b8c8e592bd082a1d2438b81230e0a1c1c08a813f016a42ac95e89a501021d0c417875506ca051c2e14717a3961c143838115027e02d485584150e921c5c0408743105e1d544d28ae70cbe42fc07c4ae7a5fa31324d2d1c517f91c5e5f98c8f0a2231ea38acc59213630fa2b4c41506420b24004856921561c54968836518a91c561648321078a15a45de84150e921c5421b8123193630dc4d291488e2b0c841e282c90ad242ac5de87050e0e045409f8015016a24e420a874901021d0c41787550e2a0c8416483c50ad242ac3828707022a04fc05a86c70d760d0c5de84150e921c5c573921104be087420a86bb0d8618bc93a90a90c02463c1cd911a95cf4a2c5f592650e351c5e2b490ab177a1c143838115027e005405a8939082a1d2438b8c13192a31640df9185240924e6383808d04ba44da2b4c4150d761b0c31780090e1630546028c010c021a9c607869116ed0e8e18d911a86cb10dc1b2432185922f4c38f893917a60b2400481150e0a0c8485583a302f605fc9688c550b86146c5fb844d18fd0e8e1648bd312720c848558115177a1c14383813f017e02d41d083a30b86142c2b48be7186a03e43a887571072206c395874517b202022b4cbd30e0a04541648939064242ac5de8707027e005c1d0856915ce0874211917095cf108c62b456997a61c1408a83a30b86142c1648939064242ac5de8707027e02fc57382a3016a0e842fb8c3b043a15a456081bf0f0231d43fe87330eb22f645f9832501fd2f66164849917b130ee164928b17d64a9411290ca87470b245e98939064204545de87050e0e04fc00b83a1074630b461992c91872108c889860f010230ec39f822b21b50e8e1648bd312720c848558115177a1c14383813f15ce0a8c05a801707420e8c10e856922e2108c84485ff17e545c62ff8bf0a11306fc2fb8c751582128c3c08bf90ffa0c948ad43a38592315c9458beb259a1c6c1d1850b08512b9e1d0870b0d121a1435586310c1e4a946198c55130f261c5f845698bfe2fa21d1cc3f259a06fc63a43218742002408a8705180a30346058c01013a087419085c30a5e2f8c0bd85fe8643002460583a3180606fc602821d013a1c1438392d11822457c38c808118ea1d0c33f882f0d161df48e090ad04c2092c370832115ce15a47f0493997a60b2438f8bd3082a31848558c5505922ef436386bb07420d0c49c82a30e2e316462ecc35130e2fca62ac009022a1c1435d86c502f605c49688be50b8616fc5e6c5d90a6d2ef608a809b013a317462a471787c612841d087050e0e045409f80b52156020439f87410e8620e441d882f0e561c5c3aa877d133a2ef438acbe70e2a03e25dec7050e0e) (q (ReplayFast.packedGroup 6 0x2e2c08a86c70d861aec25b84b5189a15b4091808101322eb4015908104820cec31582b105be1a02091cc47188a0f8c6018c4d0ada12640048b8b015e1d043a1883b105e1f343be846108ea11dc23c8c43175a00c4037908105a209348dc4115822a0a341458c2e822b41e46204041896e125c040804107ae048c08a920b180d045624b84b501021d0c417877d096e002408a8219049a2e3c6178c6704822b042fe8c70849b0c6415887f90ada0c6c61c4115892e12d4040874110761e143ae84b7010e0a7417582e50d3e097c08a836b049331ac633843518e1048e24b84b501021d0c417877d010e0a740918c011816486c0df81ff043217f464c82ea8247125c0408743105e1df43a0883b0f0a1d7425b86c70d760cec0918219215a30bc61a8c390ada0ac2091c4b5096e021c14e82eb05ca1a7c12f811506d630bc6338c71037e17f40ff4115849e001c0df8125186a15b461c40418e8a206c3fd874110761d7424b8c41188e300c6248c4d183215b42e485a3007f142c02040098e0e0454091803f00120a941dc83bd077e0c641988249049a43b48e38321095e480a126c24900120b2409142498246002408a8707054a0ee4124824d07b60f0c4c9922e87870024091824d079a045412482a521be1c1c1dc83bd07b606ac04784b7066200fc5f5817d18bd093612481230012045438382a5077a0cc418c83b9077e4944876920309060c8425b81128493048c00481150e0e0a941de833124a200fc8e39127239643b43c1400982460454382870704920024855813f002e11cc04684af07720ef48b983bf06320c82004c0090e0a092481584568493048c08a87050e0e093409f801522ae1c14383824d022a04fc00780152156092409183c302260edc38a8483221a43dc3e781e3061a19dc32f8263176919de3828707022a04fc05a90df0282048c8fa8249007e01d45e4899d00421d2a2b4c81b0e9d120e01f91ed0cbe47ba1e1c12323ea045486f90ab049200fc03a807b0e1a1c1c15483b9077a45cc1df831923da05a488b8321096e1a14859868b086e4a3461b43218e0a1c1c08a813f016a437c0a090ab007e0c84927817d18490c865f2817317f10936124803f00ea01ec0918009022a1c1c6008c05043a093486082a104ba097c1dc83bd037a42ba126c009007e01d403d8123022a1c1c8e58c0305520ee41de83bf06324a3434587990d09092601f81230012045436386bb0e0e0a6c8768249077a0cfc8558bff02e630448b492d7028f12dc618403f824600fc96e8147049a0b262b483cc849b048c01f92dd028e045438382a5077a0cc418c83b9077e494438290ed049a437c09f83c32406050405a84b125de0a3c089424d807e1c14815800908ad051e01f81150e0a1c1c1248147027e005c239808d092e12c42418716828f00fc12487052056048c0048c011816301410e8285028e044c254860123d249f2124c7052056048c00481150d8e1aec383829b077a0cfc8558456807f4b7409182c9022a1c1c15283bd06620ee4928803f0642437c12483cd07b606ac047824d05064b4c87d424d82464a1c92c42498e0a1c1c1908115027e02d486f8141024647d41de831907720efc38690ed24064bbc0b4828f049a092408988cf110e12dc03482d90bc2232446991fb11a10c863838123022a0ee400491cb18060a0c1268c0521da45e46078bff17c61c3435d87070d8a12dc25a8c110a76178456f8c0a807f048c16481150e0e0a941dc87050642437c09f80b507860f6c0d5808f092e020409181150e0e0a941de83190e7e1d0c41c882f0e561d5407b8123022a1c1c15283bd0662002401f922317d644ac88343c38e0a1c1c08a813f016a005486f8141024647d415283bd066243b49018087092e43a40408be5178200841e1432182460b2408a8707054a0ef4198831924a2002460691cb17c60c84602915d092e128484c8c0a864304540918707077a0c641dc83bf00121c148768bff181e1264040873f0e8620e4417876d0eaa068407e85c50b924922164c1230d8e1aec164832121562ef4339c33f25090c8604e809b0246002491f8bfe8593048c08a86c70d761c1c1648281077a0c84855833e864300246008285051630149298c028593048c08a87050e0e0c8409f801522ae1d441648123007e1c1c49c8113076e1c5425484a522d619dc33991eb043a26a4125902092731d4424b87050e0e0c8408a813f016a437c0a0812321560b2415486890d0a0ee41de9173077e0c6497790b3094243445f947518592048c190871705420aa438a81131442020439f88390e56267432f922b18691c5e3828707022a04fc05a90df028242ac09183b9077a45cc1df831901021cfc3a18839105e1db43aa819b01ee2f92190c2c9001230146068c01064212646074321843a002409181150e0e02048f487432396300c41782a90efa46dc1de42c98246002408a86c70d761c1c14d83bd06320cfc8558c012296020424b9167232a469a091c009022a1c1438382c90246301c91390ab027e2ef400a8017016a0c84634902b08e6319c0468497096212bc12e90b118de05f438b43218012048c9138c070e0a1c1c08a813f016a00541648bbd22220c846179251188207ec32f8c73054e15bc3a8817d18de1e0e25b871e8ea30f0c040456f892e128484c8c668787) (ReplayFast.packedGroup 6 0xfe929803e80bb1c2c38684910e0a1f0c5fa8ba500ab11e45974041a336017201fc03f00824b7c0bb8c69098a3102020c055180e05ec968804117c501560bb817523762fb4020d169028d00fe01f804125be04743cc80550e951d5e10c804a80ab1b1c35d83430e0e0dac02a8c3518ca2fca02ac6c70d760d0c08a84150ea202bc02a845f86361fda1b4c4590ada1f0c1928c3880ab0dac3828707150211742b689a50cbe117c05d8c3d194a0da40df85c30a16045c07f87570eaa206c417871d0f0e1d7c006824f023e007402a825f028201ac5dd4799823a01043a586bb00821b0c317811d25be1b1c01f83430e0e0dac3cc8c3517e6324c8c2832515051e6608e804125be0dac36386bb007e0d0c16487510f3202bc38286bb0e0e1b142df85c30a6e1764024802d0056460c8f9896c8f330dac3a887050e0e233c3cc8a80919f1f343fbc31d17cd1f3619289a48f33021c35d86c30c5e1c3438587071506197c22d8c3d191229f42fe8491194e00ac02847518012046a162c56d0e2d047602092df0d8e1aec01f8343022a1c146208c4718562fa46288325094a09cc20a85a90966170c28581170e0a12cc2e1851b0b7e00245c580af0e1a1b0c35d870b1892179404c8bad00560474162848b20ee012c1208626858b00ac057806f00da0b140ad923c8b531c140ce8ab284e71b0c35d8c450c5e312c55c40418d8e1aec01f834300120a740208c07170a02bc0e08c0117c60c9435d86c5028e302c29d82731821010614e803f008216a425a811d053a169419045a98d8e1aec1a181150e0a1b140a3853b064216a46348c2f18ce31bc5f685110ada0c7c55345a98d8a1aec0a3853b18621c1c1b585a9239a1f0c3a88c351902323c192851114fd1d46386870b0e0e1f0c2b68c39064a116c53e8323092116a624b91cd0f8616a405d8c351902323c24192928b53125c2b687c3187230948f280bb064a028c89a43218d8e1aec1a180090e0a1c1c5c48b83171e3f9c9574041853a1b1c35d834300122e2c6208c4718562fa405783250082070625a808e80832fa438286bb0d8a051c622853b189a14442b68aa6807f00fc02092df049a07040578751007e010496f81c10b5209343a59169082a4b7c1b583210cbe44848a6432186d645a420a80af0e0a1c1c6148329011e46341908965028a2eea2d4c24d015e16a43a8c457015e1b1c35d833b020e003c04782cb20f916a62d4874b898a31a22d4c6bb0d8618bc1b585a9186a320463c8c928b531c3438282c90b7e170c28f85e48593197c1648ca48383021c020803f0e1a09342d481c10e9612cc29185dd23611d2e12681c1010e045436386c30d761c1c317874b0b623fe40dc814123060efc83e833b0482041c05a875118d230d464987f906d647545414751898a0dac937865f0e9f0c6c61e45a9807e010424b81150b5245a43a78c69186a32042418c9301021d0c417877d0ff2479a3a7c041007e045426290cd06d6197c24b80870d8e1aec61e8c29037e028c040874110761d743c2824f04be427c08f80b50676041a2d4c5a918d2323c1b591208e9716a4634836b132116a62d487178cbe32922d4c56d08b2131632f8c72849b00245ca811b8cbe2e7a020c29d008202c4047804101620a7400486c70d861aec25a811b170a115c19d8107001e41f412084c4823712dc020803f022a1b1c35d8707049a046c6378c3906d60cec18d88b0849b02c400486c70d762e546348c3508ae093419d87f90f66041c417800f0efa41f410c90ac88af4634803424d877e1fe4963411b892e0104058803f022a15b4126883b0e821fdc040811b0382142c22b85a2898b0b7c3158680823715b424b80090d8e1aec5cb84c50236168a126c56d096a125c3e6824d059231ac63383e308c211e45d8832380563fda126c56d00121c143838323171d010614e8115001209345c28c0f17fe02bc0518041011d093601f824d0b5230c233bc22301461c622d4d169053a00242d485a51fcd16a614e8009239a0dac5c785a5815e023a126c03f022a12dc020824d09060b2461280a323c9120e64580a318410b261b587050e0e15b4467424d98d6028c60e412380122e1c0518b96807f04540048b8b188e300c057812318a2129401f824d059202046248099175a00ac7f742c9988e314425287050e861d14417881b0f821fec24182c91899120e0048b8b188e31442528c030ada169422bc5c5236109360048b8b188e31442528c2b1882045436386c30d761c2c126808108ae16748b491bd0c5e31246258099175a00ac840824106761a8c627831b0d1a2ada22bc009171602bc6238c4d0ada488404c91a487871b0c35d8c450c5e312c938424d80122e2c62884a5015e1d0c3a2882f10361f043fd824d237a0f8c62584190a1601240078108849b12942b685a90a16070201fcc47024631442528009171602bc6018115183200fc1268081012a2eb40478321805602bc8c6804b058a4642126cc51094a1c143a1882f0f820934164d1690b86311428583e318961062126cc4d0ada0afa01fcc19188e31442528115007e02040518c48807f31440048b8b015e00fc8de8c49085610d46218c4f006201461208050807f1d1440d87fb0e8220ec3ae84a5188215b401f85a8824700245c580af053a023c6238c4909320a746018c410012))) (q (ReplayFast.packedGroup 6 0x31640048b9501160224342868901060f6461083cb01421d5c9218933043e324202ac05d011602243428689010600fc36386bb028e060c0c3834300aa067485d8320833b061c0c185f701060e840048b8b187e30ac6268be9126615b41928c4f073a45bc10f81fc80ab00fc02a414780ba022c04486850d12020c01f86c70d760f6446981910686051c0ce836b217600243838b89171a2e1c5c183cb064a29ea499c02b0fed06760c8808b01121a242fb83a10339051e36386bb00ba020c04580890d121a144698191028d19d660b86751755234e01f83d90e160454194802b0d561fde327804a80bb00fc36386bb0e0e017462c8c4706d60cec1ea87f90f9b0f1c53d47c7814a12740404799801201245ca4757988e3164385870712651d2e0cf89730ee6117491945a98e8a02021b4c32318bd0ca6386870b0e0e09fc0b2832906d60da42d4856d184a19d45dc45a98e0a1c1c56189f90796098c5d443698e0a1c1c60d8baf18be05142b6896486531c1461f8bad183231340a283cb0ada25ca08ac0090e0a1c1c5c58b8d170e3f9c1b592ca80bb00fc02e920102290c9e24c916284e702e408f40558e1a1c14385870704fe124402a836b064e09cc62d8c9704c615b44fc432797720c8e2b692c484e71c14383847913ea2b3c131856d18bd01563828bad189a31242b68054822b00fc02e91a30229065624c8081014a028c60d4115807e0f6438687050d8e1aec385849102ca045425b85bf0b86179428f81478686065208ac70b04fe1c3438287070bc204541b587990ada25945678ae3158627e402b81991751045638685e1187e2eb460c8c4d189211e41e585c915f501761d0817700122e245cb8b8b171a029424c836b037e02043a087451076206c3ae87850f6a093c12f826316fa00d402e87ad01522e0403580b90282047a02ec36b02ee00243868705170e0b241e584b70b7e170c96385e5064a147c5c1403f807e0174603811524a64b7a08ad253181a303c24c808901161a242fb82ad253e30040048b8502d6020c08a809921762e9a08ac291044649f202ec05d028e01743a5805d00122e3c01f808b010602243838685022a096412e82d5023b00440254115822a017401f808901161a242fb873d18e231ac6178c6900122e3c041811d21762ec208ec499243e05ac04c82230e31017636386bb00ba30d408e834317e60c9419192ce823b017401f870d0306491c610811d06d6311c1938bb502ca05143fc895c823b1c1c3fc8a8480bb494c01f811d030e09cc02e80830ea242ec36386bb06861c340b2832906d6197c3838c3d18522eec5fe8325028a255a194cc2b175a2fa460c8325028a257208ec6c70d7609cc1a1805d023a1054929832906d60da43ab432998562fa419285a884e7017408e8415007e020c044870703060644139918d0e8e0044015825d06511d1e041804886531d1c19484588eaf1c143838a810653197c1944747975a30648828c4c84e700243868fe717362e1c22c8b8b064e05948828b7c80bb047401f816b0116022439e86890bee017461a8c91052209cc5f980bb064a4b3c0df913303fd0f1619283238e0e4b52139cc8b011611042258c77191a0f94291842080bb494c36386bb0f8e0d0c01f808901161a242fb868502d6020c004811500ba061c0ca819d06d609cc5f38b89186e305c05d802b0932028c040874110761d7408f814125ee0b540254273830e0c6c0df808901161a242fb816b01061c34382870b0e0e09cc54081ff091611743c080370ffa1d1c0408049024506760c3816b010600245c58c49183230ac5f4802b0932028c192875722350656386870b0e0e12440b2819506d609cc0ce8325186e305c1e28baa833b1c1c5f28bf5078a2e920cacc49183230ac5d68be908f20514192895a80bb1b1c35d87c70686047420a803f0012065402e819d05620c8c7f3419d8116022434281a505b24bda02ec70d0e160174248819d06d60c74139419d8e0a31246158bad033a11e41928a968f8f494c01f81910306047420a8115248e1f1c3fb8c39037e1f323fbc1830ada0f5c15847cd8322060c044808b0d1217dc39e816b2552309464b867719451f1e38685e10e0a312460c819d22ee31323ccc7071772309464b83c5828a11e44b042c98e1a178400487050e0e3f9c5cd8b97170e172457142738e0a1c1c540845b14f9047601f808b186204746348c730cbe051e9298c40823b1aec01f808b18621b0c31786c7023a30d46499185028e0d0c5fd8bf2828f322c3868183032230842f08c8f0b922db208ec03f011630c41e286bb02d61b1c4698343028e061c08e8053064e0b2413987cd0cbe1f1a139c65f04e51d4600483c38ea22e2a164c6bb0d8618bc3a48707187a2ff464d8c89185249e419280bb01462a0c20b871a823b1aec361862f0e1a1c2c24881650592047461b8bab182e11e40a28978823b1c2c38684910fee1e6408e42c98e0e30f45fe8c9b17764764192847906d629f20a3c6c70d76234c1a1803f011630c4361862f0e1a1c2c16483c3064e124402e91d9063a051a469c03f011630c40c882c924a60f0e1e18c4c919f02bc00880508fef1c2c3868491064a2fd45d28bf108f2180459a4147864e091408e87990f8e051c61b411d8e0a047455647998c02320c5d9814788f22a7208ec45b1531) (q (ReplayFast.packedGroup 6 0x2e54057803f046a09246499251188e05dc85882990e160b2464584830d46127c0408273015e08d414c87410e8a20ec40d87850f6a49741b4929484e700241ce8b9480ab092401f827300aa0c8432f9082864302bc11a9251183202548718bac823b04741084055807e494402a824904e602bc0bb90b10e160c8416486a307820f1425980510c2a115e0098422878b1d2404043c1815e08d414c87410e8a20ec40d87850f6a0da4172825f24ba0e760de8211005e1fda1b4c36b015e08d40bb8299077e0b6496392e506321fdc0089236864308d492882990e1631241908c4505921a8c46783238c2a0842190c0af046a4944215839c859302bc11a829907ae0baa139d2510ea1092602a803f053212dc13386850d3e092401f829900aa12dc342869f04ce09cc6458c81086a3242139c03f0532015425b86850d3e099c3378273046a02bc1eb82e506460b2419083c518450c86057823521c60da2164c36b051a097c190817701021d0441d875d0f0a49740038003024a116c02083c105920f1660f8435184d0f0613b8bb685930dac146832102ee1a2c16480810e7e1d0441c883b0fb21d743c2925d000e049408f845b03323fea191d251064631221ced08518850da60518095176d0c86250856a85930a34057823502ee02043a2881b0f6a4b1c18c811d246d09ce0048b971726045e21a8b9c80ab01546348c6f0ada31bc60e8b6118d5015601f92510e0e01546108c4706d60f5c1e48aca80ab00fc928805507ae09cc6128c4d06d60f2408b42738ada11643828c1907922c5202ad1bb007e0a6492886b30e0a1aec3838055015e099c13982c9046a0f5c17282eb04be1a7c37e83690642028c60c8c2506d615b45728ac306ae268a1b4c7050e0e308c64b8c490ada0dac1e48ac2864302043a0883b0f0a1d741908ca3086a3212190c56d06420c8e6228435189d0c861b5925d000e0492164c28d235e3134624856d16c109ce14c8497094246d2133c4b5213101560048b8b06d60b2201fc055180200fc6038c050d8e1aec1ea8674832b1174960405d8bee49f202ac03f00aa31a402e819507aa061c0048267171d06566298c2f18de15b41ea821b18de46ec0048b8f015a0a1463587c70e821d0c41d882f0eba1df40ca8bed01760c7c09081f70282487c0d94195815a115a02ec055185e00fc629828518d230740b680a100ba31cc90b80810e7e20e43c883cf04360b043488c6a80bb314c60e80a102da0f646178285079e086c1398c6f18d6314c60e80a1032a1cfc3a18839105e1e443e0805d058109ce3828707094615b48548ac304be092c7ef8c4080bb126425b87050d161a4c342867f18e202242fb860f0b86319c285917a80ab00fc004805d0642061c02a8b9507aa099e056918d0365015602a803f0e16017435386c70d760f54139832304ce0cec1e38b1d0d220e7461b4267848a0f54385870d0d8e1aec616833b258a0c6c54983c108b61c2442288270f1a2a74248805304ce1c1c54283c513e10c8e01f805500ba0f5413986c70d761c5419d865f0a1e30aa139c3a102ee1c1c6318c3d1936126405280810e821d0c41d882f0eba1e143be82730e9e0f1c10d90a1241e07da139c009173e02b40bb8c5124f206fc127825f04c62eec8c887ad028209cc5f04321807e1b1c35d83210646316419d87f907c50c8e190803f0d8e1aec1b48323187219d619d850f878e0e7618d8a92864300fc1ea42c58ce22d9202ec03f07b2017462c8c2107960c8202ec05d011200fc02a82c50322143c1ce43e3878e2a4a1e2c2b1023225740348a9c873b1b1c35d834307b20e8438a839d1832197c614439d856205dc1e580a108ba2694040874510361ed41ce865f0cea30aa1cec177187a314419292c6858b00fc1ce8368822f1c1438382c51585017601f83d90012045c5ca8c5918420f2c8d18c210e1a2ed40b2805c864300245ca870d0e0a1c1c58a8acb023225d48c1919302c9051e3ab802b014e1e6208bc03f07b201540a38321073a0f1408b83c7182e1b1c35d83e322d20d0c5f28675864a2a4a1f1cc29182e1b0c35d862f183e180458c41178742002408b91a31711045e1f191a302ee028425280810e8620bc3e083cb00121c1433a85c30a16045c5c1916922fa2e4a33ac0090e0e023412c825f22610f8e00491a3173d0f162ce83a102ee1c3438281650a1e02342df85c30b8a142c1e28c1718524ab45d480970102045c3a18be5105e45a43e0917d183d0f160bb83cb01420f8c5d5814507890f8e0bb83c5028a2eec252811701022e943a191ad105e0f8c30087c108310f16382874a873b00fc1ec839d234600243828b871fce4a0a1cec3d90e1a05941ce832318490e761e5832300ba2ee2190c3a100122e346168c1b225e318c1918c5f234605dc3828baf012a02043a1882f0f82143c04685c30a16045c5f5916922fd051e01f83d900aa1c2c38a8751028e1a9c0ce836b219a029c01587070cbe30a41e58fed15921a4c653419d98a2306462483cb0d222c720a3c03f00aa0f6438a870d0e161c1c13f8165028e19d401f805507b21c543868165028e06fc1d08177033a20ec3a08195219906761b587850cbe093c1318bba828f30649478bac80bb05144ba40558e0e474c01f86c70d76017402a8c35188e051c0c18343078a2fca0a3cc47037e) (ReplayFast.packedGroup 6 0x9ce88f91f28237046c60c4267807e0a6c38383bd0326063c1cc870d0e16116c3e1856d22aa30e45dc831f028a12444ad404d80122e0c5c4831f009906563dc87d0828f189c08982c524bd045e126811682371c146158bad028a24d41119159189d045e929803f21da0c640048b85170e05b402640818e6a20e43ad404d80122e245c5828b0cbe01345cf403f8102045c62c83d50d8e1aec01f90ab067a2fcc95d83e318d1020601f81110d8e1aec855833d022e002438287070102060488690df027e05040a880150236489c5c78c5317622f3c0568097004a051c9288c410cbe098c6398059054e099c2b78739011e085c633882f096e17dc3e0912518dd051e01f80810302443408d8bb121be05445e780250222489c08b8c5300122e3c3828707027e00540a086c70d7642ac19e870b185e0c7c10d8147032a310412e82a3047e31cc3528c710d1e2aea0cac285012e42b41318bc4828f046c08b8c53043600fc0889227063e1c140408181221a1b1c35d90ab067a0da44cf845b1335046e01f90ab022e0f540408181221a1b1c35d833d028e0654386870b063a046a0cac70b24a209fc5f58ba517d20f1c1b34147807e1b1c35d90ab067a045c1ea808103024434386870b08be046e2488272810300fc36386bb21560cf408b83d5032a0c9c10c8081183a314c08d8231185d046e1e78111244e05bc3828707063e0a145468a7b08ba450412f824b24223102040c327007e045c0ca8231007e1b1c35d90ab067a045c1ea82b108ba0c9c10c81950e0e117c1d08147059202240b5836d073a0f0408d90eb0101046e0b58c1717824a6c05b913281031c1c05083cb2152020453d8743049620bc5e4875502350f0601f870d0e1641c4248439d98360f24549436da1562f945f580a1252d0b26855814705921c3435987050d8e1c1c86f813f002a02fc0b4831700d207aa193c03f022e065401f82c9064e020c02543698e1a1c2c2484327807e0b2438687050e0e437c09f80bf210205a20cac6c70d7642ac19e83d500122e3c5c68b83032a0a1c1e3831d06d22664928821b1711065610c90ab00122e3c5c68b83064e0a1c0bd83d923922e1c1b483cb2422097c0ca90a8864f060486f8151028244348558009171a2e0c8ee8b7d17020a1c0bd802506da016439b883b0e820c9c5cb436d8012097c131921117150da68558009171a47245c18b8702f60f2c1b48b81016e0db40c68b9b0946020439f8743107220bc3b68755034203dc07c83190b3e0ac21b6c00921562e0c38290df0282066c3b88773105e206c3aa874501f2020428584970946170c5cd436980122e2c5c6870b20e22df413f836784c62842091c0a1064e172c870873e823702dc07b41178246046c11a81168237048c01f90ab0d8e1aec97a4117824649440048b951716045c08d43298e2e3132091c03f2156002436386bb0686048c1b3832904762e3a194d0ab030244343828707027e0ca400780b100910d9e3828707007e048c0c0813f001e02c485586c70d760d0c0048367008e2e3a1b3c7050e0e060409f800f01624434855804b065109ce13982b08653002438687050e162e245ca8b83064a22ec22d84911169048e01f800902462e3c11d800906522e3a0a3c1470561048e01f8123015e0b2402443298592492a190c0bf00350b26016870d0e0a1c1c91a414788b6051c18e8a9c84e7116c54e424d805e3fba0a3cbe717ca0f2418d8a86824742ac0048b89172a2e1c5c1829102e20c940268b9f0cbe494c5c5404d80121c1c14e8b97024612640408743105e1df402681ff037a06fc12e8b8a809b0a7400485f70d021a2434f84b5173a17f45c9403f807e01340048b85046200249048b84809b00fc0048147171e08c402641fb93ca289c1a98a08809b051c026800922a62e3a0a3c03f028e08c41394147849a0dac0a3804d007e494436386bb0e0e09cc1648329067a07ec38a83670cbe0c845f943678e0e2ff41e3831d14f50ca6803918320f907ee15386c70d761c1c19e82b1042a184490387c303f63164190d2bb0f9907ee383856d03f6317c88089968593051c1ea4273849a0dac0a3803f24a200243828707171a09cc1ea82c9078e2b0a164c0090f063f9a139c00907862e52126c03f24a200245c58231009a002401f9251171602b4871803f24a2051c61f83c707aa311c386870b175a093462886a718921244348847915f909360a3803f24a201341ea800917161b1c35d82a7049a00448c1820f200e0cf2126c00924a241f45c54147807e013413982c9028e0932164c03f24a200245c58147009909ce01f804d028e045a0fdc31d0f8506760c1808e828f08d48a9411784ce00245c98b97022e015614c861124fd01360268c69007e49446208055098a15bc60e816d18a6028492881fb04ce319c040874510361fec620870d0e0a1c1c635871f096e1784637856d0b922b8c2d1836706da1432026c05507b200fc9288009009a2e540a38c20822b070c0f3404d807e01541ec8115046200fc02a83d9022a4944139819d06d60b24026419d8e161a9c0ce8c3e85931c34382870b0e0e00b40159183006247cc249896508b62582139c03f00aa0f6408a92510e3e021c25b83290056435a124c2390095045692881150f061d4202ac05518d200fc9288c410492131202ac0550012)))) (q (q (ReplayFast.packedGroup 6 0x1c4a5e7c3a706020dea5e4c29b07792f169098162949b29341c98a0097830c74721453f899614fc2754bbf900e17ba5dec6c1062d2eee2c787129773163c2804bb789b215fa079c0bf026d03be079800f01dd1d9e3b387fe976b0a841dd4bb389a614025d8c3ed08452ebe35f9056975b1ee440a4bab8076103a209c66b0817102c009841297531d243938698974f1e643a54ba58dce415a5cfc58909a6140a5cec8070bd92e6e269850697330bec18b4b978dde14ea5cac6ef06792e4e268850484d33f641344b9189a2140a3c5c7730f152e3e36a8712971b06bc1eb4b8b8b1a2e1a5c4c7ff0b992e1e098857e970b1f8c2754b8385be0f6a5c0c2a107711dae3b5870896fb03942834b6189a615f259ac6b10e2506b60d681a7011d2bf616c83da95f70b641ec47f38f021fca573c2fb06f52b9616c86a695c7071412b4a7d85a20f5202eca7d00ba0c7c7784adf81ce140a567c4cd0aed2b0e2528778957702a40474ab78b16160a556c36b07492a66237847307ce06ea549ca9902ea2a4a54cca991c5a05f474f4a9982f605dc0bf8e2e952705e40bb8e5c950b027c049809d1b850e7e14383cb073d2a0e2c9816895032a047a284471e792a06218843b1e8129f602e8e5893f316d426c857c93eb06240628136892719ac24949a5810e021434249a381960bec09b499f89b2161c2d5857c933b02fc0c08151026d266e0f281e705fa0c5a40dc03b103524de1488177126d185e30b861d0d9d26662f586ce932f165483549938b2e1c4a4c8c3f107de1b3a4c3c591091525ce268850092cb12d4211496189fe1c4a4adc191020d255e0af8712928f0a7434f82e692730c6c88a493584f21c4a499c5950e25234e1d5808e9097064c42548cf8ffa1042394c01f028a0f0a1b7c72906dd1a1e25b8686866b0cd419686ce90970aa48014849863e1d0c423d0cf03f9211625984209013202488a4841863e1d0a41dc47d00b520e62ca8502906b14bc210482f87ca146c210482d87ca1032415c019081d20a680681e6904f1b44389468785521a1a40ec0dd03ae006a2b4c0f925020482006c5690019206e27e8410902f142c2fb8428902700540f54811a01a07aa405c18f21a520263bf874f06b1200e15483ba90030054063831703d51ea63d486ae8e7344243a143a187ca104202cc05907421ce23fec3eb07d21b3a3fdc03504fa122403747f984fa1c4a3fbc04321921d0a3fad0b50e66010a1cec03307390d0608486ef06750ce619c86c106810d9e0bf83668fd712ac891436d80260db23f3c02d00911f7604d91388fb30a1494645338a6614d23ebc287257d1f5625191248fa718c481247d18b3240c23e6c03920451f2e383903a8f8f05bc07c47c3810a421a3e0c44d20351eee41a882a8f7320d440447b790821f4a3b3c8410ecd1e9e41787a68e9b20bc3a6477990721de23d8c7bb0f611e863dd87a08f1f1eec3c7476b8f761daa3dac80310011eae40187f48f53200c3f5479990061f9a3c6c8030fad1e1640187ca8ed3200c3b44783904e205a3c0c8270fa91df6413880a8e3b212c38e47739096204a3aec84b10211d6e3dc87dc8eaf1ff440e47558ffa1eaa3a8c81b0ff51d3e40d87a88e132124384474b908e1c223a4c8450e111abe41686ae8e3b20a4357400d8e3a00321e1c09b07851d161b58177051a0e7a3a1c0bb22151d062cb90588dff1b9c37f473f8bb240b239ec6d11ff91cde01c902e86fb1c1c1be45038da6140a2bfc7050afd160638285808b071c142c1457d8e0a15f2284c6d30a11141636985048a031b4c28045078da6141a18bc6d5062d1bf636886fc8e031b4438043838e0e0e0a1bfc70706fd0dee383837a8b0b1c142c2404b88aa012a39ac49b190d1cbe00491be8e2f0fb4805403180623fda38ac009173d1ace0048b9a8cef00245cc467580122e5a339c009172917f60048b928b4700245c845a180122e322b7c009171515ae0048b888a1b00245c344c580122e0a241c0091701117e0048b7c88b300245c243e380122e3a1e2c00917390e760ad839c8787476c02143c18306434a1d0c82f0e5e010a1cec0a900da01ac7eb81b482370c6c08d419ba49a066a1b6c01903d50da600b842286cf0d9c07f875905620e921b3c5a125460e92194c1870bb206d2193c1870b850b2610e9144858b16fc2e084d90b050ac63fe87b682370a440bb92c7023642b2139d26d0f01045e10d811684cf05d40a3c31f2195046e3be882f0f65045e1108d3280bb0c6c18e8e3e809b0c9404e817b2195012e01f86c70d76012c85586728097494c01f829b0e0e045c1de8193031e05ac04583b5212e43b41cc804d00ba00ac0a3811b25be1a1416f804a828f00fc876811705361c1c1de816b031e013404583b50e0a1b0c35d8147007e43b408b829b0e0e0ef40b5818f009a017401590970095046e0b5808b08ba15b48aa8c39189a0ca414581bf0e7a1a2464b8ca30bee19da02ec03f05361c1c08b83bd032605ac04590ed055a046c6008bff1822300c96f8ba70516457c94f8689012a088c02e411b8e1a00fc8768165022e0a6c38383bd02d6063c026808b076a1c1436186bb04ce046c0a3c2df04821a140a3411b822e1c3401f90ed02ca099c14d8707077a05ac0c7804d01160ed484b87050236197c089868505b209cc4b2824b128d) (q (ReplayFast.packedGroup 6 0x6348165007831a401a72ec5991cb943ae0c1810897c302bc5f050e98c6617ba5fdc2a717f5200e0c98802970f16345c34051815e0142873c09325391f0e05587c282771c14383813d002e04ec0458473031600fa2bcc18d0af1409630590249fbb0a7c7ee4f2d807a103a794cf2d1e5210c469350d1a1a2437c03750e38c9e108a870c46f08da134c1f38506a1bf004400990db84ae023423650d782621602868c085010e095c00c846c905f12cc41750cf835e31d2866c13120e1432e180833aa17f1a640cb82ad07b542ee2ac9056a167194462950b18c621bf2857c3ff0bd91fd60e1821280ef1b2c3154075863e088405b802100ee03dc03d80750fea07f203bc02104421d6480b90b50e6207f403b8042a15b1b3419f50ab85f60df2852c22f2461428625b81930b7d32260df8c88a13f25f41c58ae09d17100c2f94dad872a0e5c4f44c2f9b5a30bc745509b8b1e140a84cc6df0db62de284bc8f50806240a844c43720051f4e77487d29e3f0e0413687ca8f833ba46b987c11af13ba678f8ee880b3007c02c50878bea208c34b4579819a15e2841d0cf01f9066e05d8145012a066a840c02d1fe941f64a08403128541e611e826d20ef07140f3507189a615fa020c099093e0102835c5e90035416646288af069224b2820c381077940ee3078964a06306b42d88108a05f072c82043a385220e8a02cc09300b1066e0b783c903364292816c4af0af616fa172c2e50cd20baa778c0b1036606e417282eb0d03164c778467f8cfe023434050258d7a1ad436186c9046e41b414c82109bdb02bc6f64db78c0236da811c5950a0d40862158d70a0371334274500b8ffe174a41fc83f0ba5401e2bd81388f8f142c3e345698ada15a26d6c14b028636b2801d003088611247d150039efe113c7c24ffd85260a2c7984ff98dde0d0a7fbc59717210206012814901ad00a601480809fdf15942b18d058b2a13442834d039a06341c2158d049fcf0a147f34fed8856339a76bc4351dad3f9e1458d208e471c8c2634fcb84963f2a63dc09d043a0a143bc8c7b0e5600040214fdf887211146a74fd99fb23e042288f849fb3111c2248fa69faf10c421e843b1f293c7e21d8437087a3eda560c28b15813bd66b2842d1ab13bc633487129dd7012c3394ec59ad211ec65e4ec39d8610dc7624ee99dd211342278fa69dd33e7c2288fa29daf10bc6a94e9f8d921af429b4e958daa3f92316c2910bfd18a631686bd0c513a262ca8b909d0b05bc7414db59d0a3a240a48db49d0b052c0a18daa9cbb19ac03484949cb332bc6628ca91c9b05146614caf9c9a32bc0a48cee9c9b052c0a18cac9c87162c5c74e2f886e110c7084ccb999a10ac6654e098a7a065c82e4e038dce1bf26fcc6e90df91ea62c687128a271b7c3d485129bdb0904027439f82e20e7a651c3c704360b0241dc5230211020604c8179029215b441d80811945370e2c681689b6f0a4c0fc4db181e203ac6d3c5970a01368e30a8c2499db021c0428688994f0f9c2354ca582e20f248734ca38172052409045798af204fa64dd06d041d32661e382290581325e2b68124992b05fc14a83a4992705d405d80fe992305f49144c8f89b632361fa86ce99170f9c01d801a99130a2c0ff456982ea02ec0a18568990f1b547f94c8582ca48345414c838e921e0c3304885910a015c4294c818e0e1c4a63fc6d90df131e626886ef0d9d31de20085ec98eb164c2f04c73976214ea638c3ff18df190c2f64c6b830a2fd2634c63f18cf10045ce44e789ce17ca632c16502c600cc0374c638bda11fc630c78d1019317e377853098bb19ac034827e98b700dc03948238f72208a62cc65f1dd5315e730831b1c8d315662a8da308ee367a62ac47908f6399a394c16d0e51314e37286fc98a3397418f8ef4989f0b9c1ed45cd897a1732626c1b507ad312e5d3853e9893155c5d24c4788061abe3578c458f3213a2621c59909211e7e3be879e9883163c2a98b908ae3116c2b84c3f8496116c78f8e4d064a3b5a3f4c7a10fd11ebe30386ce86e7092c1b986630f061eba61ec38903a530ce61e8358986330cc6188df9029236c2619cc331d0930f63aa8732987709341ed4c398f3213aa61bc4d90b052e165c28842986b2e9c2744c339bda052c6d34c31828605146c64c2f829236da616c29f03960842615c22f022926b614c81c3045e08421b7c3ff1359074e125836e83a307440e986ce98531b3c0e98380984f0a0c9144c25838608cc1084c238bb21702610c4a522f9307e23684730b162eda60ec4a30ef1306e74b847b1d29171e148817f2311169e2e385a684df02ac137806e9833062c1bc8136982f06140474c158162304e0c3808e982312d42134c0f852e09b4606c1c504a9302e00b8bef1f9e03b2604cc091a7608847744c098452086c1138d1c970f13645c34adf8b26154c2688ade980f11e423b8d8e980b3824706865f1c05300e0548d94980315b42304bff889a110c7344bfd807203c25fdc621042d2fe604281b897ef1d8439d805a97eb0a840474bf399da197c672424f84c606fc1274bf1807a006a5f7c5e70dda1b3a5f6c2d70cd6019413f411d811a021c08e4beb8d220b025f4c51b17cf12cc2134bb1895a2ec25f2c16f228e03f25f1c37920852f8614c823505cd2f6613d8bd5815601ba5e9c3d702ba) (ReplayFast.packedGroup 6 0x13aa96ac0d120c54b4e17d87caa5a3151447d4b0d962a0e3c5144a1f961a0e3c50f4aa781a20c5a550c0f1259527165538347138926f65508347137920fe3928821217e20fa93fd2cb207f00dc0b34b05a4fe2c125dac381176a0df252ac2b70d2d207e3ae881e948319c45b642f7895e11b217ac3fd207d03565208a54801b13ac17b82f5001a0352967c1c5251d4b36266845b0a960ff425e84e908fe1e043f252cb82c6059c054806ea1972f3c81791cb025a04a41d390cb06721bbc0844a57899a3f4a507ca0f14ae0e3c4f452c9a05614c2882d1050df1298e2a8854f14c546561a99194a22724842a5890496af12bc2e04b47a5360dea59ecb3d0a96444a59ecb3d0a9e2d5a59ecb3d0a922d1a963c4210c510136148804c96af15045ab52c58dba4b0636c8ab8a57f472c1d3812902120ce295ec6710cc54aee36e9068a56f18ac31282070d094abe17d92ad81ce0c5a955ca710b3e29b2954ca59071e27aa952d2a5114d279e4f3838f14a94a962a388a2a547158c280529f825a492a94ec54912154a6e183830900354a5e459834710dd2a2e36e86db15154a4e94b9292990b40ac2378c850a754a5e1df9249252b0d144615293a492239a7e6c4c31f994a3e14b8256a51b0fdc00d4fc7907a1fb47e3845b11f11fbe2cf87ef1f8d4a2e1c6839314214a260d583d8a50f13442aa8500a50718ac3139281896a1082827c0890326413a93fc345154149f61a48ab2a4f30d2455a525f8602497a8edc3a7179e1bbc8ed473d8ca21cf293ac3010dd2497a938c6ed22f949be1d383d6a2ef13448bb526d9f1e3e842188d70a4d7199c41352678cd232028bbc55522ed49961c98a3692970e4c4a5525fa3b60dea507c38d0726283a92ec6ed0bd21b3a92cc3bb209d494e0199251815601aa927c6eb0ac548ce36486bf246549360ab8506a4970e0481b837ca4930d4c1a488b2a48f190c2a892458bde490e7ed86f8a467082c31747b98da6199c2ca8c808873112c22284391efd1e763ce87b9062648cc2f94bab8b12134c5d55241908648fe3dc923d87fe17ca91ac6eb0d9d2eae2808b9f07ce2eaa919c3f901a2141a918c58909a648be01e80390a0d48ae368870706021ba43675117a22e299a572c66915c9489e26592238802488663b8c45988a203290fc631202148762008c34a437152c20084e8a42f1c1c7f25213899a30d2908c403173947261d382092391483e1a489f09fc30e4c8d4430f861e3f82906c39323d11d2e1c7874aa4170d5c4ca5147a28e210a903c0a900d548162c885dc8ccb091433251c5a38a2032901c301179e0e9c374902f067547fe374833aa3f70d244f751f3874e47be16f83d4a3db1bb419f51eb811206ca8f4c643235145f65e783a723b51e2e2f985ef07f218c424a86a30d56014c33782ad0cc21e2c135406380c645f28f3c2df0d4d479682583daa3bf1ba486d51dd85c20b3404751dba05e432a8ecc8430f7247563218c7698c3120463085f2a39b1ee485885eea31f00d403950dfa39a210a646c3f31919436e32986fca1a3436c86f90d1231d474e3688c80a39b1ee474551cb86020e9c1be51c98dda432a8e3c0d12389463e098917c84d3015c13450db802a005c86d4b09806a01b2551ca6515462c2251ed18f14791e7e3cf8312a38b1e6427751bf87ea17aa54dcaff068a2a6a543c349150d28ee527834d147546f62b28c5ea3770d4c58051b9874e0f525d3cba709dd2e162658b84a36f1bac31251b587da12b423651b3826215fc35b8c8095470d1455151b18dca18ba8b7c085010e45ba8d7c2f1099e144a8d6c6eb0c5d469e7e785010a060f9c06f801aa34b1b6c36e8aaaa337022c1dd43218a02140c1f3832096fb16542048b7c902b20543dc85ec8bbf26742ef4c858116041a5c4c1af19091fbe3f78b88a32b0d544d5519386a227728c8c01303d1463e1a98349151146361a988e8a3170d4c58a4a8d86922a328c2c4cb0f75460e26d801a94a31dcc40f4a3d94a20d3451e517f869a28fa8bec0f102cd45ee00b801301e145e61c3839512d945de3738530a2e31e64406516f84ba006423946498c921be2520c34d148145ae2588684a2d3323c239516790421a528b1c53d20bd457e3728624a2ab1bf438186e70ab9453e0698866a0a7006c18487d389ba1b3a3e0c7d30f812b3e2668acf20a613a28a6c0bd067d2e5e26e8103172d452e01e8410a293199440a91478f7231da8a2c4b10d4d450665083d4a27719c45a54603882e180a89cc401207d44de210862ea26714f482b51318f762052897c181011d259e1c3839512cd44ae2a0890a975b2eb42f7512790661be2892c63f18ed448e0cc814ea2430b641ea47678332174c3b3814ea23f0214041825d002a04da88bc349116d444e482854711f5444620085f2a21b0e1c1ca8962a207440c44e510b85461a12882c6dd1485440e1a68a42990b164c642481d83be2072133c22104cd200605e8800a203025c8a74ca3850e328a87fc70b0739051e110814699330a1c64c437387120dca5f5c0a517d5169e24e85a6955b028488147d9851a2ab2164c285059102e604e87d8810302e40404ed7887a3b5a7eccfd71fb1325e0bc8c9698f31b4c63c4c23830e308a87dc28d24b91f5e05087d6a1f30a3c8f350d78b1a435a866c589219941e601e9078a05b))) (q (q (ReplayFast.packedGroup 6 0x3600687ed0b0246148c6889907260d247f086350c8a18f43dc8aab16b647244e447b99f8e1ee449549b986a6281a3f6c831115d1bde37b8fe08b0316043f691db13724c2493e9184937320c498488a48fdb00344dc91850fda20c48c28581001a26e44528b550db649141a48635156649c45b24581951a2a9c2c08831230a43441a984d10dde1b4c61481311629434626886ef0da630a409888a4954f2a342c091851062018c8c588a480c71e7409884d9170e16341be924b0b0616dc2da83b1002200642368063011d2a3600689b9151a462c8c24a8d906200344dc8a708b0346144188a8d230a20c48818580951b2a3435bc131154e2e1a2c0d18510622a3438381310b1a4c641be8381176a1adc82781850b0243440b284850e25440e4dc8a8c954f16dc5da49b989a64c62418d2ad00191fb62a389088aeb17cc22d88050fda15d238ecb13071e289a202c1d703be006a1fdc7cb02a20c5a006d185154e241c4dc930922e215340a089db0c863f845388a43220a133436e88331062488438e87e107f6101400649dba41e27aa4dcc907154e461497391cd0a9a26e492286dd118926e636a854d0c7a191448d866513721f2c18b8151170624aa4dcc9b91602276a553d1852612241c553928723b141161a98a70961b49248814aa7920e2c342a688430fc62a9c48d4b0d920e2c34266854d0c864112943d28b2551496e1a98a66a48329e494a8b1ea47b199c24a51cd85f645c63ce91709d17100c8e28e8aa30b1324496517f89b62fba8b8cbcf074e40bc92f86ef257d45a61c791318c7a46a2546ca8d06a645fa546ca8d14a541162f78e09a5c220324f0c4cd25b109868d48261177e208240ac9e106a62812331c8150cc5312e32292448f17122c22a878a988b1b8c3574a878726437c5434bf99fb617ba580c667242d13a62748a57a2e217ca3f9c7f308fd29066228e8a8f77155438044c98992248a3cec015253d1e0e3dd88428a7f29045b844c98a7e132437391cd108514fe29f84c90f06480c52b8bf90b2e210c625879d099e2c023cec79d1555312e559879d85de473435f879c97f3480c4218af9120e13344888b01918a1eee17786e30f752be65aa8ab316860bbc371918494af14fc18684c90f061c1c098858d26321afc36684d309c2492c52b8a5125e9295e098838106fa0eac368858d190219b48228bf508ca435c2ce830d25de382482b453f915e132417d92d3062e04c406880e70a7e2d546258b4294631e1440644c98f0613245808a5715f228c437386ff0dfa299c31884cd26052c063c184c915f21b9c90186d1026216345c384d90b6a16dc2c18c290612041c5809045011e0ea48a0837e96031b9c8da846d0a6e004c2aa8aa095f31b9c368870705f61d0496983170dfa04c40ab80e302a205641ed83d719020a6c11e86a103ce19b41738019010e10448b4848c8993132429f88af14af0e4c44c453f85f64b4c18b811101a2039c488925b0fe21f8c29f890694a316649354a2594de0e4c5124a3194520e4c53844c98992246a370c455091913263c181310b1a4c6496984c90d921b34269838106fa492c97a83ab205e091409892d30b1a480c383904524d62fd423290d7109612cc8d886e114ee0e4c51a46e194a20e4c51889f10dc219c417791310cc529464f58a750c6619c41308a510cc51e0e98d8a5717f22c043c192d70e921df491e85f3250e1004593478397f24c6c52b8af91602296494592870f062c2a580cb0111f2490496bc38d25514a5e8588fe0a50f1b9c2cb8555250e1c041fc921e95f3295c98d8bf915f228a4597838f24812be65298af914120e4c9204fe384661bf25d4c63f17512c065808b11162a2964267859f25163f8a52bd31b17f223a494b87411236226447c8a57120d4a5e5fc889905f60e3c96b9296a6371664383926b263624aa34bc38f0e921df489242618d2e09845d6cbad0cc509ae22a82b7071e1c243c7826b00a61d243be85f307f2123298dc89911d20e3c39288210c7e3f32843c63f210d4c5e40385f2a52f20f43f6891b24b6244292cd297068a0d444354bf98da204c42c68bf924b21b9c5c384d90b6a160c614846d05f60c2400983e725964a1c0785259a6321b349844bf98b1a04c436893170dce2e1c26c85b7156e119c61483012536019c92c8bf902c930a63838c2924954c5e09893170d9a1f2a868c58d026243442c053198b1a04c45c58583209e2d5a98bc131156e2e2c232904f0b814c562c6813105f642ac5da904f030a1604989c48502c94c46200901a9047208c34c530f8802484a986c0ad02d1459e261863f18d2459a97dc4010c7e4bea985c345116d4c2609887ca954f13345535307a5f213b2966c45b08fd2b3e26592208f074b3446c466588b6100c80d8acf0fca04443c1866507014c163fe840ea607152c9114b05960a298297fc70724960e0400a92fea603264421452ff8032138c0e852fd88064bee80d92f9a2e217d250fc4031d1620343be87990e9213a42658a1ea5ef14d429b84b30b7d4bd6008801515413e261fe8f8d1f1211e46e752ef82c6059401980f0a5db0a9c64d52eb810e1702973c13125a5295e17d838f107a1fb496b8a56a5cb0d3c45952e38192042a970c799154d4b7e257846ea5bb136c36752db90864b663f18aa6a5af04443e54aa7954e) (ReplayFast.packedGroup 6 0x2a1c8fd478b94a628e452784cd0deb1b74623426b8d722c043d540d58ae607ec18082fb00c609ac1a989eb06a6239406a426b83f60bec03186f304d629622b9c06303f60bec1808a3c83f715cc03189e10f161bd44de81fb250e4c3a0fdc6f303f51e2e3c589e1139a1e2c031857313c21bd44de86f520891e2e2b9806313c21bd44de878b1412210e26684010c8648823c5c57313c21bd44de8b150cca2364266800d0b264a1c3c546f58daa2c0442193090dea2244332888a8deb0e3c37a838f21be23ba421d3090daa2c0442188de93c315cc03189e11616496c03149bd8e9626f24f0c8db111a0e3c36a8b010e921df463888ea93770a6c1dd48438cca23622b9c0630ae61e7c03185731086496c472835313d523961c7863d228d210e508863d1fc229623cfcb1d06a629da2b9c063261215cc48346f5899a4b6a2b9c5730dea22542b986f5071e210c4f089168deb45a444c457391ca4bec58a41298c7a4912031c00d00c61b3417686b905f60c0409489bb1602279c37a8a1f14f206bc2b98ab1068e2e0c4e546f5801a06bc2c98a1b164a299450f8b4108b60ffc3cf8c6101a21bd250fc1af171616bc2d691e493cf1ae4580830105f6283c3d58aa313ce287c53049e7941e279a50fca4108062a6a4ddc063025226ea4f3d0df14b526ee5578b51001a289c45dcb690ae7100452044e982624c4c2c1426b86024a4a094c00d189204a400685930e0e209c336830105f60c2413581af17064bbc088813109d226ec86784cd0b3a15ca135c129001a164c38388270cda09ac18086c10dfa194c92c426b825200342c98707104e19b418082fb06120bb413581af17064bbc09884e9117626ea135c1290f560bec18082ed04d6287c45dc4cd14ba29b4521840318891eae17d83090d9a00342c981311716160c2d6846d00262a82135c2fb14cd04a60068c49001a0c2409481af14520ddc1eb41298d720034580830105f60bb413581290f56279c45d8a3f146922ee36092968f571eac45d834511bd28fe1c6930e93cf1334200878313ce484a3d5ca6914de28fc26586e321864492135c6b916020c0417d826b0e39180e33886028e3b2c14450930b16062c1c54484cf0c7e1eaa135c00d0253164c38388270d821b340988b8b0b0612140b285d920ad018e1358063138a003452f871d035e164c38390cf14ae16c40948b8f23ca19b238ec00d144e1c743328a15139a2bfa54fc66d0e251c7638e8a61a1be2cb252fc26b138a2412513c5ab170d018e13589c5144e018c5a88a57801a4c240d7879d0b26433c2ce92ef022224642668572944f018c5a893090daa2da4266800d035e164c86785e50b3a145428e8c29022215ca031c063120a289c33387071d2a2da4507930e9483295c80d4a2780c6289c4824a338802421a513ca41144e4bec5194a4194820e3c9878b6894832c4c97d8b1a946b282497d8a0c938b3124006426b84d62902137c00d035e164c925838102ca004413783da937b00342c9813125ea492a4ddc9bd1376297c1a38a9e937b133c5338aa51386191c3d5c6e30f5513a64de84e9138a29a24dec9bd14c1287e51a8b3b143e2ca251aca35165d29063e5813114822d0c59f866516552d0e3e58111099e2d0c33288f896872c9c7e9923f0fe129065978b55146b2d0c20184cb148109ae1358a34825304a48274aaf96be2d445bd8a8d89961e0a3c5c667186a1d241fc877d0f151d2e333874b001928d65af8b5109d3132c20084e88e97164c09891b306fa0e0482385ad0b5e2fd234bc131190a0df41d883b320d509ae006869704d6164c383926b0e9528a600681af0b264b4c97747ab85de46aa3a5c5670e96133451a86e50f061eaa3a5c6d1001a2d3c3a586e525fe04a455747ab951a2dda135c707001a164c935869704d61eac5144a35880242c49104a29963a28d44e6c38f261d1eae97d826a8f07100431f922084d71c1c006859324d62d3c13586e50e9728741308b4a84d7159c00686d10b264bfc0888a1d16162cfc3a584cf0f5609ac2bb46978e0e00342c9926b0d2e2be43c186e5168627345a98b6309962a324e6c9cd14511e0e9018782955f06bc1eb83db0dfa0ea411e82e7219e289604385c28f0722445a189cd155e2d4c2658b65144a1e0c5374b65862e1bf4068863108024c1a4e6c26116aa2d9426590b3139a19047f085ef1c1229c257cc13106fa0ea41d5906a8d2f1c1c006859324d63f1c57c927507620ecc8358b1514520e3c34b8b530996487257cc00d0e0e164c4138c85162a3f1c868838d15f2210a868cb1521a2132c5aa50d191221d2c3cc84eb01a20c5c5384fc7801a164c38388271f8e49d41d883b3168641ae0068131208e023c23285ad21ad3f1e5a18c858f3a00342c98131262a2ed40d392ee8fc7430c87445738ae61fc43f19310951b100431b922084c318cc33882608d6f165c28140638e0e04c426c86b700c6492c1c086ef0daa074237ac05302d1003654691850dea003418092788f3f0e4c3cf85f28deb2a348c2800d0602483c7f086f5248d2a9e96f8c84951b003417d88ae940f1bac36789c98bce41aa102c5e9040a18aa418d25d0035018e03186b68fdb0d3c4e947b9880e141a006c00d1245191626885070b0300f420784c98032079a006c831099200342c091db20b116063f6918d2309)) (q (ReplayFast.packedGroup 6 0xfa7e9c6cb0d7a0cf27e3c61f0d9d3d0e0d78a829d731d2c2c189f9031a023a733c6ed0c5538260d583da97fb05a40b280bf17f9321601d80f094e329c400d4acb95962c7a630c18502c1312e2908990988f136c1fb49bd8dde4b72248d099092122764de889d232a482a622d2e510dd310e0a890ab030a2ed2614c2f917dd09961258264981316ac5db4bafa18e035a3e7c5a10f9e117a3e9c6eb0fa52e1e0c9837c8deb18a446f8716825f04bc37a4b7d91be4b1a5bbc71324ae05920c4c18902112dd6044926296cb0e1450047cfa1821f3c131856e96c7071412d4b5b8b7e317a5aac189018a041a5a9c18b027d2cae0b28169165602fc8fa803b007e2d2e1f3801a96872cbc45749eb87120e1c4f54b4195fe0aa48e74b3b816e03e2597c35511012cae00c80150e0a04fc86a808b165342e401f4b1d87e611aa58dc507162b1b3418b4b13867e0cec582c18f021128960418a2496070a94108489da32a2272580cb570b052bfe1548688824f12cc21140cf824e058c0c180ce94b3296451b4af98a2244b2565caf507362af2559c36b10d92ac61ab888086830d0419c4aa3869a2682550cd351e7e10c47a14a9b885e358254bc9650d5129c62c68a70951313740674a7189c204bc5388a8785ee160a538c58d0afe04bc00d47a98e0a1ea2537c12b0afd29a61c4838f1595299e3768a390d9d29961f28a4e935326844d4839b135529862a8929c94bf0cfc06486ce94b7021404183b894b3092c57a4a578dde1f4a529c0dd0035293e17e82ff003528e61818a38948733b43534a3f8a4a28f628c86ce94771c748894a39860a006a51ac6890d5128a61538210944f12f42e9425384a6239a50fc6ef09ba0c143674a178b2e3f3c00d80df0a05283e34b9112941342842df85b903223fe24f3c0691885239647488e51259279696286f893c70f1c1e48eb893c30e6c46b49df8a964b424edc91b139b167c48849c58de21b3a4dec8ad2326239a4dcc8e711f7230c1a5887e91bb0d341ab886a90d321a4469cc09045a08a41118d0e90d34964434479d8b26209a060c0c101861b3a3c5c3050675124e2cc84928e9716342be46f7817e0592184c4bd06111bd6270857e89231b645ad430987fa152c7c643078752234a137c9070a822442129c3090a8623720d3c00d0b26018c29e905100c614f4006859304de0c043ce83070dea199c58085e50bba1ac40d3849102a60e04925902f04a640c419f46f580c614f413786f70dea1e2c3a588fa8deb1b4c180800d0b261bd247dc81511cb0d4c45748158a922c4237acc4109a21bbc37a8c288f1709bc496916300c51d2e18092ac8def018c34b878b00c609bc3a586f70dde44cc50787490efa44423c5c06304de1bdc377853d20ae241237bc06304de1d2c3c586f7102a150c4dc89e28def23642a186f714d9236692d8b0a8f17018c137878b22c628da3c5c26f00c61e2c3a58a791fc2228e31f8b7a860f0c04098838124960c1c129906a8f17018c29e905f04dd1d2e29e800d0602164c18b86f50f951b86370900084df018c29e800d0b2609bc3338b010bca177435c81a70e962ed40a9849189221b8654c8463201109be13786e1255e2c3238ec54f11191b8613780630d2f153c48346658a92153c47d45738a9e152450b43098a922c0a137c57304de4902183c00d209e069c2f1426f80c614f4006826f2266164c35f86c10a0619942f2426f84de018c0068c4911b22872137c00d0b26018c29e826f060e1a5c00643078d9a0c1c1848b7d0a02101c00d46978f161994370426f801a31242b9806304de14f434b8fe10c621c0a34bc541114509be29e826f001a164c38388270d2e1c722b9c0630ae6271449648df8dd6189a2b9c53d0ae52246448890491b3150444748918a82243a2b9c00d0b26179417d800d0b26069c5da81310ae602342e185dc8ae70eec094cae315cd018e0068573035e49bc031812909d322bc1a488c480c715cc274806290ef399c67084371cc513a600684e9001a210e2c990508a6314dc4ad85308ae7210c8c68572908704a445747f18262160a3d5c5930e2515ce2b9892c8f17164c2f24665834e05445da45738ae609bc2b9905f0cc91bd60a885e48ccb003403185930ae619942f281510dc32ebc84d46af810a020c1dd4665801a2ed48278577834e31d22b9c00d00c613a62ac892c84df1b0482b426b87ca10920fdd197048504a6957806281ab18dc5ba4063801a035403181290d9a0bb435c82fb060207ec50f826b13b62c0413784e907260d2486f8a9c89d3133452186f514b909be45283930692437c54b426b85f60c0488b41fb8e0e00342c980d502521ae4389830105f61b340d780630cda13a488b89db04d64834137412981aa018c09490cb03f6445c421826a84df13343c18a7684d72acc1a48a7083f704c457c826e8253003406a8063239a4c2409481fb0daa2c041358665153a06bc5c186d516021b74625887084d72acc0d78b830dba312c43b41fb801a473455281af17061b74625887282534c2406a800d0b261c1c5c780630cda04a400685931236133496c87f10f960c5c520811102ae0fe437085768253473455286dd02522d3a06ac57303f60c0417d86b905da018c06a8b0104d61e2c1a9878b1476100c3d589e513be133436e86ae8f570e3c86f478b8f16) (ReplayFast.packedGroup 6 0x36d637487009b5f05246d74cc59c9a3312123cdb5048d01de3608076977b2ef437e520b8b82480e2c38582a3f72fcc66e4d0d9a1a197c68f47d589a2154c29b47bf8faa1efc64b51db89b21612185c019002e0c2a8ecc669104d2ade00b84df156e47ec2be51d588ca16b42be51c38b5a1782873d26121cd402e634900aa1d318bc32a4fdb9fb643a24ddc18507a226ea882c62f0cb1430e57f86a6a14f0a141604f41a54e0b02747c0b701f53a1e1aa88789c6b154447f4dffa18617b2352c67d0d49276e4ed89229bef029485348df8cba237a4ebc18113ad264e36989929beb18bc64d832b0d9d37ce28d871699370a9464d4df18da60cec19f818f14be31e40844265871209926f4cb9d224d20ae008882a9b67110c7a04a5794ae006a411c8230be92e1e0c68b86963b136458e46038c76180a6d4ca0b04962b1a6d2c17502da05e471a4d07813a02840528d0699b305d40b68cd899cb126c24f8f46999f1c440b24cc98da61c148824cc78b0e164c09c40a78e2209fa015c02b014d330e59483e7007d33068ea854f2485329e620858f0aa62ebe01d85008ae3133c2b8489b896e035a3b7c0bf018615fa3b6c5970a0d1d3642b8865069a214a0a1c14b02863692325c29103f908163758205230a006a324c6530e050dc61b88149028636ca1b8cda902963a1a123c2471b21068e0d18d86855f365c6fa81451bfd091e6fe81451be1068e6f581451bed05360a581491d1d036e323863f13b1035e15486848103337c60c8cdc80bf1b4c5dd4025832e00942c784fd0bc9014e0e88254804b02548ec814d00a63d0c02f802509ca17141df8baf01b6065c2c781a30ee21dbc3a691c301ae020402d80b5023e178493d8ce719ae11e48038ce4823f163c2f240db89ca17141df809500be00940cb80531e8605342c781a30ee247443a6804301b60d5443285590bc9017e0cb91d9188205342c785e50ab2017c0cb85e10bca20bc0298f43003e047c0b6816f1986062444d8de8823f065c2f2853d077e0fe442e83c310ca192c36d811f033f2e74419411f8c920d3c1b8405f8b1e47640a68c41032e17942f085c500be0abc660405f99a220bc666849b012a0efc0c491e324f6330c8e58015001e005c05a816d033e1dbc3b690fd23861de408f82471be6017a123c28104be091c66342af8b1e02548ec814d032e17942ac85e1105e3334668843519a6126c1df85c502de067c3b7876d0eee470c3bc875b194e131c02f868b055e197411e8cc8994f014c7a18cd10bc211d423c84bf199e218c2578ca70b5e47928ebc6110421379e2b381389163098c14182ba87b307448214349a54e0aea09dc13b08b10536369858f23b2065c2f284fd1bce1784417814b028a05040298cc3031a053433583d8829b47640cb858f0bca13f436985590692379c0a683f91162199c494863f2021379e0a5920a916323dc02b8896913710dc6f34349832e163c2f284fd0ab2154c2f0882f23b20d221ecc3d9026e20f600791da86e30f6c462837120c622ba1b8cb2f05be24aa1a4c19707ae0e641ed8145029a20f48eb834911620c641b89203241a226a1b8c2f306e1480e0c98b99179122c60cb83d7073205140a6920320c62e6418b88b105da0dc2901c19707ae02549014349832e0f5c04a830d0692480e901920d874e4162905c4830e250f660c6866b2416103c00b83d8a417063400783d9827216b486380b3060e0f62901c14b028a014c7a183bf0b8a330c0c68189026e02d490191b71981331e12a8cc6a407052c9018437236e379a901d1b71bd137ce23a840e998737c46f98437198547ee0c68136a3c7064408650a78512429c5f54baf816e2eba8edc017081d473600c8017239947660cb9161015e0f6a5d7c16f029600945d781a0a39b0c2c3fe51b782de478c07b4ef785060b02769ced30cbe3bda777c31f1ddd46ce0e5829f041d0626062818881e300b40785195895a0fb4214519383ca04548c6c2f900720c5a0ccc8e912460664433518b817a042a8a0c30722822b9a0f5c03d03d546162f3841d0c5545c6073906285ef1b242bf858307ea0bda8b4c6cd0d8214d2614c6d51851458e0c29133815a06d231ec63d0802153c2fa8fdb0c9144961048338a2470ebc1e950a9814a12748545117a3ae0dc2721c7051c853ec680492c89d7700f45a54eb7894612742558fb09d3b060409b4e9ba0da084a715c6150b791e6e3ad879a83c7078c5cc90428ea71d4c86280d88a233a6c71585111d3938ce75d8eb70a2238ca838c58920e124ce33389329ddf0c74777511388623e42888c3d1048544162c487129c8b0c7418d8e44a207034c27750ff8d961af419f50ed88de199c54c4a298c4228a286fd06303d1435e1c89122a1a31c3c87f4beb85122faa3ecc1770fb10b2618f82c8a1331b9c84c449380d2124a3f8c58d0fe130262c38c08825f16340974bb38b122eca605c0bd21d51fae00c8c0a891f0a543f5448d891e1c4424647c58c0230843e281fca1971dfc3988043000607e2863c2d7058e023a81ec03b207a03b284cc5570e01421e17f8316a0d70e2c39248a191420d5443950518112022c3424a9b9fb2355454d8d78a09f040c29b9045824e14d252bca3914ad40c620f867b236d029e053806ea00306bc5c149e393c63ce41e78ebe9d73163475c4ff9a1da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49ec325c44d1b2d18e625a8101053a169207ec241046a18a2028c0fd0c72366c00980511b160fb46c983e51b1e365424c864b087e365a325d1d7240236140508be92526183c30a8d9d1b0e1a443bc83cf0436467a31cc0fd07ca20646c745278c72179207ec4b3024e108428d8d9701fa361c30a8d9b08963652091c10105020a2432540fd896610842978d810a4e142c09385f7240236140808ba31742365407e80a30eae366c304860f202a3674149912d25a2048c6c18d8d043200bc1bb804714ce424a3abc0fd1b2a12cc9008d8502020e0c0918281050a192e2d28d8a8247049c2fb84b30842142c2978d8102de192c6c680a322ea44b46c481231b0503f66ca92011b0a12cc210852f1b0205bc28581270bee01fc24f8d9d2076366c1c1831f01f9192e19290830c950e0e10f824d1b1504060808ca90106465a080cd950146238c6c881011b0e022c2268443089e365c6c78d9b0b7a49cc41785f70c1e142c2918d991b3a36043ab829325a244b46c6818b1b05028e04f80a3070528a60e2826d04ad238e6ca92711b2a020c9434757894e364425584a31b3a364c1f6903a83a3074412e46398e221aaa247c0a1013a0e0e6c29201195106461449312820304040c88ca904664bfc6cd432f884e36420c8c231020304046128ca8820304041c181831b0a026c0c88d99031e3634559816b00861cc48e8874f065e46cc6c4828d06bf12746ca432f8706060c6c2818f1b1a2acc18c83c906be2cbc1ac4101870602245d18ba10046363c0e18211041e1bb4197810117e10e0e6128d81011232a41c186391b2e114421d8d9b1b4636421c1cd85030a36340c38d990302360c04483830422083c51485f7063236743a184ab052a1d6498782b10eae027424743839b0a06146c681811b062acc0e681cb0706362231cc6391b3a070c51446399952026c0b5915b11c648b4000913505120a3c31c8d8b26123622916cab302d6026c47187f72146360c14a818b1b192ace5598219184b020c02742298452362a559c0891566366c6128ab31b3618546549151a53a3642559c22d195128a604482110c22366c5148d9101064544970438387062aca8adc4a9095612946c88df39b3237cc6c9448f891e362a86fd0a3013e3652847c7210581238e18c8089211d18e631c8d9b195202240e193111b4636442188d8f007a437a31cc8e31b3a32a431c8c99887a3642471cca9261608b46c6831d1b1a026c0b5915b056248b231cd311063232a404d8197038636340b58621145226b410c8d8b07a6456c1e588e30e421d541af863919314c4e34782c0a623065c6c690a51b160f4c1e5831d11654c3e05d816b063a44d2985c28f052a0a246c48d8d1b164c2685283b3181d4c1e9398d8ea5ff113c6ca52fb808e32a297ac4b508514b9e0c7810ea5c310f465452df815e08d48a8419d8162067296ec4371b214b6e2218d8ea5b308e421a8d9a8f2f1d3c3cb52d7863a360280fd01f22294b4e0098048908f11046c740fd908e03f240cc4411b2919e66ce8691093e02942fb8281011a142c40c8d8102f64b446c3829f1b12309c3ab8678a5a305ec19291890e36478400381fe9033107440c52c98af23672963c04919514afe2268ca8a55b05bc0b892a99b020cc46c64fdd8c423f72953d29d1951482e6c2916fa4ea300a88fd109223e0c6419880fd1b01447e7e88fc91fbb3644308843d1b3515e624f8d9485a7482c2e1412386f215e40c984b317ea02445d18ba10246362c0578ca905a615ee0a38d8685a73f7416991b3185a1bb4195861b0d9d048e1bc84b303262fd40918d930af645ba091c3790966064c5fa82a10246365c28d842100320972091c3790246050488f529f86320cc43a18d80a53b10dc6ca5297828204da146c28d23112fc63fe8bf0a52b2e8c5d08043003a070c011801b0ffa363a949c16b02de05b46c08d830a3e031408451d785020a0c14282891b12361c6ce81cb0472475a945c4352066366a943c42b22c2363a93ec1c30462084293ccd9524eb10dc2158ca90062363a938c437195149be6ca9263886a366c21b90331951498680f81fca4b702840b99036a4b3126c6ca50378d1e17ec10f8719850a1c648e081bd037e097c81b8d889583061c259860f1b362b040478d95015a113c6544ac18c1e366c3108d87043e17dc15482a31b1a362456091e10f2a36543498c988bff17fc6c0525785820f3c6c25249831e043428f8d970866365240cc295093e1084211850b0a5e148c2fb8d991b2e05fc33c85a70ea220621efc60107be12a420c4bcd979a14ea3d7c60d0f5d01860308168a48349046aa84371f19490621584311add38d62a78e349633418c578c03901d9074e1c482f303a52ae658c8af107362ae2500c5210a2e1b3a4f8ca1113e20e6c50049e1918a2784474514fa29e241a537c58d14dd46ee3108c109c3f1664245489f91ee46ec44f4c07980e385223dd2411c3e11ec6ca524188fa11dc6c94e458da2391216dc2d505b6013a722c6d5113931467228c50a47f0e040c5837aa29f453c457521d819604da588caa515ba0e6c5854ae195c22aac1cd8b109d9b10dc2158d5883373ab47b98e791d9a066c6f1521388823e7a617c4d12469130626085d2855f30bc157520f8cd63f92906c6c10d961892801c20904853936318843d2005) (q (ReplayFast.packedGroup 6 0xaa46c6808d018a360c06480c70f7e2e8c5d085f70c2e1ebc6c88d9b043e05dc13981f88143002c0508d8b05360a5c14c8d8d1b12361c109877b053e17dc18d8c88853f084c3bd800b0142362c14c8d870536363414b8d89053e364418d90f8853f002c0468368842703146c1800b0142362c14d8d8d052e36241b5819d011a02d400b90fd024a197c63e40a18016023406480c7002e00545d18ba10142361c14f8d91066e03f4214810304250cde14f8d910142361c005808d002e081c211429f818a360c00580a11b0e0a946c6829f1b120dac0ce848f0f7e12a485b40a18016021400780a10432087497d40a1833a002c04687bf002e02846cc84ab24de364491c848f22ea362415083a31b190b4e2288d96814315e4247819d0016032406387bf002e48a485a80a11b1a0674005808d002e20d46c8860107450286247808d010a0a8481b8d891b3606fc8ac8db7195202846c8419d801602340628d830192031c00b817902da36646c2920119524544050cba317424bfc2978d9b202610a2005c0c51b06005c19b84a11b22002c0bc88351b31002e0808337011e0b4c6c28c03193236740ce8d8b0d22127c5978091001636340508d8721061c62169cc991b3a15e416950838942364419b801724710b4e0628d8302da0cdc2508d91002e48e40508d87018a360c3df8101066e023c04885a90ec20b4c6c98b2f0016363405a801722360c641de8363024a40d62b3847289430b4c6c98c991b3a2cbc0808337011e02440058d8d0142361c0628d8301921efc00b8601095245bc6c2816d225a169a169cc991b3a12940808337011e02440058d8d018a360c06387bf016a12846c882d3020640d41de8d9906c605e48788c9685a712846c88c991b3a129422a8b2f02020cdc0478091001636340508d87018a360c06487bf016a005c21485f721060b4c6cc44a1993236740508d870c02128264cc3370016363406480c717462e8457f86170f5e32646c844a1965e040419b808f0122002c6c680a11b0e03146c187bf016a12848418d99225a05b4905512da2360c64924508382f2446c2d483190ec20ef41b18c96965f0cdc0508d870192031c00b8ba317422cbc6cd926f202a36421e3c22119510cde7ee83c71b120cdc6c88787895a12d43a8cd930cbe367219bcd95001e0cda1e3c0c51b060f1c0bc816d1b32361425992791b210f1e00783c7095a36446ca8337810e0cda1e3c0c51b061efc24b85a90ec2021c05a800f002a364c12e8363192e36642598d911b2a0cde21b92c6801703146c180c7016a00541cc800b078e1d8419b84b709621d446cc4337878e1d840058fdd018a360c1cc80a11b0e0324063801517462e843c385f70c2e1ebc6c88d9b165e0cdc0bbc1770f7e02d400b836b22ea3f1e09284a118fb159c2398d92965f040410f82251b16169465447878d12002a3a8cd93192e0dac19b45a788e611b42c5857e8493092497a44198a5e4bd21e3c00b1fba03146c181770192031c3df801717462e842d483c71b32365424d84991b22364c297861723290f1e5d18ba1094e364430b896480173f740054337878e3622005cd9d018a360c0bb80a11b0e1efc3c38b2f245216a48c490b50ea2461c19b850b0b4e36443008419001631f22d3c50b018a360c0bb852f0a4636646cb85a71b290cde0508d87002e0cdc30084251b212cbe06380c5095612a42528d991b22364c81a9194866f03146c183990142361c0638015078e362418d83368f0f17dc6ce80c51b0605dc1cc80a11b0e031c3df800f002a0f1c6c481bf06d61e1c87d825f0af245d410c81e68f0f1efc05a878723421d848778125095212942b38d910fb340ac6c943c786fa097219bcc890efe4a843ec40a1818a360c06480c70f7e04045d18ba101420c641988d8d02ee0cdc6c88fc7041218646ce8b2f247612a46c48fdd24520ac43a283bf078e0f246c58ef11b093f760518d949f8f005410883371b22365496c9270866f03146c180a1018e03245d18ba1066e1b3c08180170c3646542148d93096636642c2856d1235028606480c7002a2e8c5d082170142364407ec61b0c461b3a050cba1174603240638015042e186410780c51b061efc9538d9d0952105410c920101fa08e46c28d8b1b3605b41e780a124521c840c84c999b3610d46ca4c2da5fe32a240ccd99192e364a3dfc8190f7e36741478d890512362c136902e8f7f1efc25a8c259b2a307e9318d90965f0c14062833106f91efe40c8281002a040404787bf04ba36241418d8b0b4a32a47ee8936956732646cd49378d060b8410847bf8502206400b800f17462e8494d87bf0d12186630c8fc68f7f005c1b18819050202d408080c909c2033426e8d8108e6360c6c986890bee18846c887bf0b86366240ccd8705163624140801504ba0a2c6c482851b160a446c68017001e4a6c1bc8f1e849312c460f41cf90322e8c5d081cd039e28046cb80190022108c043844d049232a240cc01908490a360bd91d101460a346c4872b0ef20a441438d871b164b7c6548819185a08dc471c44f1b35206631092dc8eaf2e8c5d084431b1e1ff421b844f089a36446cd8d97204a1854500842481ef05ec051800101ee450c4d684371b2218846ce849f052a46222e3c1bf0146088418d8937222a360c8f085c7051a36640bd8d81018a) (ReplayFast.packedGroup 6 0x14bc109411d808e32a46ca92dd1b2a04740468047195205cc71592da82e7365402388e3195104766ca80471952238c60f8051008e32a400581010c2a06746cc849d02e636740e78289042e113418c817f1b2e457408e417382020702028c0471952362c0288d9b184a36540b98d87053218540df41739b2a362c0238ca9020205cc6c48191011e0a7414d8d9d1b1a127c2e341918f0e30920b9cd951b1601446cd8047195241e496d4171808e0f1a091d1932149047641d8d80814741b41084051985a011e6ca819100a240cc6cd80471b3a365425a80a3084501468198d9b008e367431c8d8b1b2a002c2fb86211b0e0a1410f80510f2a47840fc81bd005e006c051c3e5108d01460238d9d0c72362c8198d9b0c42361c10f82851b2a1a4c1394047814640cc6cd80510bee17ec2fc8d871b2249f40428047023a115a028cd950322028c8198d9b00a2021c6ca9085108d01468198d9b00a208a402890331b36040405790f50706361a028c10100a2361c0918d8b015e43d2091c0511b0e070c9008d85024636340b883cb1b2a127c6fb8d948247028c9008d85054a083c6ca92ad093e0a5a028d0331b36048c9008d8500a236640b9822b1b1a08d46c5848f0d1e07cc3eb423580a236649008d8502e612ac0918101015e32846c48fdd22e908ae25590331b3648046c2810124b6362c14d85a483e7002c3ca879123c22b0c0fc8d93037a0fb4017801a81ff370c09f40a3814608ec6c540a39b2a08649008d8503e6361c1e780a31b0205bc07f8191a516364207fd0331b361a4c24792011b0a03fc0d087710eea450c3908ef70fae0b0c0c88d891b1a097c6ce81cb1fa22f8c94f8d8281ff48046c285c90455028e9008d8503e6361c1e790331b36002c08080ff020e4ab41988d8d050e028c11a41f3a066366c005810103e6360421a8d911076112c6cb4273891e480492b41f3a066366c0f98235886a36420f9d2011b0a05bc14290331b361a4c2478219046a365c0f98499093a37ca11ad0330896366a115c0511b31089600581010211028e6c280a300160404084852f1b32127487240ffa402361400585c90b9603fa0bfc17d02fe4aa20dfc8e3046e073c191419d97d2192a02ac22d00aa366a07fcd9724f63662066cd8102f617fa062c60f0ca902861f2903a80f301e42188d9080f30a641918d9b25be30b2005cc25018a002c07f8d8c8017002c6c0807917422e8c0df82731b0e03346c181750f7e3f7487790fd0142081c311861b018a0c6405a8017001e005408083bd06c64a6c82980fd09c20494064902b0b862062066c0cb019a03f2050c0c5001636040ce8225195201e40df80c50632002c6c080150c42185491b91b3041e36746cd8d8b1b120a94347848f045636340bd80a1184e0e6c3908ef6844b002c6c092011b0a05bc03c81bf044a08646ca82731b0e188411a8d9d1b160a5e1e78df684e7002c6c0831f018908960628319001636040078015008e0214107819c80f301e465480510427365424e8d9880f301e424b81bf018a0c6400a8101042602141398d9b045608946c590f51b0d09ce30a82498442361a109c219041e361c1128d9b0c1e4b2203cc07900fa125c0df85f7001636043df80b5002e108428580f9202e432c6c386210c2a36746cd915b05a506fe00b8423018a0c640058d81002a023410b819d863e361a062c0c5096636640058d81092e05f46ca80a3016a1efc89a40c59b2a005c21080c51b32146c6cb8051257d05de6cc851b0c95031605180170842142c0058d810f7e02d40be849d0e3502860058d810f7e02d400a810102f602846c580c51b0e0a643c390f501fe44d42bc8d9d0c4224da07fc00b25ad03160058d8102f61efc19280ff092e12cc25a85a91b3236749508c948143002c6c0817b0f7e02d400b81771b2602846c38325033a03148c484991b29067624b84b3096a309c6cc81bf1b3902860508d83019a032c0058d8102f600545d18ba101fa06740468497096612d410b8c271b32367418c81bf856232520cecba1174602846c180cb019a03f41b441778142360c06680cb002e2e8c5d084ad02ee361c07e842282ef12b407fc00b1b0205ec3df80b5002e0c9406287b3074903168a191e101fe205c64440a1801636040bd80b5014204942b387d9016a002c6c0817b014204943df8567019203146c3832506ce366400b81770852142c22e871a82ef17dc32f8c891b3a1dfc56092a1073e3612064c4b3095a36642b68d92818b1efc0058d8102f6044406485a9202e005c00a80c51b3a40ac32f8d92818b0a9c31080c48193002c00b8015092e03245fd8621060a2a2421440c99b3a12943ec40a1801636040bd87bf0ebe1d848a185a90142361c06482a72591032624b800b1b0202d400b80150202023c06286211b3a127c6018d850f8e1082062c21708520c642858c9281431d8c15887890ebe47840df832521f607dc159874480171efc05a8017018a360c005819d0142367414e82a90546362c6c68d89091e0dac06481771b2210646cc82491b26325c25190f082ef002c0508d9d053a362c1538d8704360aa46c682a31b1224e400580a11b3a03146c182a91b1a0a8c6c4836b053a362c247819d011a1efc05a80170ef6478487e8fc72311032600580a11b3a0a9c6c382a31b1206fc14e8d8b091e))) (q (ReplayFast.packedGroup 6 0x147c8f1435f832217ac824801101d50cde19b893f070a24f219bc38f0712257a197c4af25d104de09b813d031a15f2192cd5308f23542169cc551cc90b0e01d917b08210ace008801501d90ac604291ea8547038c06e89c8853f00ec467429788020dba14ac0a900e10a4624a858b08e61232146c4a3180109ce12592bc84d33edc7ca8249888635e211ac0c3230508ae17c8c29106108a63348cc8844b02fc09c4213817e060409c4033815200cc0364101842624b40808555122104062ca810111f1087e4c884248203142c2c4858f124612f448d89db07fe0402109c2130b2a23e42c4845b1235084e109821f0b2a23e210fc4fb044a12f410f42258b1e1c4411284bf16e2190c1ff90af100a20343b9878d0cc2120433780570d4e28b416a82d913a60d5c58b42258b1e08941ff847e844b1e043a48395072e29cc5169063156a076c3f642138b2a25e42c78983097a16244c0845b0a7a0894109898c844b16544bc858f130612f42c4898108b6087e32183ff18c5084e2aa87ef12f9084636a8a4f16521b3a06ac64301a907fe2d78a6e83f31ac435d8ff281ab18fc06a41f798de190c92141f38032096a090c027012a05145fb812083df005400781e683c70fd423841cf8b2a49aa0e5c6671fa9070633482d90d5506fe2049022833b179c20e8624832b0be483183d5067600e46154191802e004c075417f895e304a0bdc59f16b905de1aa88aa82e740742e04171811208420a3d24108863582092c6d10dd237e482f91ff067a0f548128a3d0311047614182632381040622d87f30ae103fe1fc8de881ef0e5c13440cd8e0e28841dc40c987f217d203ec597254501ee1258f3280f30b441ed406197161fc45c38b5680b7064c2e0405580363f3c203876c80a319ac4f340478552305a005c0ab006a01bc7f28aee800b127404c84790ada04843b28761032a1cec230800500b5001e0c58c6080071234335902b0b161252000c001063201546c390a5008e01e40034001808e01e402880b300aa361c00080471952002c5d18ba1135a01ec6c680031b120a3c6ce90a5038608bc30f832b0239000e03d8d8d00aa361c00180c91b02011c654807900a202440058101039601846c187f7003a08bc13681e280f701446ca80551b0e000c0648d81008e32a4000807f01220a5407b8d9d051a010a030c37918322f8c09f858d00c1015603c800100160404148828b1b1a362402a8d8306f203fc60c40558192360418f8001051636240288d95050a362c0018047195202443fb80231b1e41e44714003808e32a41248001008e32a40018d8d050e0a546c580551b3901e600080510162362c14282871b0e363403c80038006033203cc0511806011c65480b11b164b7400082871b1a0a0c6c482891b3a0a146c3807b00a2024404380471952002c5d18ba10c423f4419583332602142c94a911f0e55001e05980508003000403e80c91b0201440488047195236542bd92591b22011c654849d093e36646ce86210339000e02880850386086410886ed008e32a40058ba317420cac5f882271b1e01e46c54001808e32a40058ba31742001c0018d8700020864066832b0666089c6c581c3023b049403c8d8e819b08648484001819a000c6c380c91b02014404880471952428c00e8001004644d46c7831902fd000e00180cd80a203246c0816f1b0a300c0be8d99008e32a42218d8f24ea11346c8882f1b2d000e0668d8b02e203246c080510122021c0238ca92312428c63d91e10006142c0fc84170bee0cba066c0c91b0201440488047195202c46c2816f028d001e0648d8100a202440438047195236340bd8d95019a361c1928006819b04746c580cd2149047606680471952047410e81730386361a08ec0510122011c65480c91b0236340bd811d0c5a361a08ec0cd019236046c6817b00a202443bc872b023a363c0bb801d02ff070c0288085008e32a4005820f00360f941198ab282ef03246c08d8d02f6011c86f8ca8823b011c6548023023905ce0288085008e32a410c821d041e361a08ec0510122011c0218ca8819b36340668d871b2a03246c0817b008e32a418c811d22ba362a092c1c317e104760288091008e32a40648d8102f646248a183190016040405889ad1b0a1bb43a187571b060c0494b8ca4800f462489a91e1000e110c0ff8d8f086e17dc2de8d90819b03240f78338819303241124051801604049378d9100a204742598d9902fa36040668108823b03346ca926f1b22011c6548443260d03360288d9524de36440238ca9019236040be8176819336549378d91008e32a4291864a80a336540238ca925b603349378d9100a204746c38285091e0f948c481731b1236549378d9100a20404064842317ea023c2108d8d054619e2064d1e1008e32a4028848f019a04746c3828524de36442568d9321de43f410e84b31b3230743c88d95096a367434882c1077e02340b98d89020205fc6c683bb17020c641b1837903ee360c00380c9024905fe028811d1b0e0a14247926f1b2212b46c984b31b3230743c88d95096a36743488ca282e73654066926f1b22014408e8d87050a011c654821d091e45d42fb84431b1e0f945d889650ea103366ca835f1b32014408e8d87050a123c0238ca9043a05cc0668d8d093e212c6ce4173a4de364400581010212) (q (ReplayFast.packedGroup 6 0x31ce0ef87cb173231c605f80ec98df061484981b498c3163c6304c638aa61f1a630c5530bb931560738c01213530663338e948a1314240348c18985f16446434c2d89f60c5a615c5a9001930a601e8fce97eb2fd43e54c2785ba0b2c0474c2589a2281a60fc50709ae13540f081d90035060e0c1810c8367021c04581b2983b00dc5ec4c198b2e2e7c28184d713bd0c961928ec508ee11f465d49dfa4aa059a284c597173e140c28484d709aa103c4ef803724a9305e8e6840e93bf277c2074c1397561d42601c18f0a7530060738b1497ef00c48d18a828b97132c2e54bf583de04e25f1c0ab00e12ede34080629747062419e448f891e069a3f1c7170c5d172e36f87e28807100c2e586ad24412e86908912697371b440e54b8b8daa072a132c5ef04ca203a5c0d13d07b52dd60ae83da96c3162417b41bb8cce06ea5abc4070831294e0718a5296a702f40844325864a32da597cb9907792cae2188efc96472f640b44b178b222e3a57cc99d07a52b561fc9010958715940a34ac19d223b746dc8ee31dc200a47734abd97920f5a55bc667171d2ace2188ec89513057457e46638496198a254c401095129be366909a94bf039c3b64a578b122e6a52ac67114a9259e07389669493039c58a876c948f132c36f84011bfd28f67778e56946319a45c74a218b1e1772504ceef1cae0c6c71e49f58ce21a524f3c6330bd9277e01d903e93ab191c31b89d48f131e246b991131f4526f601e899a93573a4c18f8e2c934f11747be498d9db6088469549878d961b0436386cd0c564bb49064983846643a20e8c2a103a1260604683bc92f318c40e080da8f1342243c48d6492db12f42618ad485130e5414449678b2e14224b2c08700dd257e7be8f6d0cbe3c8a349c10718e51a3634686931ea11e3e9558a72893f127c6fb42658f1e099206dc64301b5129624f84ab094a3eb24aec42f2425254e7ca8fa708563eda144d10301a61efa118c23124110a0e1418f47051e3c62141c28305123cc249ec31d157914de37785371d3e1b14366893c927f3f3c283493d937a295a49cc5850b3524de17c833c873f1b6c1cf49339c92394c32f8e5091f71c1436784e189c2137c00d42d398aa0b4c6d0847d1ce503d607a816f1b4a05f4746449b8936127c24c8f9c91c702ec8db41878bca061c2ee48b187160e1c4aa48ab915634ec3488d7291571a343478d3482db22ac0b681751c6122ae7428e26914b3364677816f19ad22760c58377243922462008b228f8b1f144b648479f323cac32f8f8a90770cc41e148359732418c1da48319f721a3c7a4482f831e060c1eb8b7482c305840b4858d16a52066065858b0f02293a40bc6cf062e030c5f84803850646223b5c76b21ad200626a84d708091fde00b90b88fe71b0436586268fe318dc85745138a8a133c2cf851283d340340f447ef888e10b466647ed869e26aa3f4c72119211f660ea81dd00351f163e289748faf024c8b247cf91fa034c45247c789a22ee23e2c39b12b914ce26c857d09b22edc4fa85328f7f1fa418945df981216ac2ef41d18d821ae436386cd03a11ee61ca838b148d1ece4b387b312a504de09b85828f67259c1c58a488197032c09e478d8da624ca080c5970201093e142824e8f1310d476647878da630ba3c0c467156d1dfe04b88b08ef71c1c59545298b1e14a20fcc59103f11dd63358e42833b1bac0ce47678b2a1ee23b2d0f70f9d1d8e2c391d48ec3199c4c3475f8dd646123abc4b12215124637984908ea316245b0403382b600ca109c15104251d1e2688ca68e8b1aec361867f0c5612d4382902b01ae00fa39dc4a715f11c6e26c8eb88e330c1452f46b1896e282234ec3910ecd19e637291368c970a4c3e243fb85f60fea31cc597234d18d600788008c5b1994448462191ba23ea30fc30324b918161f283ef0a0d17fe05489a68bf700e482d45f982ea4aca005c2770015173e00980170e8e041a2e6c6bf2159051e0a39241087610cc2168d52828f051c2e68447087e357a2e6cf7f089a353a0a3c1471f01085615282148b97100c2a68de88b9315442e685c30ffd171e3da85ce8b87201c63845af94623f122d4c669132515e62bc800c8af7191c371841703ea18122bcc66b242d15c616e8e088a5f1b6431a906882e7061c0b945298ab2140a254d2f92271128e335899289430644207448f8cd63202240c6e520ad051e0a38f9e88ff1c142699231105111861e18fc906f511765bc867116f5115e2db8a6e8853277c89588fe8833165428042c389fa0b0a204c30b13210f2e29b80bd0a610f1e1788387062504963838301074e04948e540a3867a0cfc15280a287870a9410b43a583160eea1d1c5590e050e7e2a39244870707940f4866924ed00b625b8193005a479444d4379896e1a121b7c0e509fa4a32170c5c302620ef2105c4b715fd00b625b8aff1096200c25b819305520dbc0b283b90262170c3778169025a1c1c18082e10e1e00b410586ce805b27244d2802d0d3a02ca105c36f0552064c0b2880307721c1c098812d02d212dc2e190a105c20c04387917f0dde14a4105801b01c60cfc308820921322272105c20b067d0b86154819306de05941dc813121421c1c42584b702d204b406b87ab0daa1b4c07880b305c239121b7c58d0b2642821b5c16f07850da634e871286cf) (ReplayFast.packedGroup 6 0xe242a68ac48a87039c7fb434d8a7a38d417d870709a21e1c2f385e919de1414744883d080903fe27581db23d2190c1a6800d01fe0e142a1906301a217bc922880d0d5a30e22a1d1e903b613ac1a6800d13da1b748f481db09d60d34006864301fe33041c240ffa2e2039c60089ed0eda1b7407f434d83b6094c8f483370ae60d32275c1db04a647a4275854315be1ada4a0c38f16c91ade38e838f0a9e236a2a1c4eb03b6094c8f483370e0e0bec7e3871d0a9e0e5c1c7897089d7076c12991e90c86150c19b8adf070a17bc922880d0d5a1b743cc84eb25aa27b21c2c385140a0e2455f4385871e0e144fb454384a6150c2b9c7071efd150e129870705f63f1c32192450d5a1b747954253a3d2190c0ed8253066e250c4a0853d0ae60d0e0738c010d6d094e12981db001a47a41a1834d869a150a466c959072e27ba129d1e90c86076c46683371286094c4a049438dda0be4104906306760cfc06e8b04928329fc92248cd83b647a4466853d0ae6315440ac885102923360ed88cd034e076c8f4864306860d345459244919b0d0c0ed894100c647a41a18643119a250c5458ba1140a0e5c4b84943871e0e444a2907d159e250a1a1c2fb0dda08241a14941a55e076c8f488cd0c86250454583ff1bd125068f481db069b0e3c1c8834d12752336466896f072e280a466c38f07222502463c8850a8725d41cb8a1084a71bcc29e88c718aa094c1c288cb0a862332463d03f118e0e2c42b503f87220e1442a4a7f8db61b74545838514fd317e37586cb18be293a81dcaa7007d40de4cf91b51ded404e36586c10d9a0fdc8b5862e806700cc1ed4ff388020ffc4754fe58daa07849824fdd85be2e0c89e90029fab20043b38ecc8e3f193c80e81b5015a1c7c1214e459c8a47ba7e8d1ef17060614722c2df0c9e39127e5c40115292b3620083ff15993f1e36a84d118821d1c0708a069ca717a47294fc5819229223dfc53d0f7d3ee66408fad82661d8c3364f9d85f62e640708c2498bf107431747bf83ae46348318235231a0be4376820906761efc4e4841d18be226c8d64f8b8e0a13645034f7f85f21bb4104833f0daa3d46081917f08093d1e4218c7a9e630f2c20e84049e57488c552432fa0560cbc29d4f198aa2248a541c489150506fe17e8cef037e293a4c7cf3310123c52498c463256d24be26a8404906324bc4988397131d1a3634688308def06bc2c986f71e8515ce3798573071e094a585c987062d2b760ed800c840f081c4fed05106f24a424b4c00d141925264fe8969071225224fec38b072e27f250ecadd16163f2c50e4ef78b5604ba777c19317913b9e2c981af233a2e3476682d105ba005c009866d00de2e3c86a81649b5f36bc4604e839c4a2f5613b8bd49b5f0d3c43e44d78216462c26b909a96bb2d742678b66941719a46d049878d72261a4fdd2990485068e505838f070a27ea0a1c1a3028636bc7414edb87aa0f5c0d2904a95531b64554420b84161aa25fac2fb17e93b5e16f824325320a941ea4a4d913a062c079c0f3062d27ae4f58a4c9d9b077c0eb8a7a825f115c26c812f25213b1641783d7032614ea75cc6cd05fe14c274fca6916ca28420c7c193031e14e2749c0850106021c0d583bd209929ee5278a53062d27b653d838f070a27b253dca7b071227ba622c34d11d122161c88884929b23746224885871e25321d2c885116904a617d8129074a1f2a578c31715cf07bc57843ab8112095c1d58ae69d23004c0354aa98db61b745544e8d9b122e7a742cc4103221f1a726c2fb170639345cc82130f95393616f81330cf61aa24cbc66b132d289651285e09a9f16cc6304c258da63092551ce4d1dae353c2208d5e90df2a8c4374e65831a170272bca4f1ca733bc18b4e5198821f1c20e83ca959306947224a0d941a0e141c789fc941b28341c48ac881a70e540694e4981120eac094492f87160e244974e45877a38f6042820703f538c60d7800c8c4f27243134e2d87ee28e2715c29d0485389e06080ec9c4b00d401c81689c130f949414df789ba36926f9c2d12339370e04182e69b731d9401f4caf848e10f421a8caf19a1362e1d78d8a9b4b1bbc8274da1961209fa6cec4f90e25366e4d683d49b3341240604bb78e0e2eda5c5ce8b11e52b1e3838b8a9417282c1c48ac69b2f2c6450fd049143d29ae1a98a6a99b3161c38949f38722417219bc33719b20e2c1cb89f28b0b16142d38d958032364e00981e68313062419c400f801e01ba6c8c9db1c49363e268853a88af136422b4d8d8cea11042d14d8b834a0f5a6c4c4d30b1204dc05f85829b0f464c6c146a58c62412c352808e9b0b020c04385be8fd7020c975471f8d521c7c30c870f0d550ece00987ea86870d0c1d98d8286870be41a181892155360e19f8d8185f2042405e83169acb2ebc1904d3b8a9221d2677c0e919312e8e1808ba306f933661c8833699771c443514ca98d92186c29d47c78e8e1f1a5d7cbaf0a051f1e20787c6994f1b242958e66994b48045c14ca3817e04f2594c0cd1651328658c82b3020614da64cc0e10035325e2b088428f7f0be4831914d08091c6638c8b1281a7132c06987bf09d532565cc82fb03ae077c0ed86d50e0e08d464a8a070546038463d4c95846a48d2649c4db140d04ce17d87cb02664504644c1b118fb0b741ed4c7b85f6)))) (q (q (ReplayFast.packedGroup 6 0x34bc2158d3099f332c410d8cb298ab343468a4aa384860f0c1ea409fa1663154644809f0dfa1b0418b81df232e03b400b8411034310943c4409b813606823c4caa30f11027e85981db18f6027c82f9057047a077c11f86c107aa0c5c4fa80ed084e339600b8cc18822051a1f0cd5d1ac633e41f0828c8977348c6ad865f1aa1027e62a8c8909761f9c04f4cad8b223bbc2f0409fa166315425d8c890df600e4654404386c21d3c39880430fae027c6eb84311b9932ae22184311cdd32a60ed86d500d603b417f80c3209208f43678c998eca0f5225dcca90a7a31541df81db1912171410c86d5061a0c5c36382ff047a077c20283db07aa01ac0d485db0e2619b423a848d0e2e118c023808f05021f6c65684ba8fb732ac5d044bb8f2a0c5c17f81db18f608f41ed8e9d16c608fc119906304320efc1868c7706c2443c3ed87950ae608641df88411932026425d82c119c932a61df8219061a32b465487590eaa0d82656c7a706c132a662a83bf03b6322401e823d07aa01ac10c830d195232ae398874f06c132a60ed8c7b149a07b43ed840b08ea32248b090b304d614f42e282190822006400b83e7163203b41e1823d174219fc615849b193315cc4208099098e1f7e3ef890698ab15748aa905f03b6315264bc7d71917322c221844f1ba1322e6f184491b992fbe5f78a850fae010c63ec0231b9d21066558cb1108232b263bcf2915421dfc65e4c5598f608f4627c3db188b31bc1ea4c39987210ec22687d71bad30e66158433197234c43bf8d24985735d46b4865f1a4d2c16582844f087a375a582cb05086e378a600cd6d1a56197c6bf4bef9ade34dc5f58d7a97432a143eb910700012dc67ec8ef496cf17743e084b324e52d963369251091922ae4558d7e961f3f0c79a865f1f652c3621b8fbe960b3eac7cd865f1e5d2b6633a85a3085617f2567c7ad18fa01aa562c4fd0a9f101c2a7490f924215144874abf8b2a200420c8503080e0384202468d8d1a3f047a786911f6d272e4e58656951f023454749cb862e272c07081db03ae08f41ea83db203a05cc6378185084e1f2c0a3822519161d42546c6e512c642cc4d29051036a0f5c1ed8a7f151a2f22547c087203a313a4b1c6d512c52a3636a9063231a0be41d981d919312a2e40081db0e0e0bec5cc87cb1c92077c07084fb09fa089420288270cda119c2be848d0fd601aa4b1c2fb1732286c4b1417b82f62dc253fca8714fe39241908bf4950f0be41d78d8694ff31bc4a24a6785f21ba41d683af104a360a51dc1d712dd28be36583f694371b2c2f38e52942345b451749cb847e47e24dbc9b708b6272a3efca8d12211d763ae87de940b10048e28c769407092c50d49f7891a19b20bdc17b16cd27d604691ce9303064c4c0805a938f226c6fa49bf937e489c4e349ef862e00e47fa49ed8c360cfa4f3cb9905f608945fa82750701275601d881b12eb005c076497183b619724b7cdf90dd20be48c6819503ce0ebc1198d8292c713cc3674959a38a279a4a2c3db07ae2f2414d8dc29287195c37e86c103f22bc249dc2330c162c0a0c3c591240a1d840c391808dc31b84902439189a60e441f3858291bb2fbc4e48a66919b1b6436d8b0e88ef11dc23e8ddc917f1eb42f240f3934603ca443ce910919153e0df83168723134c5439070819f033c62283910a9e22da1c8cc451166033c29e8643110e214c1c891a8910f0d0c58647ed801a2b622a4c54911d918862a4885c819f033c31088dd1165188606786208f7f10743c0c5650a611dee36087678aca3ae2028ce5d00a207645a546df809e468c8fc930c8c431bcc31087ec8c0739745a580508a5f039c4de8a48819f311436f86030c862c3407f852f0ece033c833452f919a14bc547476798fe22fa301cc450dbe2c3407f864300c627b430146df83b62c32301d2c120d117a626189f4821b1bac26885531ca1033e1c8838f1275031e085810d018e033a0dfc6cd037d16b63838c2a89d71af465444038a9a100a247c599091d11fe32189d482470b6409143d98b161e021bac70d0ef507461ba81d086df13543b3434d89e60dba08ec097023908ae36a822a86431b4c23f400582f20012091c23d0245094e86083d882671b7c30140c981fe04cc83180c90c9e3f72064c13305f21bb407f8209067e418c05e833b075e04243df80c88267032429e81db01fe47a40998c9504a61c7471a83970712210c2a7896284a7032429e81331e32200462080e10bd104ce07f80c90a7a076c8f48133069a210c530413381fe032429e81db05f61f2c0998f471c6904ce5cc8e4903be075c29e80e7100208942c483210ea229842d68132819303240ed84eb23d2190c129888d0712232a275c4eb0192076c07f917101ce3f5418b86c71fa219b44c946b781ce3f548008ee68bd31bac7984573a316421c08544eba3d2076c064834d869a0e5c1c48854869b213c1c588868193076c07f86f317323254064800d01ce325a064c64301fe472464a91a50df220cc40381db18f62e6417d87cb1c9208942c488010de60d3432780c90daa3ee21a6c64301fe472464a91a50df220cc40381db18f62e6417d87cb1c9208942c488010de60d34064c563019214021a6c6d5190239347d6425399821ab491140ffa3d21bcc12981db09d603fc29e834d066e150c51d8385071e) (q (ReplayFast.packedGroup 6 0xbf418a89a3052a0ef465981e713ea0a04009846d08160d723b8c6d50cd232045a08ae48673009c01482df05b20f443508123162e0ce42d385d50c5a21044624291a03a44bc148846d127117566dd90568b4f15842ae85db15e2121e3638826855f36cc7a4407ba2ae121c0a3860f15c9009e3b8802915fa0f6c1eb8b99062e2bbc0e8889d0d82009c37e85610c5a0abc4328855109e190c03d40278ee20c5c176906300522e641eb889d07320f6c5778b1715fa1ddc0138eef0bc5009e18b86c707b61a845c786d503961a7c31886cd07ae07441569063170633745cc8afd077e0c342b085d50de61934659899b137a27d400985a7004d1dde2ae8429055e215461e884e8ee300a45c1831515fa2bc2394cec71d4a37443948d588c3b1c5c940861d1dd626423adc6291976178425981e70032108239cc219077e479c333840b02da1ce43a1c8e3063e2ffc73a416d82da346200fcbc1003e1ce6674845b863e1ce200fca81050a087400f8c7c869f00e4414416d9dfe110c785409b82da1d0c62a8093891a354469e809301361dc43bb91d10eb61f5c60d834f028a25ec4bb897f07fa116c77d48e3844220241ac874f0e621f5c6df84431b811d0e3a18d011962336c678809511c51d0e0b68d510e8634f675984431d691d0e049809b0ee21ddc8a1875b18361d0c71b8e470cbe38fa60dce971d32306c7fd428b85160a4c6964cb393ea109a448cd2f1a6a34c469e8cb308fa180444841178436088408b422798aa089c62c4d259a4a345c2198d129a4b10ec2268f0498af3b4c18e8c570cbe38da602cc050436088469b4c059a32089c7724bc19a4a3462420c841063e0c6c72d484197823bca3cbcd191e0e10dc7854511808e2b9210ec09d043a4ac4160435d8f2e0d7410d83610f461e9c88487950582027404b884086bb3014499831f06ba1e8c88487430a223a3a3cbcc551b86027411382c10f2e0d826e1cedd08623b7a595c31f0636395466f8221052d009e59584bb004e35a61328acc965735a400f8023190d010659580409b771b045784db7a0c6463415981e6899313242084d93892a11ba66ed0a521220f52014c0290de6190c2b0862d19ba364c58b8219077e0c34118823f03ae076c63d825b131d364e9048cdc9b0f09ac3e04d8387ca1f0269cc017002603b266ec0290de618b43218cdd231a360a66ec0290c86361c58c801708222c6400b8cdd00521bcc31685611a72109454d4d878de618b46c1d1a5248934e6379862d0ac219dc36a906305f22c643ed80c301fa2a6a692ceff08623c1a690c085011206d2679c31f1cf9337661d80288e730d6440487a319ba1ce46794cf98e621f5a67ac35910121e8c6968d2521e636da643cdbf1b96197c6e94c3b8de61954064865c931f39f478a831f131d2df6046829d16f92abe9008c3a805300a45574b178ae60be44f74aaf8c5a2aba560c5e70c5245ac1fb462b813e18aa4c6c26d259d250e0f382e70032072404389a516f91f6e17c86ed06760ebc17c86ed1b051dbe05881b501120b9a33cc613013d103617c86d5013f264400d4029813e48240148c530dfa1b0418b803922aa03b400b8425128610343c4422d845a30041118c54845b08b4110898d1e2e197c78440418fb6345a014c09f0daa361c37290570aba01041ed83d5036206a433c81e10052181c30882a90ede26fe5cc87dfa0c60ef23b7cc0b01da45cc06046798dca2a1c57886cb05f60c546dd4029877e027c6c386e500820f5414c90570aba0f6c2ed86d50cf22e6418b8a4d0d9a1b1c36581d1185e1fe424380288cf3078437283d50532415c2ae83db0bb2176c29e8315181603b419f80170ede1c1c36189f50cf11dbe0f080ed002e10443b783d5053218c436a8b8f018230bc13a860903c61f7c4df8d5d212e12ea49bcd751e223abc73d8a8504cd0a6636a90910c160f3483180c1163101066c386e520ae157404f82990c220a7402083d70162176c8b589471dd609e45c74041813e361c14c829d0082269417347e391920994445404187a2184430386e503c2010417d82f90e2b27d406b40418daa0c5c4f780ed067e0104060429995de1b9482b855d0e2a0f5c05885db126e2e3c13c82e715e219b414c86cb062a26f43f1848c926f1b9436186c7007e27bc38b8937214a46c238ac6e505360a3c38a82e715e2021c36582fd1b2619e238ac6e520ae157429e863104f21c5418b86c7171e2c5c2c387df120623d497e89168e2b09b40f0827904be1b9414783d115de18c436a831501da27bc00b80bf08221c5438b86091dd6030238ac6e520ae157429e91b10d862e3c58b858708e2009c6ae87df137d0a3e14d83d115de1b54848860b06620c648318b1923260ebc05a80c104da0b5c047845f0e2a15bc2869269098a125c147809522691f6e688842b1a25010696190dc804f32e445284bb18aa30ac192842b004e3ff40208d66822f045c39fcd3d0cbe3482014c6d5061a37d438b85830e7e00a43ed822704422b04602402989763154615829719f2086c08b8c0519ea00a469c44878816321c24380a69b7742444cd801313ea011c33c4d87813e195a6b4c0431abb0884595cb2b088610dc77c4b2b96563c126a8cdbd088636ea010c021003e000265cccb7197a10ac65c4c599da231647704d159a5235ec32f8d6a9a1b) (ReplayFast.packedGroup 6 0x45400c8b7d12850d9619180270066120430680e90cba079c08a878900320d944a143238066009c2b190b30dca0c8c53f83d4813f027c2ea421b8082086c6ae8d31154210ac69743238066158c85983230ede0f5a191c0270ac642cc01986e514fd099e01e84fd1335027e4d989af0b3e26c2019c02703b600cc04f82670cd2017c0e086bb21761962133c027013e163c01981e103b2076c1df86d5061a195c1d1847f078a2eec3fc827504f20f541ed908b030a234c2438267131e360426b42678cae234c01383230cae099c37ac7170f11121e69d887e86470fe432b83a30a7a13f4831887f155207da133c3db004e163c58d84871816195c1d1847f0bb21d441098789182230044238a8508863d2c7878ead1cf20a14133409f806607840ec802703b608ac32b809f0e2e395c1f3878884570b643348afd2242061452181b4813f00cc0ed8657064608ac01381db0ac6027c1ed8df907aa06140b98c6f0ea2279a206c70308fe083a04fc563211a027a191c02703b600cc32b8279135a3bac04f822b8e0611fc6c3820f90aa09a204fc5630dfa209c3608c2c8067009c0198717013e083c16c866915fa44848a281b1008e1a9a107c1e103b2395c00b86d507ce3f3c5dc85591436076c4b880db078a2eec115827907aa337437a82a91581027e019802703b2078472b83e7041e0b6404f420f804e07640f08e5707ce3f3c206820f0e161c44191440d9766106423781d1a03a0f6a04fc2c703b207847e7871703b6027c8318a57062e408c91b901308e1027e163827914361c5c0ed86d522d6027c7f886250c521bb4852409f88aa158c27d88270e5e168c2158674806707840ec80270daa027c019866915fa44847e781c103a2163c02f8c8103621b1c8ab8da1062e10343b041d1830a19a4690901d157609fc91286a703a21eba019c09f03c2076401381db00661f0c385866b07aa20f42078fcf04560f9466e887311ba120432e862905520de451048dd8ab213f432e8b0a90e7027c01987c303b60784335840f07ca21cc240865d0f8121ce04f80330f8619ac01381db0e16078441e81d91f9e08ac66e840f07ca286c2b18a8d236121b625e84c311e91f0e0ec80270daa1f0c5dd83db07aa1b1c9128317081a17fa3e1c1e103b2009c0ed820f090219743e19063062e29944c347c383c207642068d83081d10362038cee8067027c0f081d9004e076c019870b0e2209d413e8323081a121e7e78bb8881b009c3888b1b07aa0f6c38585590bb2197406d875104260f6c0c286d501c213cc18a8c0b081a33743c486171802211c542844320823c3c7568e790502099a206c6ed081a1e22191c1e103b21b5450d8c1f1f9e0c5428086cf0dca158a019c09f03b2009c36a80330b1e2eec1ed83d5190248943e1915709163682019c09f03c20764013820f0c1a0c8c7e7841900650c8e0ed84810cba036c1e2860d062a03840f081d90daa09fc6778a1b1f9e23741fb91b30c2e234c43f8a610d1a36ba107c0270ac60f6c37283d51a4240740c28abb04fe48944b19156813f07840ec802703b61b5416c826d04f20b1c1918c5301b60f145dd809f090e418c18b820f0d821b2c7048986890f09e436a8960813f009c629856301b60f1404f820f090e183242aca61121d121e2b18bb301b6121c3e0460d962a1412243c6d5062a18342dc89db161d027e01386d520c60be437680e1013e051a191c27905b2009c0ed865d0dca415c19184fd09f2121c18b4323804e0b6413c81db0cba1b9482b82c703b20c8c1078eeb0202209a325cd1b08863c02191c6e520ae0b1c83187db09e6409419183f719dd169e6aa8cbf08fa35ba1b0c31f0c95010e1b0874f0e62238c02187d70b4d2136689842d1a21212618f83a48e77102c3c442c98f2e21241648cfd1ac232fc69b8ce91aee025c142873a859310dc7538e711f4a3d140bc82c890933d246b78e751f3e3aa47da8285150a1cea3efc7d7088e37323bbc7771a2e111c77e4777889a10fc68847718de6051c60883610dbb1e9c3a787950e622fba31ecea3109239a2184cb31166e2d341848b6e8c3b46c46fa923707a9183630e8c108bab355c8108d628b4f008c18f8d9e88db21fc436884d10fa0e2c898433990c62194429885b0dba18f214ccf951f1a113c6aa407b80761042014c9f50841009e0148027194a4822013c07b05320ce4014802705be090c35491bb0f81009e03d802705320ce4236871115e20bf40f38013052a1f02236c07b05320ce401486a315e20bf40f3801306bb4a043e043398052158437e8c531bf21b0476b8af0853301ec0e08028852b108483a901c80f70d74014807b08da18b419c8027061a2c5c1ea90390532193c0ef823318f629342d386670d360a5439c45a780520f5463d818523ce0aa460887df19ca03b214cc6d50052009c1ae807b08da18b433b833907aa169c333869b15e2196414a840b0d9a1b043658df505321c5c60288731f1221c22d3c029004e01ec19c83d5030a1a9c1548ae7137d11b632485d480f70d7419c80290daa076c0ec81e108da18b432c867715ca18343038e2707aa2e6403d446d805207841ae864d20ae1b0418b80ed002e1094660435d8672009c014868b077e0c342b0855d0de6194c32685db0352176458b83d52116299c3b890390b4e2bc4333869b05f6))) (q (q (ReplayFast.packedGroup 6 0x193c2ac807f237e271203fc0f7004a0b7c36a809903ae47bc01380331002077c04f8c8900d61d942c78b1b062a2ee40d082430c9e1564378807e823b131c08e831f05a6222c42c88ef0376232208eca850b4e354408e8c590fae110c8e88e3b1daa05f44014323852a0c7c43288f7112e015c6a8429585a625dc56b8a15165a06ee12581191c5101fe013809f0b1e2c6c18a8033004a03dc5c1809910022ee42ec875104260b7c36a81d723de077c644806b0eca0684121864f00be1a6c72b84d7043215cc34585c5077e0c344c88041039e0c7c03f41a184660f0c30c86a881ef00cc0128027013e03dc133803d0b1e16044cd88bf064503de04f809919ba0094013858f01ee2ee435f86c50d92135482b805f03764a0c0d041bb8d36196431782950bc903de012809f0066009c2c78b1b01d202642b986d519ba13cc2ac836501ee0f543b2834f1b2a06ec32c86130437010410d89a109370c7c0e7c8771956073a0ddc78925021aa207bcd95037603dc38b84710f121a8466440f7859e2b8c66e85590376163c775805f06d21a843c4842508421d6c25983d10ea208b4435805d136e315c321831b12bd0266012868b004e027c01983bf0daa0c3418c9063231a0be40708365013213dc27e83231056160420784d71d7608648f782df07d60f943b286cf00be0ccc121869b093616ec69285490c4241fc40480f68b771e5c1aecd15150a0d741ac449b89360d6c3d3874f0f2a1cc461c449b8f2e3454542835b06bb1e8c3d390f30f2a44548538f1a8647199c66486e08133027c019802701322ee435f819510022a1a04cc02506460b7c20680990d5230443c44099813e009c012832323de00cc831836505be1d9402f8b830bb20e9c526907101c243ac0eb84d7081a086418c83bf061a1a6c1198098823b390474c8ed91dc636f40ba811c81331a2c2e2807f0e2e43b4020849711c632e42ea828b075602641ae87790e461e4423e82c11a5d0d760bc817d19ad01fe1ae849700fe1294213849b126d169e3258f0c86bb0d74263cc2b064a315414585a7014a0b043cd84c68b4f1cfc699435d86b2238c3a78cf91aa10c8e013809f0ab200cc8c98d950fb619640d040258066009c04f835d007a0c8c2c785a703ae322455f8e5700da19b41f38b8f08be00fc012876507a214322d3c3230b1e1b547f88b66881b08243ed43238b1e13f418b86c7158a0c8a1aec027013e163c0198b1b06ca0d745dc880117721afc82b858f0d8a2e3c206865d157e19b227ac31f1e1d135e12b825b010a02240469140881b036c1e28b8f0cda1bd4246435d86ba009c04f858f163600cc1b2840c890f422c6cd440d8b1e1e2438b848d0cda2e3c6c683c486bb009c04f80330b1e2c6c1b2858f0ab20d742b98b1b09e60c5407080e9077e1b54186865d0caa30ec10c81d7046608f46448e5714360f6c1ea872f0352176481c87650e260fdc3d7866d08c6023c14080430baa2dec1d5840d085634c43488d66881b34bc3488d5a875732e46ba8d3518ee339c25580970fd10d96577912886bb197432a82330fb50c8e3368b8e82431d0c090420f96ca44a20e7cfed19c5027e013820f013e158c0e78b8323de0b7c690901d030a200419186a90d561c442818689062a1c7a191c027039e077c1078b8323de0c8c04f856310aa19dc3c6803300e60b7c327823306ba075c0ef81851cae0f9400b8109203a0d945cf85bb02720b221b2c1d703be395c1f586770daa0c54378881686bb073c119820f004e075c0ef8b8323de061472b832307ca0f9c00b8109013e158c42a86770f1a00cc81c807305be418c5e78d8907550c8e01381cf041e2e0c8f781851002027c2b1901d05be183428083150e221c7c86141cf841e009c04f856310aa19dc3c680330b02073c1078027013e158c019860d081a03a408a81e71b2a072494186bf0a021c44190c35d0d45048667e8ce91ad632fc6aa8d770b4e2294684856d017604820e7c20f004e027c2b188550cee1e340198d951e5a027c32c8033004e083c2b188550cee2ecc30680e9062a04540f387db039e0f6c1ea8d21042606143e583bc839f1b543508b8f09ea40343098146813f083c82a809f0ca6477c76b409f841e41540198027013e415c35d86c11b2a073c18b842501d2103c0a3409f841e00cc013809f0dfa1b0418b84fd1b2a41540d0409f841e41540198d95084a083c019802704ce1bec36a8ad9013e004480684f31335027e37d83211b2a099c56c81cf08e2415437983bf061a079c4b780e9006a15cc3fa8b9916c6010c192832307b6086c80e85bb013d0c8e1928631055a1f8a021c0411aba010a107c32306ca121c42a80d50caa083c6bc826b1dd1121e1b28323004e1c0c82b905f0d82272a1b2c033004e1b542b1836503be121c11e86fd0d761b0418b84fb0e2613f437a8b64890f158c01983db07aa28ec0138563151631ba1b2c0270ac600cc191865704ce1bf4360831701d2079c00c81a086470c8c2408365019224b21d5c033090e328c1d58138890f16e416443658646120442a803306ca121c01e8481077e0c3406d865d022a41dc3ed88d309ad121e1b283230066121a397c7171b7219e2243c0270c1a03a424083bf061a036c32e811520ee234c3ed848709af15cc4c7436586461204019802714360d9401e865d03ce) (ReplayFast.packedGroup 6 0xe400f86d50d561a9c32c86070dd63e7471347af81b60f123cdc543141e19da3b6c76d0f23159421047238e46433a3bcc65d0e391dc628d91b50ea11db62688a5e8ec340ac29880171f611d6e553801708e11d4e20089028e8713f481e473f811a021c173472f8bca178c2d98cc68e4716cc2d8904a8e3f182450044e38dd603b411a8e27017a182429d44518dd6409c1e5444b9afa334c2718d0a888b1f0441684218842027c22884450896354a370ca9b1fb23f7c5b8460d8dc210fc6918d2f04c632da2a8c5510b7716ec21884431ec115467ab8d3f086e3d4a1b8c60d19d5091e1238e5908620dc40008551028a37ba38ec40b013d1bd63e98c9300351b8669a8cbd04c6349a35bc0b70ea62cea340ce2f1c2a10c470d4577894e12746af4573888610dc79e45699996334223dc47b180e384a2a8cdfb086237f22a7c6590f11138e67f8d6d0ad233aa210c09f05330a64223843f1ae50a666ac844d1f21082e38e88968143199c35580a10d4d01360d38d731ee63d2c73c804d1e1d069e0d384bd098626d20d3c9cf097e26ca04cc6eb0ebe2724108405189a219643758c251f1640ea012c87f0aa221e200fcaaf004a082c00f8599013215740d7919d171a01448318b9917890146012820b0532007c04c855d01c603745c6919d034e1ba46fc823d00a22a1a0d3c0250416007c04c855d062a2e348ce829b034e055c78f83bd0593064c2bb41a7804a082c00f80990aba46742cc8b8d053606bc0b2818b23ea30bc0d383bc81332b14524401f804a026400f919d0b2606bc7418f42803f00940718099171a46742c981af003e1b545ea816503162ddc13c866c8133009414c820b003e15748b8859701ce292404c92af062e13c441e882b0df61b1c27b8b8f059206ac3fd89df0ea2108411e898107a910862cb80e7062e1b1c5c78a49007a299436580990daa14bc32b8279138e0f52164c59701ce0c5c3638b8f149200f459183da8533082c01286d50ac606bc2c9919d171a15840738a4922e205a40b1803d250a1eac5628bd884170094105884320ae1b0418b80e70852417c2b984810e06007c36a8657046608f41ed83d502a2056c14c85791966260416442998416415c381801f0902195c11e83db0d820c5c012815b0432210c0738429077e0c341348770844739d45ff8ce88417088c01e80250532082c206c0e70a9d082e10583219b06104214cc223004a09a6014840b1056039c6148502849334dc7a484371e89088e01289670c5a027c105c01f187624b204fc299013e1104124409f9ade11247db401f803e009404f820b007a4154111855d08161044800919d171a294400c83e71dd6299c1e142238052039c04c8ac5062e194c2c086c723b1082e01285610ac62b140738597035e058c80086d5107a160434090d515f5027e00f8025013e415c35d86c114a20c5c073840a813f007c012809f0416039c37085028417007c316840b0cee2ada04fc01f004a00a62cb85990815007e012801f0052027c105905514922f9c867855c84171c5c01285610ac6039c30281af0ec2307c7a18e2512ca108204fc029003e009404f9055149215740d79001233a2e3453385e1032643745c781558d421e2204fc0250ac2158c35b80e70eda06bc7a18c1f0d7e1b1436484d51c4a1e345c781150bc201bc5ec807f2506082c94440298052070404f815504460b7c2068c110d51088e8c98d950fb610920aac01f004a00a43818a490c5a19dc5c786670382210c006815517060b7c8f78ac91dad055614c8cdd052e05b41118268813f00a40128703149218b454d4029803e00945248843085219dc5c78a310d4200341ea81470052415482f8cb28053051c00f80251492210c2148677171e1a841ea8a31001a027c83180290c9e32ca04fc147003e00945248843085219dc5c786a107aa0f6c0d28a31001a2d8c34d830d01c605448688c0b02aa027c014415584661ce2014cd950051007e01285970b261574388801f20de007c0e087111b2a0c8200fc0250b2e164c214868b077e0c34271821917060b7c8f7864f0466076c0eb815d02be05548318b990ae6410c659801e89c700942cb859308520efc18684e320c62e6418b8cdd0ae61b0482b8659028e05b438b860f15ca266c5b180350e863452271c0250b1a165c38686d501ba038c0ae8afd1b2a079c271900d028e184c21246e18d8a135401e864b8f1a103a30cc897118623dc46a8c3f123115d608c85748c1b39e42218e6a8b7735042158d44804b2abc01245498c86228a27bc03d07ce395a24fc175093d131e22684371bb106ee18f88c481ef21b448f84bf11e1027e08a87db0cb1026637e87030d8213f418b407f8d36441202fc469011d00ce15283bc804f1b548528c9b07a90096013809f00661b54012809901ee077c0eb91ef05be32244008e5700d61d9403f81a10486194c327805f21360c5437887fc80bf009407b91ef05be077c019809f191201ac3b28027013220040d0824300be1a6c2b981d71cae01fc1f283e7170606a426b82190d160efc27e85d90972023c14088c5098e0c7c49981bb23f5131e62a8c5903772a147a08ba083432e0c0d482df23de075c36a83c31c8a0bec0d0407f81ee009416f86d50132075c8f78027006620040ef809f191201ac3b2858f16360c545dc81a10486)) (q (ReplayFast.packedGroup 6 0xbda141c45100ea0c5c17f86c1004a007c26886d50a9e0a0c29882791b39114618a8051004a03a407080750cb6007c36a845106c6076400d899107ca148421043638e7e0d8a228c075004a1b542a7828309fe24d203ac025214a014400f85f7089a0c5c32e8987062e036c0b68b930a460dc407b8e231e1e01d46b9444d803e03a40708315184900960288025089a102c32a8790889b1134012801f08a20c5c0ef840b149e10745614451803e1b5401c831503ae08d42b28a0f08a21c72226c025075701441b4c565141e1de2012c0251732313a012c02500a20c5407080e9003e30941a4c1d703a31954551402583a2014400f83bf004a0c5c17e836904be25e40f0865d1cae0e643fa88d3034e3d2c7878d731c460a1404e8349220d0e6620e898686d30da418b801f0cba261c0b68b9301b6337429188d306e221ac0d384f4804b0c5407080e900a2007c36a839912f2076432e8c2519de1fd446981a7004a3edc27e8c4b0a9d0e6607080e9003e30941b4c28306c7365421142838b02153a028c01f0daa014437386ff20aa436c14182f9163227bc26e80a28507014400f86e721b6415437f828305b22bc436682fb06623654145433193ea40741eb428b859e0b64825842301310a0e0289055003e1b9c86d83db1a421bfc141822b15e10a0e1ea818501030bec1de4051803e020416f82d900a2418c080c2f902022bc212cc6d50aca3282080c6ef0daa13441a7405181020b8c080808b00a231320f1c3c10aca14e2028c1010116014404082d905be2f2417d8af0838f1bac4e4862e82ab064c2b291688203020416f82d9059e0b8c047882f00a2007c08083d70aca30548b48af08203040404082cf05c6023c028801f0326062c8da91db0b362e3c20586a10f21040604082cf05c6023c028801f038e064c0c5810123b6166c5c7840b02a9071e16f82d9059e0b8c047882f07ae159460a85388203007c16f82d9059e0b8c0478b1d0326062c2c2846e812b01040e78221063e340c2ea828b197202542bb8be480a3020400f82df0daa0144045901d07ae2f2417d8b990072434c7ce8101095a12cc20d87511cae08940e341018202078c25c853909f60da20f1c08b0b6a089478f4101895e078c29c405181020b7c00f84d105c60b64167808f00a20c5c360809902da04020f6c47b05a60c9401086b68203007c268850702022e4a0c7ce59064a21620b6c03d14c902664178ec5182a14ea028c08105be0b6416782e3011e20bc852801f09a21b5407480e102da0f5c0c08c15215641c4237805104b2063c3a184fb171e0da43508099045a11fc4358371063a257a0c7c4d10a6a365480c405189a214ec29c86c10e8601443c4416d81c203a404082df05b20b3c171808f105e429400f84d117c60efc36a83d1060e064c0c5816d031e07b414184fb171e0da435082f7845a2202141c6d5061a45a429a8a0720320f9405b8121004a07d4110832483eb22d40fa88f2831f0f4416f82d9003e1344762818f0dd6078e3a1854e82db062c0c9907108dd0366020849b01b102de3bb816c812330140b682970c7902061ea83db030a1a2c00f83bf0daa348480e8abb0102159426880910632418c17c86ef074e31e480684fd133a13ec50d82f703c617ac1f88a31146a07b46ca8233016e036602080d9086e110c79380b91e79036679480b9154102de19288f8812302042b284e507aa0f6c0c2901d1a422aec345801f0a160efc1868249012200f427c874314622e3c5cc831721c219146068a4d14ca08647e88ed725321a6c198802105062e84395872d0e624424862874f0bf20d6418f8deb016e0362141c02117421cac39987bd0e420a0c7238e4117d638e2141c363086e0a0c10e8e4e86c739bc73d8c211ce50cc618691fb08b6347c68b8cf1093e343a048c3db1a420f540c280910779084e186831f11c502461ed83d5030a092400f80810aca06d4048901d1a422aec34583bf0daa0c3417d8b990072038427d8f9d146228d434492990f962b8c32c8213043210143b88331191e01040e7831f11c60c9454e43318a3a093e02081cf063e238c7f385d50aee0eac648908f1a1902061ea83db030a4074690801f0daa0204831918d05f21bbc1d3899d01fa3fd4081833109a237c42fd83f116c22d6a07ec6ef067e070c29b82351b46264407e8a9681030f541ed81851a4202041de42498782421c083408187aa0f6c0c28b9921a600e417d8363036a024480e8d2115760e64345801f077e0c343e18219192a3b5c0ed823303ae08d424e84d718f61a243e580e10a0235942de82491a4a0204226843b1cde21246eb40819fce093c16087950f4e020418f835881032fcc040424f9a6a10cc69842498f2e092414282c10f2a1e4c8e891a1049e1f5c2638dde849f32fc1278d28893b2e6424e84ff081512761ed901d07aa06140da8b99003e00e43e181d7046a325476b86310466086417d80911a422aec34586d5093a03b400b9015028d12765cc801f21a6142c1df80e1176604e42df82af0b861ddc14282c10f2a1c848e89143093a11343ef449d8fa610fc6708d57093a32423e9cce70bf233ea2e1c22302da0c7c46189e51066170c54e42af855e1f4c223844d1e7d1f4e69a843f1a5d0abe1578d368f870bec1ea83db030a181c3348af10b022ecc5fa46079732) (ReplayFast.packedGroup 6 0x20655e83da806700f426440278006007c01386e70dfa195c0ed801f00061b9c37e80270cae007c37f8c7b003e1b9c37e803318de08f41ea40338dce1bf411e83da804f007c00186e70dfa1bfc5d280250daa00cc3ba8027062e0a7c15981e10dea138c2f3900907960f6c0288328804f000c00f803303c2007c37390b30d9a009c01982fb05fe1b343738a4f18be107419880d713fa0b1c1ea4033a1661bfc57882fb01f631144a24003800600cc0ec81db003e1bbc17c918d20c61b540408235014227bc05140a18dde0a4412c4081800600cc0ed8025003e1bbc17c90630daa13442ca80e1089900ce00f800305f2463483180250daa040401982df23de1e342b28ff5075a03f2019c0330006007c36a8d970066000c0eb801f05f2463483180250b2a31e48df820f0bd500ce001801f0dde0094019878d1b6e01d617c8b830c9e0824141403380060be48c6801f0daa01d408a81e70cba47b4653861e8007078c00183db004a2adc04080a100662ec43e8805181521232019c01f004a078c00183d50cce390c1ed81850102014420f841d006642441138b99062e0ef452780850cfa0a840f086a52056283c08b883102aa1ab483489dc844f007c01281e300060f6c0288565078200e43338e4307aa1bac36a84871ffe389a08bc117044d05564e1930313a5000e040802502aa2ec4001831715de05b4246415583c60b6416782df0102014400f86eb083e412c4178003062e055436683d70aca305429a41e38102014424e81e307420c5c0b683490cb61fd446980db053211421d0c3490cb600e41d0879083c70204028801f083a116c18b82ff02da078a22dc01f0102127402880390742116c24fc6d500720c540eb86f50c12186c121449d810201440128003062e2bbc17f816d091a0fb40f1c40508b5000e01280510102000c5d88aef00720e84246400381020144012801f0daa1bac0f18aef00720c5424f88cf0005116e32e879083c7020400f841f0dd6014436a82cb05ba0b44047925303c60a7c11e879083c7007c64a802501021074028816d091a1594815858b0b6e14ca040c051004a007c04086671c86116c1ed81e307a9121e333848688b7014400f849d08b5026616782d90132412a24ec0510102009424e82d9093f0c54578449d8cce390c00f8b8305be47bc0f1c45b0cce078c243d0a10d4d116e3bd831683ef4b140fb445188a24b14922445193b227044e8845d22cd0f2e577848c837f3eac5868d7e8103014404081bf01aa195418b803901da159450780171f4e35e42088fd6837f1dec00f4081803e01440df831700720acc04041bf803e1bac3b3403397060b7c8f78c950c9e0614019824281031bac11a856507950146012801f00a202040df831702da34120dfc01f037e2ec42ca8ab701d2038422884230036076454744518b2a083e203848b091a19ac10741bf883a286c0df878681030144012801f09a21b5455f8ac50a423fbc07085fb062a2642028c0250b2a2adc02880810cb60eae1d587c0889b40341a78bf10d9e17ec33583f509150eae56287888103165455b801f0cba261c50d878680a300942ca8ab700a22afc56286550f1101460128abf158a11347f74025803e1b540129063231a0be437780510dfe37e471389ef067e08cc305848680a3007c01286ef05f2463483186d500a2264404083ab024e159471389ef1ffd0eae00f802520c6463402880810dde0a4617c86d51c4e27bc4f6408185f21bbc36a899109a203842fd40518102009483180510cba1142040c02500a201d432a80808507444419d4081804a114483140759efe007a012c051003e009437386fd00ea020432b801f174a146c28b86e70dfa1bfc36a871f083a102c17d82831a4231bc1ea8aef01f602c413c8291104d0a0e17d894503c2293a040c02500ea007c37386fd0daa42cc11e83db07aa40746908185084602044c840fb8ede251203ac025003e1bfc02880fb19ba01d41ed83d51a42061412483bd173240f410d41ed863e21aa03ac01f0dfe01d417d8b99007203b405f8f1e80eb337400f86e70dfa1bfc36a8075058e0b5c13c81e10816195c413859b09b207b429d85d70b6e2af20f6c9ef2026293a03ac01f0dce1bf432b8cdd0dce1bf437f8af10d9601d431740fb804a007c37386fd0dfe1bcc28583bf061a086411e81df0466102c1ed83d5030a09246378b9901da02d402081cf063e0d6c3d1910901f501d64a380b1128901c6869853a804b009403a807103be08f42b2844480e30eac012807505a20b74165801f03ae077c72b841b011e3924012807505960b741d5801f03ae077c72b841b011e05ac1f883e50506014406a823d09ca2ec41688071055a142c36a830d053210845008523062a116c0f688f688b74b144f28833106e1c9c22d894920d1116e34c84c3097e21848358ad087570eac39d828300a219521d5c28300a219541d5831708a31e243a187c0875701d4012828300a2195400f82d10daa1b0475c878909f22a7a17bcd2b1a3a33fc08d8d4a850701d4012801f0506107417b823d08161e4217bca1b0f0e0bfc202428380ea0094141823d0e750a0e03a8025003e286c3c382ff080a004c852823d0409050e72c8221028501d61d5802500a2007c85280750cb611445cc8317181e0a0c5d88363058e0784527841b0d06))))) (q (q (q (ReplayFast.packedGroup 6 0x12e1e08bcc8067000c00e86c7062e0d9464c801f0d761c14012902b00660074382902b0d8e0c5c01c801f00063124048804b09922b62048c70520561b0c35d8027059608f48b583c50c4a0352019cd4f21a61f5200ec003003e0074831918d00660f6c04980910daa072c37782f901322c644f78af1002e137419f8bcd0466082454b40998aa6318c3fe87c681271bbc17c86d5185e076c0498b1913de13745e682910145024e7f28c628123007400f86ef05f2000c0198091067e070c831836507aa0f6c0d883ad075e463418c8c49077e1b541869193043208cc10480d501262c6414f84dd011e2f3425a892b115630cc64b40938daa318c07087fd0035024600f86ef05f21b5408189ef09a2318c8068bf08067007c00e86ef05f2000c01983d1035202440ca8c63185e3f92019c01d0006007c1eb83af0066024637782f9231a418c36a8e2713de0cfc11789ad09d636dc2d890c6803b000c00f8c490132024c1ea83db036202c400e86690a22181c4fa401d8006024c1ed81b10daa02640e58b0907aa06a405890910492007c3458c490b8a0efc6ca858118c62bc436686c105f622745278bcd04a60ef44fa8c09003a46d42118281055217dc04d82af016e0874048860d0415026e08b809a8163000c04983db035209240d8809907aa1b540e5801f1612076c0eb81df016a0c5c11a81a10162032418385b118c231ea064c00307b606a4124801f07aa1a2c52683bd13ea410c60482a901920fe42058c610b3a23e446b891b0aea219a064c00307b606c40fd8219003e0efc1868c6301da32a400b901901b2051c0208cb90652224404b824e816b007c001809303be076c1ed81b10daa02640e58b09043206a412483d50d1631242e283bf061a1b3436082fb062a227452781a1179a094c1de8c4118120f948da82a9013602dc39c820b0d2e1834109829481370ca4462811d094a3adc740831f0b4d024e0018099003e0b7c16c82cf012606a4852904b0b62318412486d5039631242c08af10d9a1b0417d89a3179a014c6048feb096a107c32c847f045a0a5c423409381320b6436a800303960b7c2c08d95214a007c01983d717c61a2c62485c5077e2bc436686c105f60c5444e8253179227d4604816b105e16cc23591690a7a063c04d8c8b074a024c110831f05a621c204dcbe3031e1a2c318869f016a088404d40b5852e20c443584bb25760c8a04cc003003e312404c8c2f03b6337432e80db016a0f6c46981a90492032420582971e0607b473540c98aa6078c3e040b5803e000c624809903b6197466e81e1185e1b541368aef058e09e45c78bbb0b0e03d41eb80b51732293406440b599ba0c5405a40f5971e176c22240b580060f5c00f8c490cba03b405f83810e7627d47f5846d0d0a08b204cc003003e02641ea83db0352092405a8b99062e1b3436086cb05fe0bf45e680f513ea33746ca8423036231244fa804711bd03d600f8c49080a10740e840b58006026400f8315007202d462486d50cba079c57881c909a2154c63086cf0a5a1f0205ac03907b606a4124801f1892075c11a81d101631bac0804099813202d45cc8155016103262368143067102c604c80b5062e1b2c36086cd0006007c8528c4907ae02c40d482e704920a745e688df06c502d600f8003062e322416582ff080a02d41e8889d047a42943af8b9904322bbc1df8c491882032420585910bc216cc5e440c981aa142c21087890a36148c5d8844b0e520ce46458443029a388a05ac6c10d9a0f5c0d4808f0492106c5e6409981320c54001801f189219746ca8af10aa63f1c3e383630755026601c8003041e0f4404c80b512ea104205ac003041e0f4404c823d1912086401c831515de429400f8c490a160efc18689ef01da02d405f80c9192a0c1c06a85b106e203d407c8759202e1d543988359192e0c7c68e40c98006007c10783d1013200e407680bf002e0c544f7823d05962bbc8528c0f195a3124604873b1fd627d421186850192230c14a8323063e3152107c23d0596000c644821900722bbc852801f18920efc1eb83c10352023c2d88c6101da005c05a80bf082242ac5498c0f0f12142c20f80d505ee0dc407c90c9192d078e2a98c6307ca1f1a0aac3d11289040624f8bcc8133007c019c553023d000e00f80030d761b1c18b803301321bfc37e82b313de2e5419f82331606184414783cc813300cc001801f013203ec16c8afd224243dc05483af036903ee363831706ca326402586c7062e0d9438687050d761c2c3628d951b6e464c77584711f62099c24a40998006026401340a18e1a1c14385803f1986364a04cc03300061b1c18b803903b62b3c64c80518e0a1b0c1178eeb047a40ac1e28e6701a9012e36383170072076c56782df0eca47ba019c0030d8e0c5c01c8707003e313c8528eeb00661bfc19887f701d900ce00186c70e0e313c5778317003e1c3438286bb0e161b14012875b0ec2159427e8494804f19743d74025807e19cc3b290a50095000e00f86d500061b9c37f86fd004a418c8c682f90566389c4f78fd312760cfa012c003004a009c82a822b003e1b9c86d8ab70dfe00cc00f86e70dfe436c57882ff0d9a41543338e4301320f6c1ea87d100a2061424386928133007c37386ff21b62bc417d86cd20aa199c72182e306620264145902b110d) (q (ReplayFast.packedGroup 6 0xa6c42182e70156433c7a185150a3a0d3a026c003000e46745c6829b003e011e6448043811e16c48674007803e000c00386c7062e039c0198e030086076c0258cdd008e195c16c8afd02b63262023c7050d861aec362841d235a4b0c8fe80708087007c00180070d8e0c5c073803301c61c3438286bb0e161c1c362804321b613246ca804d02b6011c012404da0aa436c00f83db07ae27d41454043803e000c00386c7062e039c0198e030e1a1c1435d870b0e0e1b1402181a50492056c012832f008f12543ad404387b608f44a240338aca1e6a003c003000e00cc51882d915fa44840ae815f014e06941508b2e8067000c00f80330e82001c36a920f0816380c373804b03b6006400b801309b6195c50389c9083a0bec30e8c470962010c0d281ab008e431c1ea40438dce0f6c1eb808105ae212c60140338006001c02581db0066010c1ed404b83b2078453d4043800606941248007003e006400b80130c06136c00c80db0cba142c36a83690eda165c07384f70c0a0c5c36083991d36363c469804d034e1a1c7df8e791e1e3ebc1b08fa28067001c0ed80030daa483c1b482791325002e00b86eb0f7d001e001800700160f541ed81ab001a27d402386a9000e002c1ea801f00060f6c0d2800d077a0a944fa824900661d043738a5121b641542058d950846086a019c6310006001c00583db034a09240d583d5003e0efc18689f5077a31ac02382a500660c5c36686c105fe010c50785650f02301497b816d0b1a2adc8da80b7044630dc18f81530dba0d62021c3170d821b340d28249032e292429785430f1a05b47e8853d0a7616747e2880d0f6a248c2e884bd16724b14923403380060f6c0d282490d160efc18680e702ba056c5078565156e30142058147016e088c8da831f06b9002e001800d0006002c18b80e301ce007c0198e030aca0c8421040338006002c18b80e301ce0374003801f0daa00743738ba507b60f54467815d02b6209c013881d0bf6195c66e85170e2a071a013cc8f13ed007636a865d0caa324c766400b85fe1b043668003003e002c00e8e030f0205b43b6401d80160bf417d86cb0d821b340038003003e1b54318801d0cba195c5d283db07aa14f40cb81ab212227d40238c5f0c3a00f420a8035004e24ac261900b120d009e4688027091a11540198b49080217d40518805101a1dcc3c284530d221982019cb451456092c8a440278066024a00ec63100160bec17f86c10d9a001c001801f1d9a0c5400e8ba521660f6c29e8197034a092402183f902da14ec2ce80270bea171c4064027804e17d44028773145a2bb41398b6c80872e941ea853d13ea010c20a8923120e319c20087c908a6130c495404380261b2c36086cd188e14ec81685bf0b1a119c965401d8f02107432a400b85fa0bec17f86cb0d82001c001801f0e82165c0738a490a5e150c27b83f9081a05b493f853d16aa363c2ce818d027e27e400592b701aa19fc0df81f708b9002e0018a4902da007c3a0852f0d961b044c186310006007c3a085430a7a29242068c3b01ae0f4c0cb8b7300161ffc4038fc48017289c2e88b31166d001e001801f00a2007416f8007062e038c264800b1c061db2005c01d05be36540018007062e294c0e481bd00a2038c2649077059e007c85283bf0daa1a7c3508bd31d2a2e3c00583d1101616340ac84712082064c1868043174a02dc50781208087142c36a830d0aca28043798041039e010c18f809519e9001e001801d062a0b7c6ca8a4f006a001c04586cb0d821b340f78051003e041c02590311c06159482287808097007416f81ef00060c546ca8a4f006a001c0458107003e0bec4fa89bd0d9a1b5416786c100a6014485282ad077e0c343508e95171e16343ad92f70a7a159482a86f30c62024420a8099009617d440687850f32114c25e88ef20362c9a04cc09b11a200cc2fa880d0f32406c1328a2281230104595804310d60c940fa4007a096001c76d401d80a24294001801f0daa007418b80dd01c602440f384c9039202645d28e03147e280432b81c70cde073c020831f117a23048b388b6813319743b6409180060c5c07180dd003e0efc36a830d04323b34165823d1926380c8528a0f0aca28a406a8f15131e3ccc5aa880b1d62046c7bc401d813e014400e8315137a0bf40f38035091a429436086cb05fe0bec0488415003e0da45d286fd0a7a18c404c409f8d820c54028801d137a000c00f809f0dfa1db204fd0a50d960bfc17d831500a200744de82fd03ce00d40488455082a0ab4001801f0c6219745d2853d013e028e2fa880d0f0a114c49584c301364524468824b1459027e200888d04ca232a04dc7ed04ca286204ccff30127024c5ce87c8812703dc229409180061e2432e86572362251c0d5816107ad007617f86c10006007c766823d0dfa0072028c003003e165c0738a49255e14bc18b803d081a103c1f382cb05ba0bfc5ea871b13bd012e6b483ff0802284a019c3ff08022c82013c53f15d6198c515401d8d821b3450785650f0205b420e8655013d000e00f800318920074019804b03b6009c16c8afd2242070487b81a9075a196455d867b2431012e019801d0d8e0c5c001801f189203ec1b28c9900a2009a019c01d0d8e0c5c35d86c5003e000c624803303b6009c16c8afd0382012c32c860f2431) (ReplayFast.packedGroup 6 0x2eac6c44025804a31ec012802700860c5c36080030201010e00183b5019e06dc0219197210202bc11f823100a6192450789e310822a42029c0cf134a4554507868d16f5010e00183b5019e06dc36a89e100860f8c39e81df01da412406086e70852066475f4043912e23540e988c2804f00942b28027062e035c0ef8a4f01f21594001855d066e010c40c809100d62bbc04289a500a627ec04cc631235102461da81b713c230c443340538ca20672021c0f900060ed420580c8804f00942b280d7004a0acc2ae85650dce000c1da81df01da08d400b8411004e494c035909d010e2ca41088071093e4122013c6d500061594076855d0dce06dc0298e2721664122012c003019e009c01282fb17321f2c068811100861924463886512421dac473404380062e6407082fb0252022404f858903be02140359197059a1f2c08880d103ae033c29e804309fa11841218653247a23dc432892111ce12f434e40258006009c012864900e7033c46a88c305e60132012c003004e009418b82ed0d82436c026c0cf13c2225c61e88d4804b075c0ef8e57002e009c00184fd09f600948fb8073009a199c245902b00e1014e1da83e30276143422f81450f89009618a81d703be395c00b8fcf00060ed401380cf0daa00948cb824d047e08c404386a9014233b450d80930c55009627e84fb247a0c5400b81d700060ed436a805300e20fb41f880251b121b3c50085b90126109c046821713c2276c6e38c510749014e27e83b50216148c37f8acb0aa1009e001802705f62e6409481d703be0384677808501123f3c035809f01222d5c029409189fa0244233805281231234029c66d1991010e383809312c5009e0018027047e010c04883370e06014a048c73d01f9010e0139197010603cc0eb81df1cae2694118823f23463f3c001833700860c5c3f98bbd00a703548d44043810626940438337076a033c36a831509fa13ec029809301321fac02189e10122276c7ad84411ee1026635e85550a42311c22e84551905014e00b83b501420cdc4c88c8d0c4e362424682c500a6045c058402783ae077c72b80170006009c04c836f173e029a04cc01703ae077c7e78003076a278408080fd0dce03ec5a584071b12026207dcbb3083202662dc80b0804f075c0ef8e57002e3f3c001802706de01cc04c858914ae2d2c09b40278006077c36a84fd09f6009c35d809301fa1554389866d00e203ec95c842681271b94927402789fa0c5400181d703be009c72b8fcf066e0ed406786d50126045c1f1899100e1045e06c91a88127000c1da86d514361b3c1f184c5216624f2013ce57002e0ed436a810b020e1554049852501164274979831509f6028401387128203415c07ec0cf125902c64ed80b081f712345d8807081f315742b286e721b503d6329915481b718fc31b892481b318dc55c40d7847e4552064c9e101ee3fcc7ab405f973220d44f0805e816b03dc7db4071876a01c2058c0f71ee1029e03980988147022404182e8813f04e45da409b96aa202c1be409993c20cdc1da81b7027a2264618885710c603dc15b8ba88127395c1b78073062e0cdc00b8fcf020e2d544ad8083232e024c53285230a09024e1da81b722ee024c04acc310e99024e04983f90f8a32bc8084093876a091c3e2855081230ed40db89e103323b0203fcd4708623d8a03ac5b913b63dda038c9e10aa1017e2b28a0f01ee3dba029c1070b7e363a028d28f205e090a026c3d90035012e01f80478cfe0edc11e823b0789010e580857e806708d410286eb040e067200fc45700be1c6a003cb7316d2167c5af4003955e007c36a8003000e00cc0d78593233a2e341d783ad008e1c2c5bb80ab0085011e5c683ad075e467436a87ab04f2011c0284033803e001c377800322e20be48c69063009600cc5d28df9009a08f402982d90246132419f852315b1014e003801f000645c402580331bf2418c02680dd231a08f432b805303b209dc00d841d15b20dd41f38ff880a71c1439f8d95022a11cc775404d9932056c1ed404b8006001c831804b009a2a24518404d8096001c831801f0dde0be48c686d5009a2e9486d8115069e146419f404d800e007c377804b032a463417c800322e21b5446790630aca01340298115069e0cfc29586e080a7001c1d6801f0dde0be48c690630daa2e0c16f807503ae0a0c41d80fc809b007c00386ef0096000c83182f9231a1b5402681e7022a0d3c32c81c9067e14ac03f9233171e1a7c5ba404d8006001c8b88565231a0be400f86ef0daa233c7668991028d012e003918d05f2007c377800322e21b5402988cf03b6418c06e804b22fe264432b8df90099014e003918d05f2007c377800322e21b54467906301ba014c1a781150d920cfc51f852b20be0132029c007231a0be400f86ef000645c436a88cf20c6037418c850b1d9a3dfc1ee8991191e2b745b1804d0de62e946fc8195047a08cc1d783db067e0e740ae81510e26147c33684750cfe08641df830d06b61e943d1874f21b21ef487987310122315425d807100a502463eb8c870862376c6ea828d1b5501c61ef83e080a7315488a8d2c809b159400e86e0800f000c00f8007035e2e3402690dd0b66433a026c003003e001c56f8b8d233a312439182c9009a0144617804b218e197420d873a80a31b548ce8723171a))) (q (ReplayFast.packedGroup 6 0x35401283e71492000c08f81db076a028403d411f83b60f9c08f8122826f08fc2a8411f815e19b402183f501aa00941f38a4907e6000c00b83b50daa1bec3d480a1023e1542057c02507ce0fd40218003019e2b2c1da80af08ba3da47ba842b1ebd02560098017015e071c2b1826880f7025403d8f5308823d82050c9f114d20282091c23f028d029e5888ab908024714053411fa32e15740418d852521046e58884a915c10356328915e818b37247b9847d1eb902be52480af00bf017c31240af9492017c31782391585017e375855b023d010e00183b5004a010c03a803f00be3b341f28a491832000c06783ef076a19fc20e90b3159602ba02fc0251d9a00940218075096a00641f28bfb1492017c06290db0ca61b04372831719da1a243f38e2a818b076c00180cf159600640f883ef07ca004c25a83b500a63d5478e80af083a33b4344806f053a3d5c6e28f3708f2098c50a405f8236017a057c123000d017e0ed80af004a010c1f28a4900322fec1f7801300060ed403a803f0daa159450784450056173c06a805f062a185a057c0c5008501d61f68ecc8087000c1da8025008602bc01f8c1900e904863a48ba7186a1df42734075823601d208ec3850e121ec408e407580060ed4057803f004a010c74a80cf0cfe26948288acb00ea12240128043081a02bc2cc800303723b340b2801707d204fc005812280eb00945248ecd0032004c2f38c4707ee157c59e84e100e902be0218025015e048452886bb21b50486012800300863b3406783e714922b2c0578667076a15945078c6d1d2902be01280031d9a033c233801709621a1433f89a520a20a9c09b81210ca21b94057412180060ed456581211d2904de09f84850372333a090c745047e0f8a021c02500860484093c64921b61b0418b80e701f1048e2c6874b0b0612dc73241218086009409081230816039c5de412394924552090c0430ca219fa08fc3430816040208eca1d154904060a3823f0201046e859867e812b3dcc04a8f66822f44ec5a7410d856e28ca080c10d087204047c884331f0904364a9895d1f1a10d47c04101887e10b47d140fb8936010206ac0d50816254c7db8f951e2a2ec423b8cf31f9503ce6a58f73086e3d9a076cd491eca10dc7b840e99a9a3d7c2218f748197195406a89a6800f156c59e85b9000e3dda057c5e7205624c2051cab9201e029a050cab9201e0364053407180a63d62035c5f300a70ffc2008b2480a30dbc2c4813708d24382026c63502150116474819910ce27cc49140278112028c4fd4025800600940139197234648040578083008a1abc0268053047e149c028870301e627840354053804a009c900811f009b076c01391970106000c022805300a203cc118823f010e1abc8d180a1240200940268071189242cc37e84270d820c5c69c881b13c2231451e807b033602562158f5c80f710d42178f5680e30144079853d0daa278403581cb012a033c06889051d1623da035c3390a923b046e481451d41014617d8b9918e22ed2026c635020d009e0128003004e0bec5cc81db03ae077c02680510c9201c482b86bf1732163c6778b570e0e19b44134051804e0bec5cc8025009a15648598c491a72109403d81d708c2026c028404d804e0bec5cc81df004a000c026806b00e303b405f8bb506fa2e1c0c285e280d7013401381db004a000c2c7812905621792026c02705f62e640ef81db009a03b405f87ca80a3073c0dd8040809b009c0eb82fb03b61c1c01280030daa231c02681cb019e04a447b82cd07fe487c048404d804e076c0018071004e2e6427e80e1004a163c0ef82fb03b61c1c00186d5009a1abc0358051170e2ed4389900713ed0146012858f0bc101360138b9909fa00942a980e103be075c7e78cef05f6076c38386d506fa0dec0269007013e2f9c33c8050813f1e241fb89c90ca901360138b9909fa00942a982fb0136000c02687890aa2073c119823d063a010445988b90a1e0f247194091848638f42304071856204a2026cb9901c2075c67782fb03b61c1c00186d507da26443a886f10c46027c30980a30485009e0ed8071004e0c5c360905700060134013c0271a7201c4012807b0122312439e8d39084a01ec0a340c19ed63c8432f8f7a8123000c0138d3900e210840a380c10366438c04840c180e2051c21080271a72009436a8fe90bc612cc09390190c1203042024091800606cc1da87ad01421b5432a86090c26077c713407183b6009c0018025012201c418b86c101961bf431883372351032e2ec85db0d9a0bfc74e857f0195035e0678aca819714f406788bb120902460018337004e009436a8071062e1b0406b90db0dfa42cc3188ad513c20cdc1da80cb0b220242065d18f019619b405840cb819630c48a3885a81af01c4001804d862e0bb40264095a31e0252038c02713aa01c2039c00313c101c6039802521663124001802703be03b400b842500e1032631b8b8b120102c63828cd8814f17b43f88401159a2a541cd8af680e7000c039402783b60094029802714de0c5a013c053004a163c00180e101d224bc28080a7081e009c41583e7016206cc06483270bb9032615882550782009c1da8c49021a085c06786188163014c08f8024814f101c202409180e22fa42f04053804a1564021c00301f900960ed8024804f) (q (ReplayFast.packedGroup 6 0x9e012801d000e018c624800509be013436a80b1002e07fc0878003076a05044f080270e06076c5b1866d08ce1d2c2ec805d0476036c02f405d81b603ca013c1db004d013603a8be70e95009e001801d000e1b5400280b1004a137c0ff8019076a096c33684670ec6480c0ab8151047e19fc11e8233055602cc0474005800e018c624801700060ed400e80250b26042c00281db062e277c36686c705da1b0437e85290f3a18c4119866d00de121424480af084e2f9c045813f118a26ac02e8c510ada242448b89150b9623f2002c00700c6312400b8003076a00740128593043201340ed89e107c61e7433680730e06009c09f9047000a01d41f28be7091a056c2f04005802e04fc336801904b6042c33f83b502821e241f38489199e176425c808f05022a4c04980ed0956001489f8b0480e71b54012800700c60c5400183b50b263124026801d03b627841f1879d0cda08f400c825b0cfe08cc1558073002e042c462823300ba19fc62b831f1c96197c73040738b26118c64681ad0df61792002cd4319be33dc6a28cb501760012037cb111572291c5704063803a19fc00180cf076a2b2c065402b97aa01bc0158094809b465c9008a24805301bc041813e803b009400e90b300524abc0ed862d00c500ce4948905112e04344734029800642cc012803300520c5c073801d00e500a60128033062e039c00e81db009a000c1da90b3046618b42b0802880bf3db47608f731e46397c79d816f093242f2019c0251d9a00740198007216600942c98003013e017c302807280bf027c01986cd21660074012920d00ee0a9c118905106f245ac3a5805e813f00cc01280e7003a000c85980738c5a15841da89e10a923de202fc003004a033c56581db05fe004c1da80070b2604fc9658fd50b7618b44828a41123100ce001865101f900a642080cf1185007601286d5003a1c1c17d8b991d9a077c06e8c92803b0094014831703ae077c06e801d1d9a1074019401d804a00a418b80dd03be001c6248003047e0ed400e80cf15960f8a014c0251d9a1bac366802905fe067420e875f054e27f2021c99f0b563b341f6812e805300947668029000e312436586eb083a260a014c6eb000e00943078ecd1dee004c62482ff0d8e1b343758adf0052010c5e6853b0b663a5409f8ccf23461224242809e80870bfc82881068053102c05784b108dd001e0128add000d002e046919a800f009476681db0006009400381270086002c0678acb00320ed412d805f07f20f9c1f283eb00e62de431b802881273df47b4843d1a9901ce0ce86250126243c060405f8032096c00180cf076a292407a8acb00be06745a8840116f218dc7ae405f967a156c7ac80731e41002e00380030c62194c0ed80cf00160fe4014c5ed0142403a005c0070052199c012801903b6000c021825b019e002c329864f0c620ed452480a716a2100470f83ed1ea6154402f860104723bb2053cf5f1e4a01ce20080a280530064012800703b6000c12d80cf0016194c3188073081600a4073831724fe0bb40888af51f8a201488b80a194d228da039c0cf076a29240298a591e39017e0d190108017000c32980d6800f010c0018025000e076c0f9800b00e60fe402f80a101b6029a050c3b51efa0354792405f957218dc02f407380860094005800700e629240ed81f300060ed4050811708023d7478e80d58c6e18fc50840a180060ed45248f7d1ebe100431b890080e70094524804303b6002c00380031622100406c80a71f31002e021802503b6028400383f900e618c4001800b014f0354808400b87f218c40ed8003076a17d440388210efa08fc6a683e51ed210dc34a800a8147280c56d40a18142009403a804303b601cc0f98003076a028c7af8f1d0cbe3d52051c0251492076c0018401023902860398003076a04da039c631004a076c003800300e60fe402f40738006009431881db000e2924588840100bf2ae44f885ed0efa0984005c9690e91001e0218007033a009400180cf076a42cc565800b07ca292459e855b16f618fc7bc400b8c5208bc48785631e723dec7bc868f16f5001e02f80250006010c06783b50ca22b2c003807507ca10742498a49167a156c0f980c0800f000c012804300be033c3288acb076a1b54003840d07ce0fa401f920f03e6002c59e855b0181002e328800a800f19442f38013003229240398c4707ee138400340738ca2004c00b8467000e154411c81c680bf028402f83e5014600945248003008601cc1da80a70c7e18dc599909716d612f47ab40a79eba3df420081168143017c1f280251492000c1da841d019e42cc59e855b0141028e0ed802500be0f9452480a700060ed40128043149218c4051823f235203a406aca0d0ce2068a051c9f114d2028a053c3e500060ed420e8651167a156c06780a195960c247b7405f804a000c1da80a1007e017c36a811a812b02144fd405f812a0284021802500062924057831701a2017c08f80a70e021afc35e83f6814f0ed429e807b01b2029a02fc5e701aa017a08fc003019e11745658019076a076c12d8a591e49025600183b5014200fc01286d5012a046e01481db153d025604a8122815f1b345174095804a010c04a853d149218c40508003076a04dc08d80a7188e03443658316812b19442f382330129028602183f5015e) (ReplayFast.packedGroup 6 0x3b42fb82d104320c64369809f177629f41db813b0cea16842b591571136029439a91f1223605e4359409f8ac60334376811b041207743ec8fcf14721e2c41c91ed075e2d4a04dc66b05a20014379865522420ebc04f80ef0c5a15848a78bdb17ba072c389809b0b16364204fc66b23ce0b441df821904be265c87b8ced0466468c425813b0cea1acc2d0856b02f2027a02fc1230c861bcc18c8233047e03142fb91c900be18b404e405f800a07740ea82d1077e086412f805f0b1e027429e81299f9e036204ed1a90252491202fc6f314c2158c02f89db0b723c4c7a68d77050a027493082ba818b08fc0ea81230de619548f98afd22420eb41d7812f026e322412e80c4826f102c3798561203a109c080412fa2422bf433481d505a208a40978c8922ae0312097c6f314c2158c04d901d13b6109c7d28d77086e3ed2094c6db213d049e8d487b3073e1ee44be4123800a047e37988e4823b190c92240af815e238208dc0150606080c5894117819a285a088c48d02b6408a086c59909124932085c6bb1669041e00c9190813f0a14854400f813e003c09f40ff9fb631fa07ec017027100e601c881301d503d641581ea81db193c0e040e98de6018c47240e7929e0e2c52240e18aa63a12022c04509d103662818baf0942140206bc005241103562c48390819f005c6fb40cd89aa2d5a065c9830cb9032606f834c80a7014c40840c585b2282a060c63f095102ee52e87f114e902ce5c4827b0f5502c61858c8c815f0d4c45340a789de406c3e7885e81471b6c36c8a6b1199007695283550039003e0078b88814329dc1c38af2813f06bc2c98c6480df0c041d38bcf205e01ba00dc6f500361b3420e853a8137170425b86a6804b348480e8024813331043a384d10aa606446d280ea812b0e9c8ab409398fe249a048c8a10a9a3a1c5314085834a448a041c17710f901fe2ff83da80eb0b441db40738f722542038c071072a0e4c427407191060e5c428406ba1ce1f5a031c005156223a2022c003008901763fe804a80a7001436a8828809b25344dc404ba01a266201ac03517a90116022835725c90116002886e808307840ec8e56803b21e42a38874800b0014022801d05f21b5400186eb04120cec8f68105019a3d4200ec071008a312402e8add00e201145d28071000a37e436a8071008a1b9c02e874100063124766800505f2418c025801300ea436c0ed867f03e60c6400e8219061a08cc11e833f067604142918a5b077206e41408053008201fc0268d0706b61e8c3d3874f21e61e5439887dd222a0b0469386911a59012e86d829f07ce42c4025405d800a01cc03886ff0089013603f83cf00a501160388045000a0be483180dd00990116002806b00ba0114031405d80e21ba402e404580e2001482f85590089018e03886e90aba018c1198db480ff2a842b98d0c80ef02646fc4075846201d4024404d8dd20132039c01d008a24b2038c01d1259018e00282f913de0cfa02ec2f901c201367f18b12808b1ba417c89ef1fc60cfa00ec1db000603fc03980050dde01c45cc82f90f9602fc0ef81d700361b543838c8f00c6013402e899f17e21bcc00180770b121d4400e859d00890136377925f07620be40eb804d17321f2c05f83fb001a1cbc63a927b0b620cfc8ee8233146901ce002807109220be40eb8b990f96077c08880d10c86000c03991711f9e01742c4807f248a14f45dc83f90bea20343b488150a7a17940cb814f0c4101fe002807117320be40ef81d700e645c402e85891f9e124432186f314c2158c37c850110660fe498b4077800a01c417c8c7280eb296c19d40738cca190c248924480e3000c74f91e880df06241be406ba0c60012031c00301fe000c321892711d217bc40388991256208452a405f97563a3202ed24b009a0892029cd031d86110c559404d8112095c91f404391f2241c2018922807f0dec91f83ba8067352c7ae84431ee500ae0468216804f304435140258d121a9a00ec53d12e62152003c01d000e01fa00ecf531a7e10ec7ac4007888e10b46a0400580061b5401280070b26001400e92670252164c36a926705f62b1c16680851732075c1fd809b255e000c067840b232e02443298233118617942f085610a3603ea00ec0250006001c36a8005076a009c00e8667039602c435d86c7007e3b3486d831707ce039c2b08186803b000c003800503b6077c00e80fd0ca60e8c86d86c1062e00ac324853d081603444f083b511f2032406240298892113c7ab401d83b6001c0128005004e164c0ef81d700060ed4067864f21662b2c00e80e71cae181418b92cb241a0bb4088866f11aa0dcc44b40278006009400386d5000a033c6248acb076a009c33381cb016200fc1f18ecd08c6468c54c40278006001c62480250b2600140678acb15be076c5b181df03ae0ed40a0840b00a63c740518027062e034401484570bbe40dc5388c09133e16ac869852102a211a47ad8e551ea63af48ee817d094e42f479b402980a601ac406879909da133448c402783be076c2c986c105fe0c5402192cb0052277a00ec40b0ac218b40384005803a00140128003000e076c95787070daa033c013879d091e19b2013c45d006500160128ecd003a001c01286d500c6312400284df0162013401381db062e19b4360846720ae1d2c05785d91505)))) (q (q (ReplayFast.packedGroup 6 0x3a032c2d114fa01d4335882700f2020c03287d0812b1a042b4407780ee019a041c27f038a0252033c0091259003e624806f0dd237e485986d1233a2e342b88d8b05a208dc6f68c271712003c03390cf095e12cc77587ab0106122404b90ff1c5a0cfa04bc6d10212412419a4093a33a2e346c583d12386309a037c3a714fa01ba048c91112560216060890681071ba436886c90d9a1c6203ed0570ab2241a031c3ff0b5e1fc202fc395130a26243198bac80ab4434073404b9162292c1ca896a808f011c4f483891495011e1c9838713fd010e53c838d163d007600e85e8805f132c1878b84803f152c090401d903e04ca00dc2f10a25002607480030012190c44c8fe1115d0026004800300c600265a1811f003600241df864304320b4464481d514fa467400e866b1612025400f80ef229e0c647058e0500021dfc3ca91d123c2445470082310fae334a00fc643023e006c53e83a7003a19ac168919d01c2027429e81dd0e220754094401d823e0b441ed8009003a4804801401d8036047c168919d0c86002400e80ef14fa075464481c1012a19fc6d083b70b221c4c8a78bde803b0b441ed8a7d0da62eec1e291a32449006e08f80431686047c023801d00120704025801f0cd6006a00fc04b200600bc12f801f041208642fb83bf0c861bcc18c8b3d0abe327c64e8f4f1e2a0a140fe91e10f2a0aec55680971d9e255c6f2404ba00600bc0e086430de6007c2b1809f0095011e00e811f00122d0c80183d507b60ebc899404385a22d0a00ec11f16860b4400e811f03aa010c62e809514f9010e08f801d010a190c02186d30b2e011c38583d507b6015437784d100be2e44280815101aa4bdc196805c80bf14f45fc809280ab124402a4047803a190c08f80090086165c36981c10c86011c53e404b94c202d200ec009023e070400e82d10012047c0e0801d00960f6c53e81d5074e0ebc0da915717d9011e02387128097002408f81c1003a07740ea864300be010c385870f0e220f541ed83af036a02b47e7824306660cac367804b06be0fac49f401d8c86020c3e6807d01fe14f400e86ef01221b4c5c88b9309a21c3401e81e880fb21ec1aa88a880bf047c1ed81dd00be075413f91b91a42097202fc0a900d901565309244803f08243af8a39003e1f62028c6ed05f21b5458c89ef018647b419e820d0c2218543058df50e0e0f3452d82ea801300240018063001300245a14025874e2e8a004c319000a017c00480250d1619a432782d502460efc644900123e6448404c80ef0466075411f91571b42453c24181cb17962dfc5e180b9178d0096004805f000a1bcc32a820902460b44644919d14fa0f6c1d683af004a19ac2c881dd047e0144077808f083e453c241871316fe2f5c21b8bd080a31b4c6208bbb205245ca012ca7d075e0eb4168919d19120014070840b03ba082404785b1083e2e5c4e487d9038e45ac623401f820647b2004c05f0246002400f866922420ebc8f38afd0c9e0b4437981d503ba08fc0128565019e180c80e8afe804b2bf43c68c9919da01a40da401f8012193c02f81230de600942b280cf22420ebc1d6866923e61bbc32182330fb2136c0288571003e023c97b841b065a46f435891e680a31bcc507800500a10096091800922422bf4327866923e61a2c168821904be0c640ea8233047e00948ab85a90b4215ac2b7911923e2407c15e4051812646a44199179005b201c05d40098246017c3798655041247240048a0f0aca006c0ea81dd047e19dc0168103020a1f6426d841d237a071c8fe860307b100b60ea865523920824377912523da43fc1d786b9060a00b200dc6f30aca283c04d400980be048c379865504120b440ea81dd0012006c62e811700fa148c08181c7139201543ab80c8803707740ea80050036040c3ec80eb06dd002602f812309a21bcc32a91c9041217dc16886ef04320c640ea81dd047e0144042807d020627243ec841d0196028c05780090cea16842b5907b08b21acc0f88577014a47c495a40af8da60cd41ea40a38b2e0214369927b23fa18e428187050b060cd457c407d83aa1b4c32a82090dde44948f690ff075a1b1c182807c80a308fc0ee81d509a21b4c379865505a21bbc00d810313921f6420e80cb07aa0cd464c89a51611006e26886d30caa472410486ef224a47b487f83af0d8e0c1451c87370036107402891fd019500b632a81dd0fb2006c20e80cb23fa212c1ec81ab00ca00b203ec65503ba1f6400d841d06f2032a02fc05f015e017c03e86f301460b4462e81d5018a19548f99157224103168e491570199028e530805f00fa08fc37985630cee001432184a311b21004062864f014637a2062c0050c861e7c63488330df21ab43c1407d80be01f4057cdf3024501f603e80af0c9e1244530811c815f1bcc2b18a610137102c7f980f71f1901f604d82d10de6158c02f807d23e62bf489085090b52056c87b407d80be026c16880850de6158c53086430caa08248e4850916a6173403e83f9033e1be436d891081371bcc2b180050c86227c05784030b9223642ce8c1313b5017e00286430de6048c168805f0cd6026c37680ed239208fc062862d0ac219dc06683ad075e049c64485910bba023c389837909661ad406540cd84121bb41e991250f1643aa062c66b041208fc376811b2392) (q (ReplayFast.packedGroup 6 0x2442022c0050091009e0138041808a00240019058804f010423a83a30816013c33490990dfa1b9401386ab05b61e22027c3a321320242020c041009e225c84c83a30dfa1b94447888d11260bd43f2877d0fe1013e23a80290092463c027804500ae11d41ff80651912465a032c00501ea322c65b404f805211d4024918f000a015c1d180ef229e0002024c88106960d1c457800311d100a60148047801223a4462834b068a00fe457802d800a2202014c0290b2600245c6919d108606bc14d90cf0326023c2d280ab02d2059437b802d0006146c02f8788805b064c1704029810e02342c9800900ce019437e8b8d0d761b043728029007e209c7e4802d0092013c00881fb04e2095a016c00900ce1bf40328b8d011a1b04014803f131a00b400480670dfa1b940328b8d011a1b04014909900fa2e643c48c4317ce31d2016c00900ce1bf43728065171a02343608029007e3f242c986bb104e0e8c043804703f600f413a90768053019c37e86e500ca2e340049099010e0234039807b253227ec46989a9005a09ac014407b8dfa1b9484c80210fce2fdc03d407d80124a644fd886880e7019c37e86bb0da2164c38980670dfa1aec0468065171a022c368859300e6178477880050dca42641d1804700f6109413c836c80f72e34004807a808f021c046804708260ba2039c06700ca2e3438180090746164c2ec84b300e60014021807c80e7022c043808d05ca40141754067801201145c6919d219e3bbc0338045808a2392033c707010e210c867853d096616c42b086d313262edc0338df300e61e248d187e71e8501ce0d7859309fa13c47a18163021a4662033c1af233a210c039804f04f61e2427e8f4280cb164c00486d121321c0c1d1800b13ea1bf40338c81219e06bc0018be700ca010e8d1804280cb000c032878880fb2784016c0f3005a3d8421e8d4480f70ed44f0807a80ef09441d4837e80eb192c8a5407387b60f5c14d82e680d342cc0258a7d0cfe01d2033c6e50dd61582032c2c3081612247a14045800a011202fc4fd1909015610081cd007d01462b385b8809b164c5fe404b8ca60702022c0090099010e0b48165017e03c2020c009008900ce3078c10805300cc0148d45088234fa016c44f086a3502012c9030a822432010c427084a021c969400f801e109200fc927082e244200ed26d0baa10dc2218f82803718ec00e400980ce1ba436880090036312482b86fd0ab2009400f82f9005a193401090630082038c15181d911f500b617c804320c6076402540258dd2006c37e863120ae156429e802d004a418a016c05f003600b402886e920ae156437e86d1024a01546c5919d171202cc6f68069081610042d140558dd21bf431890570ab214f420092f9014d014600d86e900f900b6374905700121564624802d00430be401040418dd2415c001855900a21bf2010c02115e1006e00d801f20c61ba46fc90570c6214f4012c90701a2281200fc05f0dd21bf43188125115e235c1c391a88037007c004801b20c6010400c802505f21ba46fc86ff0c9a012a012c01b22e2000c0db801f01ae1b4417c804120c6006400480250766066428640258dd2195c3dd804a8037007c032800900aa1ba437e864d0c62415c29e86ff00122bf4114802522a6006c0398a72803716e400d8a7514da1e3c03186b3132e297200dc9271222235c00d891a80e72474468890b13b646bc48940658012019402ac055110101964958df90c62417c29e86e90dfe00944918065115d01be41090bf0ba5019646b84c3070e20fa021c2f903de2c4c8458825067a0224084402185f2418c07180dd022a2c4a00fc043005a007c6fc86310012008403286e920ae157417c86e90da22bc48318d9501c6294c08a81c9067e28fc38389412351019637490570aba37e432682f915e20be437486d120c6365490480e314a641dc08a81c906760cfc2918a3f0e0e41cc2b7856b0bfa044c3008da8804300b46fc863122e2008444291a88043010c474401f805a010c037802112460194039889512061d4c1c7801e80e7190415c84c310461a642008821111a0e3c392406580e62c1c3238065080217d440691c720c501ce26186411112236c15a8401104501be021802d12460024440917111d2221432388990e4a20847e6892a80cb152c46d405f804201564748351115d012e0258b03229a2c4a025c33d067605c45a9404794a2102a021c003005b00240f2402180122202007c1910c090026004800500ee003c01091df008500868ef800523e629e41c38af4801f003c0108005115d008603b838d11d1003e03b800500120084007802d05a229f48ce83a70095003e03b8021000a37e482f8c490c621564037800f00aa45e42548072805b36b402383a7171a252c4aa402180ee00140048083005a22b403b8083005a00241c38021074e2bd2010c39506220e1c01682d104be0efc10c800907a62bd41808bcf23964724122818108ba19fc02f812d02a2054c1a08e0d1c1e000414382312202008466a402d800a42cc6fc905f14fa19fc03c86310a7a0e9c03281970126028453984c30ba600b43ff4093870e17bc40687b501262bac4b685d2812717bc4038821101a1ed40498ae909822b4a049c5e915d9020e03b80830dd200148be89ea810700140048a7900124992007c5930126) (ReplayFast.packedGroup 6 0x1d40ee827d132e29f404d816706ee0172052c18b133a0202051c9cd1245015600c8055003605440d58013011a0226044817e812b0064051408981124182041c4c3082e18ec229407d87fa152c80d407b8cce41ba013c6df0ae21f9a005c04b012a001603d807d011d00060208005004a009c318800100160b44041400b8002001401280270c62002c041c071228e241a005c0a9004a0294859808300d2002c33f840b1fe6386470a911d1c0d0006054800900022e32054c027000a0094077823d2339029632980268107015c04180a5000a453a053c0092129020e0048b8d01a2015c000c1af0b26058c90a8083008200147a1919d000200d2052c0250081028e02a80148133159c09f40958afe246a046c5831235021e232891a80fb16d448d407b8b6e246a039c135123501b6098891a80d7163448d40558b12246a025c4d9123500ee01d913e8093012c020402da19a246a00cc4d31235005e52b891a802b15f448d4013a0e2246a000c0070e221c2c01281af00e6010c000400b8cd6164403d40018ab2015463a8001007600b407780948003009c02a85e10e1a171400585570002018c00980a10849004e004809880171bec02440018aae000402f84248003155c02a85e10e1a17141f783f100fa48ac00080490142109c00583db007608f44404001802e0bec02a8c750ab234e400980190aae1c5c2f085870b22028c0468087011601b4663801504ae097c8a7800108f600ec0358cc510b1028e2ab85c5084e028402440558b8a028c02a8048814700241b340558aae156402a80a3014a2112051c03b014622041598005012b453c04a40a58032028e004803b110219445f488c5039e03ec18e83c30aa1015602a80a117d101560e780090076220432888c501f60c7411b8fc90aa246741da8055078502863288056813f2174267885310ba0bbc3718dfe80c30184058406780c2019a04ec0611b31026e0308c1680bb018402e409980c2102204bc061043d024e0308a1e80a70184029409180c217ea042c0610af1020e03087aa80fb01844c8407b80c21c4a03ac061245e014a039c0610f5606bc0104065a1b6015a01fc03b007d018e002805680c31b44020405fa166015e440803b8076000c014834b11d100ee4578347005100962ac8006804312246678169017e017a00dc6ff008100565a380fd06fd00461ea916307b5001e00188af00420054003830d20ae1afc2408703174a006c5dc85051766369c008817b0b720644212801c8037001c0108ba5004a001c0108015061a006c01d884301de019201dc007004200ec00a830d0036415c35f8481174a417c030806300ae01963a98e1680c72f9c080405781de163402b857e80c305ec2dc87531f2500ee82f8021000e21f41a388c08043008482f8347118900860108702802b001c00a905f11820c3482b86bb0e06194c01e810700e900563818347002a00863298880802b0bbc1fc800700361c0c31890570dae1b0435f8ba50be2203c3d08313078e0e548d5898b15e62d744218060800f00544918ba50902001c135807b0986244420b85451f3d00560108843174a1204003826b00e60c3400d905f010600ec8c580eb002a007c738831d063e3d8c1e18f068043210c003830d20ae1afc5d2803d04de163c29480d901d607e400a81ea800f01ec82b86bf174a417c0038aab00422ad45dc80c1154900860318a9d018210645524007800e01ec2408ba520be24442618545082e3e7c21284270056005c0458f0b021e0c7c73a4007861a0d1c00340119bda01f2003c0070036415c35f84810e062e940088065108603bc010826f0107007c70e406580ca2d62008cbb900fa09044e940078d1601ec00d90570d7e12043818ba520be02140038425084e00ac00b8013011602dc087831f044636c4282826e800f020c008809301220c6c300800725ce02f470887ef1c39024e11986568023024c048801f0022026404b8e708023338c666831d000e0f0c00880151b610266223843b1cc6025e18e800704660852049c31f0c0239c467184471cc502465e0884d088e10ec77c40858e062e9401981468107020c0428fa91f2e10c46bd4085810a3e1c21d8d5a810b10b42238d6681071094213802b002e022c05b810f063e39b473f843f1cf500ae2128427003200aa03ecb810a09015e09880568037006c03dc481124d006e5d2801b00f6415c36080d1062e1c0c31886bf167e14141fc8a6d0622404200dc07d0c9201ec06890570d7e020c042883911fe006c5a74085810601f4324807b20ae034435f8481174a02145cf85050b7209ac20b80f713b63e82042c8ff00c62c9a041c0d120ae1afc84d88430d820c5c8a7407d9102034482b80730d820c5c1a388ae80f701ec039870300fa194c1a3888080fb13945d2809080f701cc82b86c101a20c5c5d28a6d00fa229c03d8995099615ec3ae921a80f72e9403d8a6c80fb415c36080d1062e1394421914e80f719240608a7680e7417c4624067807a014a031c63700c5019606088fe80af04ac0a88080809f462c97180c68093009c4914045830a348489989fa805300244624027801223140148867004e010484c83a30dfa1b9402288f311da23ac31b84a8808b010437e86bb0e0614f41d19099008a22bc17780491736240c069890c809301041d19099010a))) (q (q (ReplayFast.packedGroup 5 0x40740188c23002e03dc433867500261bec03340138082003c018800d004a3484859801b0dfa27ec36083d113ae0df400988d7014604647554017808242cc3298ed680230104003800d0036003c859826b09fa00945c180f710ce007c70d8dd702963b22007c0410042003c6f6800d004a0042007c0410042015c3298023002e0284003800d0006009400d853d003a003c2138595203a01e407b802680470104003801b00420284001800d0322109427986fb004a008c0b9801d057e004c4ce80730121008e02b80790045009e03880a320ca248a00ec0510039008601083db049a010402b82df0dfa1afc012801b004e005c811802c804f015c00c8023801a000c01c40218082015c00c90b31bf20034012801b203a060c0b9842700420f444eb82df0026007400d817313ae004c5f0802901463142010c041001a00946908057216637e400889fa803301048598df9001a00941688079008a29f2006c041003237e40108597004a006c37e8c530d7e141c0068085004e008c04081ab022201548ca80890039008e02080210b2e006437e86bf0a0e009c6298df9004a006c04581a5084e0f5c0c9802b003b028c00e400d8082165c01080190dfa1afc28380e5021600340d283d707b6062c5ec8164801b010401280191bf2008c019808100ae01e400640338082165c01080190dfa1afc2838025003644f402a802d80a2028c07b8f8f1f7611246b840238082165c01080190dfa1afc2838c531bf200942d68e930fce3b5c02b401980ae40cc02080090042165c012801b0046006400b805507ae00ac02d84af130201b4046402b80820094010801700aa0f5c01680a50025008e02080070df601740508021004a006c02880a300461b3404b801c8047010401280070036028c02885970012013c37d90db043202840108141077e141c029808501ee35c473b8f8f0862008c7d0836b006600ac2138ecb1f7a3c3424b815102b60a4c7558de102ea00ea029c0410b2e008428380df000e000c004805d0df60164030805280b3010400386fb0121014e02085970042141c0728025000e006c05180510df6436c10c805d028208f41ed815b0222014c07b825f1ae201646f0405d808200842cb802500361b1415f80570a0e01442b887e700b900860208597004a006c0108827057e014402b857122c2017605186b28043010402e8df918a6015c0108065045e0f52032c2a525310086020800700ae01746fc8c530ae2006c1358597009e13f400181fb004226ec014801f1411017602080070df6019402080a100ba195a010c1690042307202ec041000e1c2c2cb84fd0012028437d84f10006) (ReplayFast.packedGroup 4 0x2c9c1ff92cc802b01f447c400b8356002c7184011802224aa005c06b00da01dc005400f801e18c40018005035e0044483892b001a248a007c041000600fc003853d0dfa1b5c37388d7070e24440178906800b0f6c0028035001e01040018057047a4552007c06300060132002c0410b320f6c1eb80630006003c0219155010a015c11b8005057e002490a8eeb13ea058c8bd9034800b010402b85712166000c003800f0aba1b9c042859907ae0f6c14d80190316005c00a8099000900662cc80630006058c04e92ee802b0f5c1ed829b0316023c00b80990096021c00a401787ae062c04980808023015c0208003000e000407c400f8002015a006c0410986001c29e8401173a1ffc03740038082000c006800f00224bc401b920701560f4c00384f918b612248e980a6802301040018007001e13e4006801d104e265c13d807e8007010400d8007001e13e427e83f9001a000c0128011002e00744cb883d00ae0064004807914fa18c480e8173030a438404a8de7115e03dc051809f1c4237840a48eaa803b01040348056802f003c001804905b200f41c1401380be0102008c0570012010400880130ca601ea009c041216624ac0208007004a003c1fc853d01b6006c5df87c91222249c041892280230104003800d001e13c4012801b0022)) (q (ReplayFast.packedGroup 2 0x407c800b120601040018057000e000407c800b001200fc29e840111820bbc144400b8082003c0018007000a14f4031914f00160032007c003120d003602b800100262db431f800c801710044ac4005800a06bc4918041000a003c0d78003000e15740058011010a065c29e84c30ba61ffc3db87e1002a) (ReplayFast.packedGroup 0 0x470082000c02b8001000a001c07c800b10c601040018057000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45089 : (runProg 6 (evenMask 217) (s45089,get4 s45089 0) p45089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h82 h94 h100 h104 h114 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s45089 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z944,(R (R Z5234 u63 63) u127 127),Z944,Z944⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6244,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨Z2632,Z7105,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1129,Z5423,Z1129,Z1129⟩,⟨(R (R Z1949 u46 46) u54 54),Z6632,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7291,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4863 u12 12) u76 76),Z531,Z531⟩,⟨(R u121 Z1274 121),(R (R Z5607 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,Z6780,Z2183,Z2183⟩,⟨(R Z3121 u92 92),Z7609,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5035 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1498 u94 94),Z5960,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2345,Z6884,Z2345,Z2345⟩,⟨Z3505,Z7799,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z978 28),(R (R Z5284 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6328,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2658,(R Z7164 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4789 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5465,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,Z7368,Z2917,Z2917⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4887 u12 12) u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1352,Z5710,Z1352,Z1352⟩,⟨Z2223,Z6818,Z2223,Z2223⟩,⟨Z3326,Z7656,Z3326,Z3326⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5101 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1577 u63 63),Z6030,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2412,Z6911,Z2412,Z2412⟩,⟨Z3570,(R Z7824 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3875,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1015,Z5324,Z1015,Z1015⟩,⟨(R u36 Z1830 36),Z6460,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u50 Z2679 50),(R Z7222 u104 104),(R u50 Z2679 50),(R u50 Z2679 50)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4810 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1207,Z5512,Z1207,Z1207⟩,⟨Z2044,Z6731,Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z7459,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,Z4926,Z652,Z652⟩,⟨(R Z1392 u92 92),Z5766,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2244 36),Z6849,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3384,Z7708,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),Z5155,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u28 Z1607 28),Z6112,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2452 u127 127),(R Z6977 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3645,Z7851,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4744 u12 12) u76 76),Z287,Z287⟩,⟨Z1078,Z5374,Z1078,Z1078⟩,⟨(R Z1893 u5 5),Z6528,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R (R u53 (R Z2740 u49 49) 53) u54 54) u61 61),Z7264,(R (R (R u53 (R Z2740 u49 49) 53) u54 54) u61 61),(R (R (R u53 (R Z2740 u49 49) 53) u54 54) u61 61)⟩⟩,⟨⟨Z476,(R (R Z4831 u12 12) u76 76),Z476,Z476⟩,⟨Z1227,(R (R Z5558 u63 63) u127 127),Z1227,Z1227⟩,⟨(R u121 Z2128 121),Z6756,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7582,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4968,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5822 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6865,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3446,(R Z7777 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u82 Z907 82),Z5198,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u1 Z1666 1),Z6168,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7028 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z5239,Z952,Z952⟩,⟨Z1756,Z6264,Z1756,Z1756⟩,⟨Z2642,Z7122,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4771 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5433,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z6652,Z1969,Z1969⟩,⟨(R (R Z2877 u117 117) u127 127),Z7300,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4868 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u121 Z1280 121),Z5615,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z6789,Z2188,Z2188⟩,⟨(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),Z7621,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z5054,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1509 62),Z5980,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2380 126),Z6889,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z7804,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z988 28),(R (R Z5291 u63 63) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1817 u67 67),Z6348,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2662,Z7176,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4794 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5476,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7388 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z628,(R (R Z4901 u12 12) u76 76),Z628,Z628⟩,⟨Z1360,Z5717,Z1360,Z1360⟩,⟨Z2228,Z6825,Z2228,Z2228⟩,⟨Z3341,(R Z7662 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z794,(R (R Z5114 u63 63) u127 127),Z794,Z794⟩,⟨Z1581,Z6044,Z1581,Z1581⟩,⟨(R Z2427 u63 63),Z6924,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3585,Z7829,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z3879,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u53 Z1027 53),Z5333,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u36 Z1834 36),(R Z6476 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2683 36),Z7227,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4815 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5518,Z1212,Z1212⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7469 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,Z4934,Z657,Z657⟩,⟨(R u28 Z1398 28),(R (R Z5773 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2250 36),Z6853,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3390,(R Z7723 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5164 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u28 Z1612 28),Z6124,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2463,Z7007,Z2463,Z2463⟩,Z3653⟩⟩,⟨⟨⟨Z293,(R (R Z4752 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1101 u18 18) u54 54),Z5382,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨Z1908,Z6580,Z1908,Z1908⟩,⟨(R u126 Z2813 126),Z7268,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z486,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),Z486,Z486⟩,⟨Z1232,Z5567,Z1232,Z1232⟩,⟨(R (R Z2157 u46 46) u58 58),Z6760,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7586,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4976,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1459,(R (R Z5837 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2306,(R Z6869 u104 104),Z2306,Z2306⟩,⟨Z3456,Z7781,Z3456,Z3456⟩⟩,⟨⟨(R (R u82 Z914 82) u114 114),Z5206,(R (R u82 Z914 82) u114 114),(R (R u82 Z914 82) u114 114)⟩,⟨(R u65 Z1694 65),Z6188,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z7048 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u67 67),(R (R Z5246 u63 63) u127 127),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6284,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2646,Z7145,Z2646,Z2646⟩⟩,⟨⟨Z334,(R (R Z4776 u12 12) u76 76),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5441,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u104 104),Z6668,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2888,Z7321,Z2888,Z2888⟩⟩,⟨⟨Z599,(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),Z599,Z599⟩,⟨(R u28 Z1300 28),(R (R Z5624 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2207,Z6810,Z2207,Z2207⟩,⟨(R u126 Z3207 126),(R Z7626 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z749 71),Z5066,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1516 62),Z6000,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2388 126),Z6894,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z7810 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z999 82),(R (R Z5306 u63 63) u127 127),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u36 Z1822 36),Z6420,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z7189,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4799 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1187,Z5486,Z1187,Z1187⟩,⟨(R u71 Z2019 71),Z6718,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z7393,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z635,Z4907,Z635,Z635⟩,⟨Z1384,Z5736,Z1384,Z1384⟩,⟨Z2236,Z6832,Z2236,Z2236⟩,⟨Z3355,Z7672,Z3355,Z3355⟩⟩,⟨⟨Z804,Z5140,Z804,Z804⟩,⟨Z1590,Z6068,Z1590,Z1590⟩,⟨Z2432,Z6937,Z2432,Z2432⟩,⟨Z3596,(R Z7836 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4735 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1051,Z5342,Z1051,Z1051⟩,⟨(R u36 Z1838 36),Z6492,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2701,Z7242,Z2701,Z2701⟩⟩,⟨⟨Z440,(R (R Z4819 u12 12) u76 76),Z440,Z440⟩,⟨Z1219,Z5535,Z1219,Z1219⟩,⟨(R u121 Z2112 121),(R Z6743 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7567,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z679,Z4943,Z679,Z679⟩,⟨(R u28 Z1405 28),(R (R Z5788 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 Z2259 36),Z6857,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3422,Z7729,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),Z5176,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z6142,Z1640,Z1640⟩,⟨(R Z2479 u64 64),Z7014,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4757 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1106,(R (R Z5396 u63 63) u127 127),Z1106,Z1106⟩,⟨(R (R Z1922 u69 69) u117 117),Z6596,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u53 Z2826 53),Z7274,(R u53 Z2826 53),(R u53 Z2826 53)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4852 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5580 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z6766,Z2164,Z2164⟩,⟨(R Z3069 u127 127),Z7599,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4981,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1470 u61 61),(R (R Z5851 u63 63) u127 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6875 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3471,(R Z7788 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z919,(R (R Z5221 u63 63) u127 127),Z919,Z919⟩,⟨(R u65 Z1701 65),Z6208,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u50 (R (R Z2584 u18 18) u49 49) 50) u58 58),Z7061,(R (R u50 (R (R Z2584 u18 18) u49 49) 50) u58 58),(R (R u50 (R (R Z2584 u18 18) u49 49) 50) u58 58)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3822,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z5270,Z970,Z970⟩,⟨(R Z1791 u3 3),Z6304,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2652,Z7151,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5459,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R Z6684 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7327 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4881 u12 12) u76 76),Z609,Z609⟩,⟨Z1341,(R (R Z5646 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2219,Z6814,Z2219,Z2219⟩,⟨Z3320,Z7636,Z3320,Z3320⟩⟩,⟨⟨Z774,Z5089,Z774,Z774⟩,⟨Z1553,Z6016,Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6898,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,Z7817,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3866,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1006,Z5314,Z1006,Z1006⟩,⟨(R u36 Z1826 36),Z6440,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2671,Z7216,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4804 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1200,(R (R Z5502 u63 63) u127 127),Z1200,Z1200⟩,⟨(R Z2024 u104 104),Z6724,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2953 121),Z7440,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z647 u69 69),Z4918,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1388 u92 92),(R (R Z5752 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2240,Z6836,Z2240,Z2240⟩,⟨Z3375,Z7701,Z3375,Z3375⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5147 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1603 u127 127),Z6092,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2448 u127 127),Z6960,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3613,(R Z7845 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4740 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5351 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u53 Z1877 53),Z6512,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7259,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4827 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1223,Z5544,Z1223,Z1223⟩,⟨(R u121 Z2121 121),Z6749,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R Z7573 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z685,Z4953,Z685,Z685⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5801 u63 63) u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2280,Z6861,Z2280,Z2280⟩,⟨Z3428,Z7772,Z3428,Z3428⟩⟩,⟨⟨(R u82 Z895 82),Z5190,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6152 u104 104),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2487,Z7018,Z2487,Z2487⟩,Z3689⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4761 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1115 82),(R (R Z5417 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1928,(R Z6612 u104 104),Z1928,Z1928⟩,⟨(R Z2850 u63 63),(R Z7285 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u121 Z1265 121),Z5600,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2173,Z6772,Z2173,Z2173⟩,⟨(R (R Z3092 u58 58) u64 64),Z7605,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5011 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R (R Z5868 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2334,Z6879,Z2334,Z2334⟩,⟨Z3498,Z7792,Z3498,Z3498⟩⟩,⟨⟨(R Z940 u3 3),Z5227,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,⟨Z2619,Z7073,Z2619,Z2619⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z5236,Z945,Z945⟩,⟨(R u50 Z1729 50),Z6248,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2634 u49 49),Z7107,(R Z2634 u49 49),(R Z2634 u49 49)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4768 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5426,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z6636 u104 104),Z1957,Z1957⟩,⟨(R Z2874 u117 117),Z7294,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z535,(R (R Z4865 u12 12) u76 76),Z535,Z535⟩,⟨(R u121 Z1276 121),Z5608,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,Z6785,Z2185,Z2185⟩,⟨(R (R Z3123 u92 92) u128 128),Z7610,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5041 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1499,Z5964,Z1499,Z1499⟩,⟨Z2346,Z6885,Z2346,Z2346⟩,⟨Z3517,Z7800,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z979 28),Z5285,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6332 u104 104),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2659,(R Z7165 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4790 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5471,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6704,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2925 u104 104) u128 128),Z7373,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R Z623 u5 5),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1353,Z5712,Z1353,Z1353⟩,⟨Z2224,Z6821,Z2224,Z2224⟩,⟨Z3328,Z7658,Z3328,Z3328⟩⟩,⟨⟨(R Z784 u12 12),Z5107,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1578 u63 63),Z6032,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2423,(R Z6912 u104 104),Z2423,Z2423⟩,⟨Z3581,(R Z7825 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3876,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z1021 u92 92),(R (R Z5326 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z1831 36),Z6464,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u50 (R u36 Z2680 36) 50),Z7223,(R u50 (R u36 Z2680 36) 50),(R u50 (R u36 Z2680 36) 50)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4811 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1208,Z5513,Z1208,Z1208⟩,⟨(R u36 Z2047 36),Z6732,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2958 121),Z7461,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨Z1393,(R (R Z5767 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2245,Z6850,Z2245,Z2245⟩,⟨Z3385,(R Z7713 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5156 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1608,Z6118,Z1608,Z1608⟩,⟨(R Z2453 u127 127),(R Z6987 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3647,Z7852,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4748 u12 12) u76 76),Z288,Z288⟩,⟨Z1079,Z5375,Z1079,Z1079⟩,⟨Z1898,Z6532,Z1898,Z1898⟩,⟨(R (R (R u53 (R Z2741 u49 49) 53) u54 54) u61 61),Z7265,(R (R (R u53 (R Z2741 u49 49) 53) u54 54) u61 61),(R (R (R u53 (R Z2741 u49 49) 53) u54 54) u61 61)⟩⟩,⟨⟨Z483,(R (R Z4833 u12 12) u76 76),Z483,Z483⟩,⟨Z1228,Z5559,Z1228,Z1228⟩,⟨Z2131,Z6757,Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R Z7583 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4969,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1447,Z5829,Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u100 100),Z6866,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3447,Z7778,Z3447,Z3447⟩⟩,⟨⟨(R u82 Z911 82),Z5199,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u1 Z1672 1),Z6172,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7029 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,Z5242,Z958,Z958⟩,⟨(R (R Z1759 u100 100) u114 114),Z6268,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2643,Z7126,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4773 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5434,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u104 104),(R Z6656 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2878,Z7303,Z2878,Z2878⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4869 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1282,(R (R Z5616 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2189,Z6791,Z2189,Z2189⟩,⟨(R u126 Z3197 126),(R Z7623 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5055 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1510 62),Z5984,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2382 126),Z6890,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3527,Z7806,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5295,Z989,Z989⟩,⟨(R u36 Z1819 36),Z6404,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2663,Z7177,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4796 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,(R (R Z5480 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1997 7),Z6714,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7389 u104 104),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z629,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),Z629,Z629⟩,⟨Z1378,(R (R Z5724 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2230,Z6827,Z2230,Z2230⟩,⟨Z3351,Z7665,Z3351,Z3351⟩⟩,⟨⟨Z798,(R (R Z5126 u63 63) u127 127),Z798,Z798⟩,⟨Z1582,Z6052,Z1582,Z1582⟩,⟨Z2428,Z6925,Z2428,Z2428⟩,⟨Z3586,Z7832,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3881,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u53 Z1032 53),Z5338,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u36 Z1835 36),Z6480,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2686 36),Z7229,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4816 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1213,(R (R Z5520 u63 63) u127 127),Z1213,Z1213⟩,⟨(R u57 Z2086 57),Z6740,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z7480 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,Z4935,Z663,Z663⟩,⟨(R u28 Z1399 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 Z2253 36),Z6854,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3413,(R Z7725 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),Z5170,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,Z6126,Z1614,Z1614⟩,⟨Z2472,Z7010,Z2472,Z2472⟩,Z3658⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4753 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1102 u18 18) u54 54),Z5385,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R Z1919 u69 69),(R Z6584 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2818 126),Z7270,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4849 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1233,Z5569,Z1233,Z1233⟩,⟨(R (R Z2159 u46 46) u58 58),Z6762,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7587,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z705,Z4977,Z705,Z705⟩,⟨Z1461,Z5844,Z1461,Z1461⟩,⟨Z2308,Z6870,Z2308,Z2308⟩,⟨Z3458,Z7783,Z3458,Z3458⟩⟩,⟨⟨(R (R u82 Z915 82) u114 114),(R (R Z5207 u63 63) u127 127),(R (R u82 Z915 82) u114 114),(R (R u82 Z915 82) u114 114)⟩,⟨(R u65 Z1695 65),Z6192,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2556 u114 114) u117 117),Z7055,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u67 67),Z5258,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6288,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2647,Z7146,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4779 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,Z6672,Z1975,Z1975⟩,⟨Z2897,Z7323,Z2897,Z2897⟩⟩,⟨⟨Z602,(R (R Z4876 u12 12) u76 76),Z602,Z602⟩,⟨(R (R Z1313 u18 18) u58 58),Z5630,(R (R Z1313 u18 18) u58 58),(R (R Z1313 u18 18) u58 58)⟩,⟨Z2210,Z6811,Z2210,Z2210⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7627,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5072 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 Z1518 62),Z6004,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2390 126),Z6895,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,Z7812,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1000 82),Z5310,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u36 Z1823 36),Z6424,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u50 Z2667 50),Z7191,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4800 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1193,(R (R Z5487 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u71 Z2021 71),Z6720,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z7415,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z641,Z4910,Z641,Z641⟩,⟨Z1385,Z5744,Z1385,Z1385⟩,⟨Z2237,Z6833,Z2237,Z2237⟩,⟨Z3357,Z7683,Z3357,Z3357⟩⟩,⟨⟨(R Z805 u76 76),Z5141,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1591,Z6076,Z1591,Z1591⟩,⟨Z2434,Z6938,Z2434,Z2434⟩,⟨Z3609,Z7840,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4736 u12 12) u76 76),Z247,Z247⟩,⟨Z1060,Z5344,Z1060,Z1060⟩,⟨(R u36 Z1839 36),Z6500,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2710,Z7247,Z2710,Z2710⟩⟩,⟨⟨Z459,(R (R Z4823 u12 12) u76 76),Z459,Z459⟩,⟨Z1220,Z5537,Z1220,Z1220⟩,⟨(R u121 Z2115 121),Z6746,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7569,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z680,Z4945,Z680,Z680⟩,⟨(R u28 Z1407 28),Z5793,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2269,(R Z6858 u104 104),Z2269,Z2269⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5177 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6144,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7015,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4758 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u82 Z1108 82),(R (R Z5402 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6600,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u53 Z2828 53),(R Z7278 u104 104),(R u53 Z2828 53),(R u53 Z2828 53)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4854 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5585 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z6767,Z2166,Z2166⟩,⟨Z3071,Z7601,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),Z4983,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1472 u61 61),(R (R Z5852 u63 63) u127 127),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6876 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,(R Z7789 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z922,Z5222,Z922,Z922⟩,⟨(R u65 Z1703 65),Z6212,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u50 (R (R Z2585 u18 18) u49 49) 50) u54 54) u58 58),(R Z7063 u104 104),(R (R (R u50 (R (R Z2585 u18 18) u49 49) 50) u54 54) u58 58),(R (R (R u50 (R (R Z2585 u18 18) u49 49) 50) u54 54) u58 58)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3823,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z975 28),Z5275,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1802,Z6308,Z1802,Z1802⟩,⟨Z2655,(R Z7153 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4785 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5462,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z6688 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2905,Z7346,Z2905,Z2905⟩⟩,⟨⟨Z615,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),Z615,Z615⟩,⟨(R u28 Z1346 28),Z5650,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z6815,Z2220,Z2220⟩,⟨Z3322,Z7639,Z3322,Z3322⟩⟩,⟨⟨(R Z779 u12 12),Z5091,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1554,Z6020,Z1554,Z1554⟩,⟨Z2396,Z6899,Z2396,Z2396⟩,⟨Z3551,Z7821,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1008 82),Z5316,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u36 Z1827 36),Z6444,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2672 36),Z7219,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4805 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R (R Z5507 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u36 Z2036 36),Z6725,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2954 121),Z7441,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z649 u69 69),Z4922,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1389 u92 92),Z5753,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2241,Z6837,Z2241,Z2241⟩,⟨Z3376,Z7703,Z3376,Z3376⟩⟩,⟨⟨(R Z810 u76 76),Z5148,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1604 u127 127),Z6100,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2449,Z6963,Z2449,Z2449⟩,⟨Z3620,(R Z7846 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4741 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5371,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u53 Z1879 53),(R Z6516 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u100 100),Z7261,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4828 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1224,Z5549,Z1224,Z1224⟩,⟨(R u121 Z2123 121),Z6751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z7576,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,Z4955,Z689,Z689⟩,⟨(R u28 Z1416 28),(R (R Z5810 u63 63) u127 127),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2289 u100 100),Z6862,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3441,Z7773,Z3441,Z3441⟩⟩,⟨⟨(R u82 Z901 82),(R (R Z5191 u63 63) u127 127),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6154,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2493,Z7019,Z2493,Z2493⟩,Z3691⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4763 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,Z5418,Z1118,Z1118⟩,⟨Z1931,Z6616,Z1931,Z1931⟩,⟨Z2857,(R Z7286 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4859 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u121 Z1268 121),Z5601,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2175,(R Z6774 u104 104),Z2175,Z2175⟩,⟨Z3105,Z7606,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1495 u94 94),(R (R Z5872 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,Z6880,Z2336,Z2336⟩,⟨Z3500,Z7793,Z3500,Z3500⟩⟩,⟨⟨(R Z941 u3 3),Z5230,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u50 Z1720 50),Z6228,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2620,Z7074,Z2620,Z2620⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z5237,Z947,Z947⟩,⟨(R u50 Z1732 50),Z6252,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2637 u49 49),Z7116,(R Z2637 u49 49),(R Z2637 u49 49)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4769 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1960,Z6644,Z1960,Z1960⟩,⟨(R (R Z2875 u117 117) u127 127),Z7298,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z538,(R (R Z4866 u12 12) u76 76),Z538,Z538⟩,⟨(R u121 Z1277 121),Z5609,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,Z6786,Z2186,Z2186⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7613 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z5049,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1504 62),Z5968,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2347,Z6886,Z2347,Z2347⟩,⟨Z3519,Z7801,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5289,Z980,Z980⟩,⟨(R (R Z1815 u67 67) u100 100),Z6340,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2660,Z7167,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4791 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6708,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u128 128),Z7375,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4895 u12 12) u76 76),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1358,Z5715,Z1358,Z1358⟩,⟨Z2225,Z6822,Z2225,Z2225⟩,⟨Z3331,Z7659,Z3331,Z3331⟩⟩,⟨⟨Z787,Z5108,Z787,Z787⟩,⟨(R Z1579 u63 63),Z6036,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),Z6919,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3582,Z7827,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z179,Z3877,Z179,Z179⟩,⟨Z1023,Z5330,Z1023,Z1023⟩,⟨(R u36 Z1832 36),Z6468,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u50 Z2681 50),Z7224,(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,Z5514,Z1209,Z1209⟩,⟨(R u36 Z2048 36),Z6733,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2959 121),(R Z7463 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z654,Z4928,Z654,Z654⟩,⟨(R u28 Z1395 28),Z5771,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2247 36),(R Z6851 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3386,Z7714,Z3386,Z3386⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5157,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1609,Z6120,Z1609,Z1609⟩,⟨Z2454,Z7001,Z2454,Z2454⟩,Z3649⟩⟩,⟨⟨⟨Z289,(R (R Z4749 u12 12) u76 76),Z289,Z289⟩,⟨(R (R Z1098 u18 18) u54 54),Z5380,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨Z1899,Z6572,Z1899,Z1899⟩,⟨(R (R (R u53 (R Z2744 u49 49) 53) u54 54) u61 61),Z7266,(R (R (R u53 (R Z2744 u49 49) 53) u54 54) u61 61),(R (R (R u53 (R Z2744 u49 49) 53) u54 54) u61 61)⟩⟩,⟨⟨Z484,(R (R Z4835 u12 12) u76 76),Z484,Z484⟩,⟨Z1229,Z5564,Z1229,Z1229⟩,⟨Z2136,Z6758,Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z7584,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4971,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1450,(R (R Z5831 u63 63) u127 127),Z1450,Z1450⟩,⟨(R (R Z2294 u76 76) u100 100),Z6867,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3449,Z7779,Z3449,Z3449⟩⟩,⟨⟨(R (R u82 Z912 82) u114 114),Z5200,(R (R u82 Z912 82) u114 114),(R (R u82 Z912 82) u114 114)⟩,⟨(R u65 Z1689 65),Z6176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7032,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3782,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z961,Z5244,Z961,Z961⟩,⟨(R Z1760 u100 100),Z6272,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2644,Z7127,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4774 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5435,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1972 u104 104),Z6660,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2884,Z7304,Z2884,Z2884⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4873 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1288,Z5617,Z1288,Z1288⟩,⟨Z2200,Z6806,Z2200,Z2200⟩,⟨(R u126 Z3198 126),(R Z7624 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5056 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1513 62),Z5988,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2384 126),Z6892,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,(R Z7808 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z990 28),(R (R Z5297 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1820 36),Z6408,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2664,Z7179,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4797 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5483,Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z6715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z7390 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z631,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),Z631,Z631⟩,⟨Z1379,Z5730,Z1379,Z1379⟩,⟨Z2232,Z6828,Z2232,Z2232⟩,⟨Z3352,(R Z7668 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z799,Z5138,Z799,Z799⟩,⟨Z1584,Z6056,Z1584,Z1584⟩,⟨Z2429,Z6928,Z2429,Z2429⟩,⟨Z3589,(R Z7834 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4733 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u53 Z1038 53),(R (R Z5339 u63 63) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u36 Z1836 36),Z6484,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2697,Z7232,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4817 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1215,Z5532,Z1215,Z1215⟩,⟨(R u57 Z2089 57),Z6741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7481 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z666,(R (R Z4936 u63 63) u127 127),Z666,Z666⟩,⟨(R u28 Z1401 28),Z5786,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2254,Z6855,Z2254,Z2254⟩,⟨Z3415,Z7727,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5171 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1617 28),Z6128,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7011 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4754 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u82 Z1103 82),(R (R Z5389 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6588,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2821 u114 114) u117 117),Z7271,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4850 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1235,(R (R Z5571 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6763,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7597,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4978 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,(R (R Z5846 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2310,Z6872,Z2310,Z2310⟩,⟨Z3469,Z7785,Z3469,Z3469⟩⟩,⟨⟨(R (R u82 Z916 82) u114 114),Z5208,(R (R u82 Z916 82) u114 114),(R (R u82 Z916 82) u114 114)⟩,⟨(R u65 Z1698 65),Z6200,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58),Z7059,(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58),(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u67 67),Z5266,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1765,Z6292,Z1765,Z1765⟩,⟨Z2649,(R Z7147 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4781 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u104 104),(R Z6676 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7324,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4878 u12 12) u76 76),Z605,Z605⟩,⟨(R u82 Z1322 82),(R (R Z5631 u63 63) u127 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2216,Z6812,Z2216,Z2216⟩,⟨Z3318,Z7628,Z3318,Z3318⟩⟩,⟨⟨Z754,(R (R Z5087 u63 63) u127 127),Z754,Z754⟩,⟨(R u62 Z1519 62),Z6008,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2391 126),(R Z6896 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,Z7813,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3861,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1002,(R (R Z5311 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u36 Z1824 36),Z6428,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u50 Z2668 50),Z7199,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨Z387,(R (R Z4802 u12 12) u76 76),Z387,Z387⟩,⟨Z1195,(R (R Z5493 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u71 Z2022 71),Z6722,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),(R Z7418 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z644,Z4913,Z644,Z644⟩,⟨Z1386,(R (R Z5746 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2238,(R Z6834 u104 104),Z2238,Z2238⟩,⟨Z3372,Z7685,Z3372,Z3372⟩⟩,⟨⟨(R Z806 u76 76),Z5145,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1601 u127 127),Z6080,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2438,Z6939,Z2438,Z2438⟩,⟨Z3610,(R Z7843 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z259,(R (R Z4737 u12 12) u76 76),Z259,Z259⟩,⟨(R Z1070 u69 69),Z5349,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1871,Z6504,Z1871,Z1871⟩,⟨(R (R Z2713 u100 100) u114 114),Z7257,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4824 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1221,Z5539,Z1221,Z1221⟩,⟨(R u121 Z2117 121),Z6747,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7570,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z682,Z4950,Z682,Z682⟩,⟨(R u28 Z1409 28),(R (R Z5795 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2271,Z6859,Z2271,Z2271⟩,⟨Z3425,Z7770,Z3425,Z3425⟩⟩,⟨⟨(R u82 Z891 82),Z5185,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6148,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2481,Z7016,Z2481,Z2481⟩,Z3675⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4759 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1109 82),(R (R Z5411 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1924,Z6604,Z1924,Z1924⟩,⟨(R u53 Z2829 53),(R Z7283 u104 104),(R u53 Z2829 53),(R u53 Z2829 53)⟩⟩,⟨⟨Z493,(R (R Z4856 u12 12) u76 76),Z493,Z493⟩,⟨(R u57 Z1250 57),(R (R Z5586 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2169,Z6768,Z2169,Z2169⟩,⟨(R u28 Z3080 28),Z7602,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4990 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z5866,Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6877 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3473,(R Z7790 u104 104),Z3473,Z3473⟩⟩,⟨⟨Z926,Z5224,Z926,Z926⟩,⟨(R u65 Z1704 65),(R Z6216 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u50 (R Z2586 u18 18) 50) u54 54) u58 58),Z7064,(R (R (R u50 (R Z2586 u18 18) 50) u54 54) u58 58),(R (R (R u50 (R Z2586 u18 18) 50) u54 54) u58 58)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z976,(R (R Z5276 u63 63) u127 127),Z976,Z976⟩,⟨Z1805,Z6316,Z1805,Z1805⟩,⟨Z2656,Z7154,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4786 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5463 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6694,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,Z7350,Z2908,Z2908⟩⟩,⟨⟨Z618,(R (R Z4884 u12 12) u76 76),Z618,Z618⟩,⟨(R u28 Z1347 28),(R (R Z5651 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2221,Z6816,Z2221,Z2221⟩,⟨Z3323,Z7652,Z3323,Z3323⟩⟩,⟨⟨(R Z780 u12 12),Z5093,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1555,Z6024,Z1555,Z1555⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,⟨Z3566,Z7822,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3873,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1009 82),Z5317,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u36 Z1828 36),Z6448,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u50 Z2677 50),Z7220,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4806 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R (R Z5508 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u36 Z2041 36),(R Z6726 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2955 121),Z7453,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4923,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1390 u92 92),Z5754,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,Z6838,Z2242,Z2242⟩,⟨Z3378,Z7705,Z3378,Z3378⟩⟩,⟨⟨Z811,Z5149,Z811,Z811⟩,⟨(R Z1605 u127 127),Z6104,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2450 u127 127),(R Z6966 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3642,(R Z7847 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4742 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5372 u63 63) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u53 Z1885 53),Z6520,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7262,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z472,(R (R Z4829 u12 12) u76 76),Z472,Z472⟩,⟨Z1225,(R (R Z5550 u63 63) u127 127),Z1225,Z1225⟩,⟨(R u121 Z2125 121),Z6752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z7580,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z691,(R (R Z4965 u63 63) u127 127),Z691,Z691⟩,⟨(R u28 (R Z1417 u12 12) 28),(R (R Z5815 u63 63) u127 127),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6863,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3443,Z7774,Z3443,Z3443⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z5192 u63 63) u127 127),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1659,Z6156,Z1659,Z1659⟩,⟨(R (R Z2501 u104 104) u128 128),Z7023,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4765 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1121 82),Z5420,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1937,Z6620,Z1937,Z1937⟩,⟨Z2858,Z7288,Z2858,Z2858⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4860 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u121 Z1270 121),Z5605,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z6775,Z2177,Z2177⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7607 u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5028 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1496 u94 94),Z5956,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨Z3501,Z7796,Z3501,Z3501⟩⟩,⟨⟨(R Z942 u3 3),Z5232,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u36 Z1723 36),Z6232,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2623,Z7075,Z2623,Z2623⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z5238,Z950,Z950⟩,⟨Z1743,Z6260,Z1743,Z1743⟩,⟨Z2640,Z7120,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4770 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5432,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,Z6648,Z1968,Z1968⟩,⟨(R Z2876 u127 127),Z7299,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u121 Z1279 121),Z5614,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,(R Z6788 u104 104),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7614,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5050 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1507 62),Z5972,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2377 126),Z6888,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,Z7802,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z987 28),Z5290,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6344,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2661,Z7175,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4792 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5473,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7379,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z626,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),Z626,Z626⟩,⟨Z1359,(R (R Z5716 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2226,(R Z6824 u104 104),Z2226,Z2226⟩,⟨Z3335,Z7660,Z3335,Z3335⟩⟩,⟨⟨Z788,Z5112,Z788,Z788⟩,⟨Z1580,Z6040,Z1580,Z1580⟩,⟨(R Z2426 u63 63),Z6923,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3583,Z7828,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3878,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z1025,Z5331,Z1025,Z1025⟩,⟨(R u36 Z1833 36),Z6472,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u50 (R u36 Z2682 36) 50),Z7226,(R u50 (R u36 Z2682 36) 50),(R u50 (R u36 Z2682 36) 50)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4813 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z5516,Z1210,Z1210⟩,⟨Z2054,Z6736,Z2054,Z2054⟩,⟨(R u121 Z2960 121),Z7466,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z655,Z4929,Z655,Z655⟩,⟨(R u28 Z1396 28),Z5772,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2248,Z6852,Z2248,Z2248⟩,⟨Z3388,Z7717,Z3388,Z3388⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5162,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u28 Z1611 28),Z6122,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2459,Z7006,Z2459,Z2459⟩,Z3651⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),Z291,Z291⟩,⟨(R Z1100 u54 54),(R (R Z5381 u63 63) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1902,Z6576,Z1902,Z1902⟩,⟨(R u126 Z2812 126),(R Z7267 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z485,(R (R Z4836 u12 12) u76 76),Z485,Z485⟩,⟨Z1231,(R (R Z5565 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2145,(R Z6759 u104 104),Z2145,Z2145⟩,⟨(R u121 Z3047 121),Z7585,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4972,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1455,(R (R Z5836 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2295,Z6868,Z2295,Z2295⟩,⟨Z3452,Z7780,Z3452,Z3452⟩⟩,⟨⟨(R (R u82 Z913 82) u114 114),Z5205,(R (R u82 Z913 82) u114 114),(R (R u82 Z913 82) u114 114)⟩,⟨(R u65 Z1692 65),Z6184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u67 67),Z5245,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6276 u104 104),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2645,Z7144,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4775 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1145 7),Z5438,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1973 u104 104),Z6664,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2885,Z7305,Z2885,Z2885⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4874 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u28 Z1291 28),Z5620,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2206,Z6807,Z2206,Z2206⟩,⟨(R u126 Z3204 126),(R Z7625 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z748 71),Z5059,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1515 62),Z5996,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),Z6893,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3534,(R Z7809 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3854,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z997 82),Z5304,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u36 Z1821 36),Z6416,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,Z7185,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1186,Z5485,Z1186,Z1186⟩,⟨(R u71 Z2018 71),Z6716,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),(R Z7391 u104 104),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61)⟩⟩,⟨⟨Z632,Z4904,Z632,Z632⟩,⟨Z1381,(R (R Z5731 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2233,Z6831,Z2233,Z2233⟩,⟨Z3353,Z7671,Z3353,Z3353⟩⟩,⟨⟨Z800,Z5139,Z800,Z800⟩,⟨Z1585,Z6060,Z1585,Z1585⟩,⟨Z2431,Z6933,Z2431,Z2431⟩,⟨Z3594,(R Z7835 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),(R (R Z4734 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R Z1044 u5 5),Z5341,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u36 Z1837 36),Z6488,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2699,Z7241,Z2699,Z2699⟩⟩,⟨⟨Z436,(R (R Z4818 u12 12) u76 76),Z436,Z436⟩,⟨Z1217,Z5534,Z1217,Z1217⟩,⟨(R u57 Z2095 57),Z6742,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2964 121),Z7484,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4942,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1403 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2256 36),Z6856,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3417,Z7728,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z853 65),Z5175,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1623 28),Z6136,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7012,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3668⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4755 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1105,Z5394,Z1105,Z1105⟩,⟨(R (R Z1921 u69 69) u117 117),Z6592,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2825,(R Z7273 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4851 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u57 Z1239 57),Z5578,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6764,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7598,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4980,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1469 u61 61),Z5850,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2313,(R Z6874 u104 104),Z2313,Z2313⟩,⟨Z3470,(R Z7787 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z917,Z5209,Z917,Z917⟩,⟨(R u65 Z1700 65),Z6204,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u50 (R (R Z2582 u18 18) u49 49) 50) u54 54) u58 58),Z7060,(R (R (R u50 (R (R Z2582 u18 18) u49 49) 50) u54 54) u58 58),(R (R (R u50 (R (R Z2582 u18 18) u49 49) 50) u54 54) u58 58)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u67 67),Z5268,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u36 Z1773 36),Z6300,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2651,Z7148,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4782 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5456,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z6680 u104 104),Z1977,Z1977⟩,⟨(R (R Z2900 u54 54) u64 64),Z7326,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4880 u12 12) u76 76),Z606,Z606⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5637 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2217,(R Z6813 u104 104),Z2217,Z2217⟩,⟨Z3319,Z7632,Z3319,Z3319⟩⟩,⟨⟨Z758,Z5088,Z758,Z758⟩,⟨(R u62 Z1520 62),(R Z6012 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),Z6897,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,Z7814,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R (R Z5312 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u36 Z1825 36),(R Z6432 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u50 (R u36 Z2669 36) 50),Z7215,(R u50 (R u36 Z2669 36) 50),(R u50 (R u36 Z2669 36) 50)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4803 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z5500,Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6723,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z7437,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z646 u69 69),Z4914,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1387,Z5750,Z1387,Z1387⟩,⟨Z2239,Z6835,Z2239,Z2239⟩,⟨Z3373,Z7697,Z3373,Z3373⟩⟩,⟨⟨(R Z807 u76 76),Z5146,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1602 u127 127),(R Z6084 u104 104),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2440,Z6942,Z2440,Z2440⟩,⟨Z3611,(R Z7844 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4738 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1072 u69 69) u117 117),Z5350,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1876,Z6508,Z1876,Z1876⟩,⟨(R (R Z2715 u100 100) u114 114),Z7258,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,Z5540,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7572,Z3018,Z3018⟩⟩,⟨⟨Z683,Z4952,Z683,Z683⟩,⟨(R u28 Z1412 28),Z5800,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2274,Z6860,Z2274,Z2274⟩,⟨Z3427,(R Z7771 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u82 Z892 82),(R (R Z5186 u63 63) u127 127),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z6150 u104 104),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2484,(R Z7017 u104 104),Z2484,Z2484⟩,Z3677⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4760 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u82 Z1114 82),(R (R Z5416 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1925,Z6608,Z1925,Z1925⟩,⟨(R u53 Z2837 53),(R Z7284 u104 104),(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4857 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u57 Z1251 57),Z5598,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2171,Z6770,Z2171,Z2171⟩,⟨(R u28 Z3091 28),Z7604,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z719 7),Z5010,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R (R Z5867 u63 63) u127 127),Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),Z6878,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3475,Z7791,Z3475,Z3475⟩⟩,⟨⟨(R Z938 u3 3),Z5225,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1706,Z6220,Z1706,Z1706⟩,⟨Z2613,Z7069,Z2613,Z2613⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,Z5277,Z977,Z977⟩,⟨Z1808,Z6324,Z1808,Z1808⟩,⟨Z2657,(R Z7158 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4788 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5464,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6696,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,Z7367,Z2911,Z2911⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4886 u12 12) u76 76),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u28 Z1349 28),(R (R Z5652 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,Z6817,Z2222,Z2222⟩,⟨Z3324,Z7654,Z3324,Z3324⟩⟩,⟨⟨Z782,Z5094,Z782,Z782⟩,⟨Z1574,Z6028,Z1574,Z1574⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,⟨Z3568,(R Z7823 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u82 Z1012 82),Z5319,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u36 Z1829 36),Z6452,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u50 (R u36 Z2678 36) 50),Z7221,(R u50 (R u36 Z2678 36) 50),(R u50 (R u36 Z2678 36) 50)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4808 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,Z5511,Z1206,Z1206⟩,⟨(R u36 Z2042 36),Z6727,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2956 121),Z7457,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z651 u69 69),Z4924,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1391 u92 92),(R (R Z5760 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2243,Z6848,Z2243,Z2243⟩,⟨Z3382,(R Z7707 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),Z5154,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z6974,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3644,(R Z7848 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4743 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1076,Z5373,Z1076,Z1076⟩,⟨(R u53 Z1888 53),Z6524,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),Z7263,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z473,(R (R Z4830 u12 12) u76 76),Z473,Z473⟩,⟨Z1226,Z5552,Z1226,Z1226⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7581,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z693,Z4966,Z693,Z693⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5816 u63 63) u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2291 u76 76),(R Z6864 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3445,Z7775,Z3445,Z3445⟩⟩,⟨⟨(R u82 Z904 82),Z5193,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u1 Z1663 1),Z6162,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R Z7027 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4766 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),Z5422,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6628,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7289,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4861 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u121 Z1271 121),Z5606,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z6777,Z2180,Z2180⟩,⟨(R (R Z3120 u92 92) u128 128),Z7608,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z5034,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u94 94),Z5958,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2344,Z6883,Z2344,Z2344⟩,⟨Z3503,(R Z7798 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z943 u3 3),Z5233,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6236,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2631,Z7078,Z2631,Z2631⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45089 ok45089)
