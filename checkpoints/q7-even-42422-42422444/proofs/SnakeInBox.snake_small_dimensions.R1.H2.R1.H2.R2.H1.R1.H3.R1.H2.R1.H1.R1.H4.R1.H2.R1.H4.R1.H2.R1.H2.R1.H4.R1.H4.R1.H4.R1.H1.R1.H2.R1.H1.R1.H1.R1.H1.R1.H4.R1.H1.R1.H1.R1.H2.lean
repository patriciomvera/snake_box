import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128653330300956) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 8265105220901695832128) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707800064226900869260) (lf 5534689831825006821388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007219)) (node (node (lf 112710479093893) (lf 11543543852) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681343016) (lf 981896877006602316) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038939215151126) (lf 7674737355146901635140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326221)) (node (node (lf 14563844233) (lf 128655746220096) (lf 14563844233) (lf 14563844233)) (node (lf 105015911211163) (lf 1103478675124649996) (lf 105015911211163) (lf 105015911211163)) (lf 8265136760400524181660) (lf 3408201)) (node (node (lf 1843361) (lf 918834384642572342) (lf 1843361) (lf 1843361)) (node (lf 112163408068740) (lf 936845487368699952) (lf 112163408068740) (lf 112163408068740)) (lf 1108013067185963174) (lf 3539313))) (node (node (node (lf 1597587) (lf 1053928081825792028) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 112156897542216) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192783) (lf 6125012663782550487052) (lf 62128917192783) (lf 62128917192783)) (lf 8121147447)) (node (node (lf 1712265) (lf 94566053642284) (lf 1712265) (lf 1712265)) (node (lf 3959873587) (lf 1008922872817385556) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 1044953874765119568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326235)) (node (node (lf 120409073868947) (lf 123158993305676) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893935570990) (lf 1103473178237517846) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 53332690018337) (lf 3391829)) (node (node (lf 15235113123) (lf 1080963973644058678) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1103500669249847366) (lf 48933166964805) (lf 48933166964805)) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 1053959967663112264) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 1044942875756363798) (lf 6107603027) (lf 6107603027)) (lf 208915397509180)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (node (lf 4228309015) (lf 1080987063925211232) (lf 4228309015) (lf 4228309015)) (lf 123709622509781) (lf 3326247)) (node (node (lf 88521223397525) (lf 14362116182) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 1103490771094913056) (lf 106115624206496) (lf 106115624206496)) (lf 1013430876934635680) (lf 3342687)) (node (node (lf 30239724216359) (lf 1080966172667084858) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979607107) (lf 127557845344344) (lf 58829979607107) (lf 58829979607107)) (lf 62129856897071) (lf 12885426183))) (node (node (node (lf 11342520453) (lf 1053934678895558696) (lf 11342520453) (lf 11342520453)) (node (lf 3288719399) (lf 131948912345160) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 1044953871812329508) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293443)) (node (node (lf 10256632915856606773254) (lf 117660227125306) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362526761) (lf 1103492968507588616) (lf 4362526761) (lf 4362526761)) (lf 122610245001371) (lf 3473723)) (node (node (lf 6375596055) (lf 15704342628) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1103486373450989606) (lf 14161633475) (lf 14161633475)) (lf 13134604253569890156580) (lf 3457383)) (node (node (lf 26940786663461) (lf 954868679756546112) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 1044928581165465608) (lf 42336231399437) (lf 42336231399437)) (lf 1085497268139327664) (lf 112155286896647)))) (node (node (node (node (lf 548869) (lf 819740898920677404) (lf 548869) (lf 548869)) (node (lf 792726454291169416) (lf 8634058116775067467840) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465227) (lf 6124985642184786214924) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 253963) (lf 837764093523214380) (lf 253963) (lf 253963)) (node (lf 106114751766697) (lf 112158239916108) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110881991) (lf 7969930296323065118788) (lf 122610110881991) (lf 122610110881991)) (lf 3260687)) (node (node (lf 118757994446996) (lf 14227767368) (lf 118757994446996) (lf 118757994446996)) (node (lf 102816283967642) (lf 936825696159399948) (lf 102816283967642) (lf 102816283967642)) (lf 53332690034719) (lf 3195211)) (node (node (lf 2617548835) (lf 1008906378532159542) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 134705745100848) (lf 56630687899719) (lf 56630687899719)) (lf 1108012517094375590) (lf 3473779))) (node (node (node (lf 872488965) (lf 963856090218020892) (lf 872488965) (lf 872488965)) (node (lf 102266125508770) (lf 963886874261880904) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192777) (lf 7969876222341210996748) (lf 62128917192777) (lf 62128917192777)) (lf 2023655)) (node (node (lf 936845490254872712) (lf 8633995055385167888428) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 3959840787) (lf 981902374564741206) (lf 3959840787) (lf 3959840787)) (lf 9076798001593970114710) (lf 3178785)) (node (node (lf 981886983818403986) (lf 131955086458956) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325111) (lf 1103490770423824406) (lf 12819325111) (lf 12819325111)) (lf 1585320401457315872) (lf 3359063)) (node (node (lf 55528357437477) (lf 7527136375461634375738) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 134703462858822) (lf 48933166964745) (lf 48933166964745)) (lf 1062978719843958954) (lf 3506557))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 119853479051336) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 1044942876024799258) (lf 6107586579) (lf 6107586579)) (lf 16376496348)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 134704670924888) (lf 105015642841255) (lf 105015642841255)) (lf 123159866687700) (lf 3457325)) (node (node (lf 990879889489084564) (lf 14362280022) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953452704) (lf 134705744969760) (lf 12953452704) (lf 12953452704)) (lf 6778806339) (lf 3490145)) (node (node (lf 88859811120682653817520134) (lf 8265096210403906191418) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 127558247997534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503516619794991923246) (lf 13690830855))) (node (node (node (lf 352267) (lf 954855486690852904) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 126451891093576) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 1044953871946547238) (lf 121510330671253) (lf 121510330671253)) (lf 3482023)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 171528109342760) (lf 1103503963624030216) (lf 171528109342760) (lf 171528109342760)) (lf 990912328639266970) (lf 3309887)) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021443) (lf 1103500667102363686) (lf 55531042021443) (lf 55531042021443)) (lf 61029808136231) (lf 3457387)) (node (node (lf 26940786663433) (lf 105559827742784) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 7674728314962298044424) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974947) (lf 774704905868115996)))) (node (node (node (node (lf 286739) (lf 7527136358968959959068) (lf 286739) (lf 286739)) (node (lf 1044931881915957384) (lf 1053947873035321408) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (lf 2007157)) (node (node (lf 647215) (lf 864785694508711980) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 8265105231896812109908) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 1044957172494745668) (lf 122609976631495) (lf 122609976631495)) (lf 3162391)) (node (node (lf 1269787) (lf 819272) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 134705744805900) (lf 4094124061) (lf 4094124061)) (lf 12913148743045081579550) (lf 3440973)) (node (node (lf 11208532131) (lf 100063611781174) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1103490773510832196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15638249640) (lf 3408249))) (node (node (node (lf 1409392645) (lf 94569274638376) (lf 1409392645) (lf 1409392645)) (node (lf 128655344099490) (lf 1035944469373550664) (lf 128655344099490) (lf 128655344099490)) (node (lf 12396716473473078771784) (lf 7969714097152671875092) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16577781943)) (node (node (lf 3422724115) (lf 981879284820557868) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 117655798054998) (lf 12282388627) (lf 12282388627)) (lf 66526426882133) (lf 3293473)) (node (node (lf 18143888236557) (lf 123159530176596) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 134705744887830) (lf 4362592289) (lf 4362592289)) (lf 123710025179297) (lf 3391835)) (node (node (lf 95119098552453) (lf 918836583665827898) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852041) (lf 972891876573773904) (lf 48933703852041) (lf 48933703852041)) (lf 15906726061) (lf 864783491727163403))) (node (node (node (lf 319495) (lf 819747499211669544) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 119854821228616) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1044957170078826528) (lf 14295916691) (lf 14295916691)) (lf 16510599358)) (node (node (lf 117108525670547) (lf 126456051843126) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 1103466580228128776) (lf 135802505322663) (lf 135802505322663)) (lf 12765696389844703002650) (lf 3244337)) (node (node (lf 2214846491) (lf 128657491050586) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1103489671851704356) (lf 5033746499) (lf 5033746499)) (lf 15504007363) (lf 3391845)) (node (node (lf 127004935774371) (lf 8634058113476532584506) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314768067) (lf 1044912088490803208) (lf 129207314768067) (lf 129207314768067)) (lf 202317723713584) (lf 819211))) (node (node (node (lf 9887652997285959254020) (lf 102266124582956) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449600047) (lf 7896161338824648720460) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 1044942877098541098) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529)) (node (node (lf 118209782145171) (lf 12885491776) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064422427) (lf 1103463281961631756) (lf 33539064422427) (lf 33539064422427)) (lf 14832853197) (lf 3547567)) (node (node (lf 1297089473536073758) (lf 16107110512) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 55530236715013) (lf 134701315375142) (lf 55530236715013) (lf 55530236715013)) (lf 128108608643271) (lf 3285391)) (node (node (lf 2751766537) (lf 7822338327135587500096) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 7969885227341442498568) (lf 130306155323595) (lf 130306155323595)) (lf 1007699) (lf 10469572636)))) (node (node (node (node (lf 1204357) (lf 981870486714122268) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 954875276826345544) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 7969660049559096819724) (lf 7449731143) (lf 7449731143)) (lf 2007253)) (node (node (lf 1450125) (lf 1008900880974020652) (lf 1450125) (lf 1450125)) (node (lf 16174686377) (lf 963886876543598676) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 1044949476047454278) (lf 122609976533143) (lf 122609976533143)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 983112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1103496267847827476) (lf 1564735) (lf 1564735)) (lf 14967070935) (lf 3211601)) (node (node (lf 11476983971) (lf 954863184614424630) (lf 11476983971) (lf 11476983971)) (node (lf 126458200121538) (lf 134705745264708) (lf 126458200121538) (lf 126458200121538)) (lf 13355992209000575549514) (lf 3506553))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 981902372551442504) (lf 33538124898341) (lf 33538124898341)) (node (lf 16175079633) (lf 7231862349700968775702) (lf 16175079633) (lf 16175079633)) (lf 1007707)) (node (node (lf 12013707411) (lf 1035922480349102124) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1053962167626055770) (lf 1499191) (lf 1499191)) (lf 53332287332425) (lf 3211559)) (node (node (lf 33537319477261) (lf 131955623329876) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221944865) (lf 1103490770692259866) (lf 35738221944865) (lf 35738221944865)) (lf 1013431976714764496) (lf 3539291)) (node (node (lf 92370051022980) (lf 1008908577555415098) (lf 92370051022980) (lf 92370051022980)) (node (lf 1663051) (lf 127557308473424) (lf 1663051) (lf 1663051)) (lf 1080994218401956012) (lf 12214255623))) (node (node (node (lf 1188989884648439812) (lf 918826688061177896) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062946280693907596) (lf 1080987063388209224) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 1044928583044513828) (lf 14698569923) (lf 14698569923)) (lf 3187075)) (node (node (lf 117108525670533) (lf 105565599039546) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161190) (lf 1103475376321282056) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122610379350171) (lf 3178809)) (node (node (lf 2080595991) (lf 128657893703776) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 134705745002532) (lf 15235326147) (lf 15235326147)) (lf 1053968771877191842) (lf 3539301)) (node (node (lf 126455112851618) (lf 102262635266106) (lf 126455112851618) (lf 126455112851618)) (node (lf 128657491845314) (lf 1044923083607244808) (lf 128657491845314) (lf 128657491845314)) (lf 132506990739664) (lf 16107044875))) (node (node (node (lf 11611119757) (lf 116559775957036) (lf 11611119757) (lf 11611119757)) (node (lf 35737416605737) (lf 954875279242330188) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 1044949474571059248) (lf 52232775720983) (lf 52232775720983)) (lf 3326217)) (node (node (lf 10805764233) (lf 119859653066816) (lf 10805764233) (lf 10805764233)) (node (lf 94905178124558541550665754) (lf 1103469879031496716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15101304989) (lf 3227975)) (node (node (lf 12953329821) (lf 8633913996089433210934) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289283) (lf 1103500667370799146) (lf 117111747289283) (lf 117111747289283)) (lf 128108608413863) (lf 3441009)) (node (node (lf 128104447402149) (lf 7896161332227578953792) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 1044949471886704648) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586) (lf 119857237147676))))) (node (node (node (node (node (lf 90117) (lf 131951865233436) (lf 90117) (lf 90117)) (node (lf 128104984289445) (lf 963875880085143616) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132620) (lf 5682263784414951669772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023651)) (node (node (lf 112711552835717) (lf 126455380754476) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126824) (lf 1008918473428697164) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511405016791359471638) (lf 7969885260326791331908) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162383)) (node (node (lf 14563942537) (lf 131954281152576) (lf 14563942537) (lf 14563942537)) (node (lf 102816351084699) (lf 792710508485935116) (lf 102816351084699) (lf 102816351084699)) (lf 1826911) (lf 3457353)) (node (node (lf 15101075617) (lf 954863182198407222) (lf 15101075617) (lf 15101075617)) (node (lf 116561454579844) (lf 1103496269726875696) (lf 116561454579844) (lf 116561454579844)) (lf 1044962122311188646) (lf 3359091))) (node (node (node (lf 1597603) (lf 1080949679992668188) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 1035940071326974024) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750395977) (lf 7969687071156861091852) (lf 53331750395977) (lf 53331750395977)) (lf 7986798679)) (node (node (lf 1450145) (lf 7822338316140471222316) (lf 1450145) (lf 1450145)) (node (lf 3691405347) (lf 116556286427220) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 1044957173300052048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473693)) (node (node (lf 102265051635858) (lf 13691027532) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115691405495) (lf 1103478675795738646) (lf 106115691405495) (lf 106115691405495)) (lf 53332689952801) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 1035927977907241014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 972886379418288198) (lf 40136939708425) (lf 40136939708425)) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 13221601413) (lf 119858042454056) (lf 13221601413) (lf 13221601413)) (node (lf 11068316686594672508964) (lf 1080981565829988424) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6107619411) (lf 1044953870872805398) (lf 6107619411) (lf 6107619411)) (lf 2007277)) (node (node (lf 12013756563) (lf 12214403126) (lf 12013756563) (lf 12013756563)) (node (lf 7986470967) (lf 126451891093604) (lf 7986470967) (lf 7986470967)) (lf 14564384981) (lf 3162411)) (node (node (lf 88521223397517) (lf 126458199326806) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953567408) (lf 1103496268653133856) (lf 12953567408) (lf 12953567408)) (lf 1859683) (lf 3408225)) (node (node (lf 56628540153895) (lf 102262635036730) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 134704670818392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110620845065368920025317422) (lf 12885426187))) (node (node (node (lf 1384585) (lf 1080956277062434856) (lf 1384585) (lf 1384585)) (node (lf 4228259887) (lf 8053882952) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486509076) (lf 1044931881713664038) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 119859250413626) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705079) (lf 936823497136144392) (lf 8120705079) (lf 8120705079)) (lf 999920078253867210) (lf 3506491)) (node (node (lf 6375858207) (lf 16107044964) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1103489671985922086) (lf 15235375299) (lf 15235375299)) (lf 1603345245796859940) (lf 3359083)) (node (node (lf 2751782949) (lf 963875879145504832) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1044931879700398088) (lf 44535388872717) (lf 44535388872717)) (lf 958563) (lf 92369446043676)))) (node (node (node (node (lf 155659) (lf 837755297430192156) (lf 155659) (lf 155659)) (node (lf 1044931881915957412) (lf 981890279936835648) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465223) (lf 6272559594774731063308) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 385035) (lf 837764096744439852) (lf 385035) (lf 385035)) (node (lf 11879686313) (lf 1035940072535146572) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 1044949475913236548) (lf 122610110881943) (lf 122610110881943)) (lf 3293455)) (node (node (lf 118757323341960) (lf 14362001480) (lf 118757323341960) (lf 118757323341960)) (node (lf 855786745484361882) (lf 1103496267310956556) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332690001999) (lf 3342667)) (node (node (lf 2885984291) (lf 1035927976699035702) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 127555160989744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132506789404841) (lf 3506547))) (node (node (node (lf 1409359877) (lf 1008892086491807772) (lf 1409359877) (lf 1409359877)) (node (lf 128654404575394) (lf 981901273039798344) (lf 128654404575394) (lf 128654404575394)) (node (lf 12396644407632502292552) (lf 1044942875085275148) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2023639)) (node (node (lf 1204243) (lf 918828890037256236) (lf 1204243) (lf 1204243)) (node (lf 11289668611578869858322) (lf 1008923970986836054) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1777753) (lf 3211553)) (node (node (lf 119859250946194) (lf 13691191372) (lf 119859250946194) (lf 119859250946194)) (node (lf 105565935583414) (lf 1103496267982045206) (lf 105565935583414) (lf 105565935583414)) (lf 1585320401457250336) (lf 3408215)) (node (node (lf 55528357404677) (lf 8043645209526441345082) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933703852101) (lf 1103496271471706186) (lf 48933703852101) (lf 48933703852101)) (lf 129207784521898) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 128654135607336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 1035947767908483144) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 1044949473094664218) (lf 14430150867) (lf 14430150867)) (lf 16577716415)) (node (node (lf 1243008891726479364) (lf 119858981978166) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642841239) (lf 1103458883646619656) (lf 105015642841239) (lf 105015642841239)) (lf 1794139) (lf 3522861)) (node (node (lf 990879889489084556) (lf 123159932829786) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 127554087247904) (lf 1597507) (lf 1597507)) (lf 6778806307) (lf 3514795)) (node (node (lf 88859811120685952419553286) (lf 954865383637680186) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 16443572334) (lf 120410282221763) (lf 120410282221763)) (lf 1974385) (lf 13690830859))) (node (node (node (lf 614411) (lf 92367030616104) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1080992560946430024) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1044957170481479718) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3514795)) (node (node (lf 12282159251) (lf 128655343566906) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 134705744773128) (lf 1531963) (lf 1531963)) (lf 999919527894007962) (lf 3350935)) (node (node (lf 53330676293661) (lf 15436021862) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 972868787232243750) (lf 46734412161093) (lf 46734412161093)) (lf 13208400242012121219142) (lf 3506539)) (node (node (lf 2751782921) (lf 1035933474257174592) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 7969876220142187741192) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974931) (lf 100066027552796)))) (node (node (node (node (lf 548883) (lf 864776897073512476) (lf 548883) (lf 548883)) (node (lf 1044931881915941000) (lf 105561170149440) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (lf 991349)) (node (node (lf 9961593105864873558022) (lf 918828887084433452) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 16174686381) (lf 963886875201421396) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 127556503060548) (lf 122609976631447) (lf 122609976631447)) (lf 3211543)) (node (node (lf 50031738724379) (lf 15435874376) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575917) (lf 134699570544652) (lf 4362575917) (lf 4362575917)) (lf 123710025195735) (lf 3457357)) (node (node (lf 11476967587) (lf 918834387595395126) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1103496271069052996) (lf 127008023044291) (lf 127008023044291)) (lf 16108036264) (lf 3424633))) (node (node (node (lf 2483134469) (lf 774711502937882664) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1053958868151468104) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 7674755343157132083220) (lf 132506252353741) (lf 132506252353741)) (lf 16577650871)) (node (node (lf 1812127763) (lf 1008900882584829996) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1035945570093285462) (lf 12550824099) (lf 12550824099)) (lf 53332287348809) (lf 3195173)) (node (node (lf 15944730714125) (lf 14227898452) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 127553416159254) (lf 35738356162593) (lf 35738356162593)) (lf 123710025113761) (lf 3440987)) (node (node (lf 774711505958748292) (lf 954865381221662778) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101460473106039095364) (lf 1103500669920936016) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16175177933) (lf 1080956277062172683))) (node (node (node (lf 581639) (lf 7084387486198430908456) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 123152013983816) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 7231871364596804927524) (lf 14698602707) (lf 14698602707)) (lf 1818814)) (node (node (lf 10537312389) (lf 128655075131446) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 1103469878763061256) (lf 135802505322647) (lf 135802505322647)) (lf 12765696389844702937114) (lf 3260721)) (node (node (lf 2214846487) (lf 14630715482) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 1103490771363348516) (lf 13356277955) (lf 13356277955)) (lf 15504007331) (lf 3424613)) (node (node (lf 127005875314855) (lf 981886981401952314) (lf 127005875314855) (lf 127005875314855)) (node (lf 119860459299010) (lf 1044916486537379848) (lf 119860459299010) (lf 119860459299010)) (lf 202317723467824) (lf 15435874315))) (node (node (node (lf 9887797112474035109892) (lf 105564659515436) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1450033) (lf 8265096220299510841420) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1044943976610185258) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227913)) (node (node (lf 117659959222418) (lf 112163071557696) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576050203) (lf 666609718919331852) (lf 34638576050203) (lf 34638576050203)) (lf 14832853149) (lf 3178821)) (node (node (lf 1319069) (lf 7084387493895012302902) (lf 1319069) (lf 1319069)) (node (lf 55531042086981) (lf 1103489672254357546) (lf 55531042086981) (lf 55531042086981)) (lf 128108608643239) (lf 3309935)) (node (node (lf 3288670217) (lf 8043699256020504772672) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 1044943974328483848) (lf 112713566560397) (lf 112713566560397)) (lf 811091) (lf 112160655638556)))) (node (node (node (node (lf 1335429) (lf 1008892084880998428) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 963882476215304264) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 8191020978444014092300) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 1712269) (lf 94564711465004) (lf 1712269) (lf 1712269)) (node (lf 16174817457) (lf 981901275053113428) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068439) (lf 1044953874094030918) (lf 135804653068439) (lf 135804653068439)) (lf 3326231)) (node (node (lf 102814874558611) (lf 116561923440716) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 972858891627593748) (lf 35738356244535) (lf 35738356244535)) (lf 123160269373654) (lf 3244369)) (node (node (lf 12013854883) (lf 8486466144289054965814) (lf 12013854883) (lf 12013854883)) (node (lf 15436792007) (lf 134703328641092) (lf 15436792007) (lf 15436792007)) (lf 13355992209000575549482) (lf 3187075))) (node (node (node (lf 11074084997) (lf 11274879016) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1008923970718318664) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430988) (lf 1044926383081701398) (lf 131956429430988) (lf 131956429430988)) (lf 1007675)) (node (node (lf 14161191059) (lf 1053936878858616876) (lf 14161191059) (lf 14161191059)) (node (lf 4228309043) (lf 123153356193888) (lf 4228309043) (lf 4228309043)) (lf 66526963769429) (lf 3227943)) (node (node (lf 10478020867438799962132) (lf 14228062292) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362477601) (lf 972862190162477082) (lf 4362477601) (lf 4362477601)) (lf 1013431976714764448) (lf 3162463)) (node (node (lf 94569074278532) (lf 102261292859450) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 134704133947472) (lf 50033081294923) (lf 50033081294923)) (lf 62129856929895) (lf 12214255627))) (node (node (node (lf 9740205152082650513412) (lf 954855485617012776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062944631225090188) (lf 123153356161096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 1044931881579446308) (lf 14698569875) (lf 14698569875)) (lf 3195139)) (node (node (lf 954848892909928580) (lf 12482838586) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989974220161174) (lf 1103478674856214536) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 121510733373595) (lf 3359035)) (node (node (lf 4228112411) (lf 131956428636256) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 134701181157412) (lf 13624729795) (lf 13624729795)) (lf 55531981545509) (lf 3359079)) (node (node (lf 126456052383911) (lf 1035930176930496570) (lf 126456052383911) (lf 126456052383911)) (node (lf 1679437) (lf 1044925282630533128) (lf 1679437) (lf 1679437)) (lf 132506990739632) (lf 983047))) (node (node (node (lf 13758603405) (lf 117659287601196) (lf 13758603405) (lf 13758603405)) (node (lf 62125695672361) (lf 8265105227498765598796) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 1044953872617635888) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 14563942551) (lf 123158187999296) (lf 14563942551) (lf 14563942551)) (node (lf 94905178115550791936065562) (lf 1103472078054785036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14832804045) (lf 3260743)) (node (node (lf 15100813469) (lf 864791188845625398) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289221) (lf 134705745051690) (lf 117111747289221) (lf 117111747289221)) (lf 127008828350631) (lf 3457393)) (node (node (lf 97318121824393) (lf 8265096213702441074752) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886822541) (lf 1044953869933281288) (lf 130305886822541) (lf 130305886822541)) (lf 2023669) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 10469965852) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 963875881427320896) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 5903624713299868942348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635)) (node (node (lf 112711552966797) (lf 128654404042796) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678124) (lf 1008918474770874444) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311441748167) (lf 1044943978355015748) (lf 119311441748167) (lf 119311441748167)) (lf 3211535)) (node (node (lf 87970997764232) (lf 12885884992) (lf 87970997764232) (lf 87970997764232)) (node (lf 104466155454634) (lf 1103489670241091596) (lf 104466155454634) (lf 104466155454634)) (lf 53332690034775) (lf 3490121)) (node (node (lf 15101075617) (lf 963870381587365942) (lf 15101075617) (lf 15101075617)) (node (lf 116561924366468) (lf 936845487771353136) (lf 116561924366468) (lf 116561924366468)) (lf 9076843046387410583718) (lf 3391859))) (node (node (node (lf 106663500726404) (lf 85769960620060) (lf 106663500726404) (lf 106663500726404)) (node (lf 129205167038635) (lf 1080976068271767624) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 7674566187574735667212) (lf 62127843418185) (lf 62127843418185)) (lf 7986798647)) (node (node (lf 1712289) (lf 7896125292435443646508) (lf 1712289) (lf 1712289)) (node (lf 3691405331) (lf 1053958869091172436) (lf 3691405331) (lf 3691405331)) (node (lf 9076770979996205891734) (lf 1044957173836922968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490077)) (node (node (lf 119857237680274) (lf 126457528238156) (lf 119857237680274) (lf 119857237680274)) (node (lf 12953575611) (lf 1103486372377247766) (lf 12953575611) (lf 12953575611)) (lf 53332287299617) (lf 3473749)) (node (node (lf 1351717) (lf 1080963974181027894) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 134705745281094) (lf 48933703852103) (lf 48933703852103)) (lf 129758144512170) (lf 3441021))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (node (lf 11068316686594672508940) (lf 117655797940296) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839151123) (lf 7969714100451206758426) (lf 5839151123) (lf 5839151123)) (lf 2007261)) (node (node (lf 14161240211) (lf 112162400469046) (lf 14161240211) (lf 14161240211)) (node (lf 3691307031) (lf 128650914381924) (lf 3691307031) (lf 3691307031)) (lf 15101272279) (lf 3195179)) (node (node (lf 86322065875085) (lf 128657222615126) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567392) (lf 1103500666699710496) (lf 12953567392) (lf 12953567392)) (lf 6913040483) (lf 3440993)) (node (node (lf 88858040197222780681601030) (lf 918836586618650682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 118755511091288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503521126143666798638) (lf 589831))) (node (node (node (lf 106507) (lf 7822338313941447966760) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1053968763756265544) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1044939578295173158) (lf 117112149942421) (lf 117112149942421)) (lf 3350935)) (node (node (lf 10256777044238822162438) (lf 123157785346106) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120623145) (lf 1103496267042521096) (lf 8120623145) (lf 8120623145)) (lf 999920078253867162) (lf 3522875)) (node (node (lf 1318945) (lf 983140) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1103490771497566246) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3391851)) (node (node (lf 22542605918217) (lf 981890277923422272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 1044939576281907208) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 958547) (lf 94568469331996)))) (node (node (node (node (lf 286731) (lf 837755299309240348) (lf 286731) (lf 286731)) (node (lf 8560081976655523119240) (lf 1008911876358930496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6376005711) (lf 6493920523659648335884) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 385055) (lf 864785691287486508) (lf 385055) (lf 385055)) (node (lf 132503030833321) (lf 1053954471044661324) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 1044953873959813188) (lf 135804250415303) (lf 135804250415303)) (lf 3326223)) (node (node (lf 118757994446984) (lf 14630469704) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362575931) (lf 1103500665357533196) (lf 4362575931) (lf 4362575931)) (lf 53332690001951) (lf 3375437)) (node (node (lf 3422855203) (lf 1053942375476953142) (lf 3422855203) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 134701986463792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16108036326) (lf 3252619))) (node (node (node (lf 2483101701) (lf 85769960849436) (lf 2483101701) (lf 2483101701)) (node (lf 128655344107691) (lf 1008922871206674504) (lf 128655344107691) (lf 128655344107691)) (node (lf 12396716465226540220488) (lf 1044949472155140108) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2023607)) (node (node (lf 1543675923) (lf 954857687056285740) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 8855446079352376918102) (lf 12550856883) (lf 12550856883)) (lf 53332287348821) (lf 3244321)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1103500666028621846) (lf 1581121) (lf 1581121)) (lf 1585320401054597152) (lf 3424599)) (node (node (lf 10773096719422698307588) (lf 864793389747929146) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120437257) (lf 972888578441543754) (lf 44535120437257) (lf 44535120437257)) (lf 16175177963) (lf 3383707))) (node (node (node (lf 73735) (lf 131952670539816) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 1053962166686400584) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 1044949473497317408) (lf 14698586323) (lf 14698586323)) (lf 2015454)) (node (node (lf 10537312403) (lf 123157516910646) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 1103463281693196296) (lf 100617327796375) (lf 100617327796375)) (lf 52232909840411) (lf 3178801)) (node (node (lf 990878240020267148) (lf 14630551642) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 1103473179177041956) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3539297)) (node (node (lf 88859811120685952352403462) (lf 963872582892437562) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 15570264174) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849) (lf 14630469643))) (node (node (node (lf 1155085) (lf 1080956277599633448) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 128650914381896) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 7305703380186586021930) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3383707)) (node (node (lf 14429642899) (lf 131953878499386) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399003) (lf 134699302109192) (lf 34638710399003) (lf 34638710399003)) (lf 15101305051) (lf 3408193)) (node (node (lf 1297071879269629980) (lf 131957099724906) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 55530505183301) (lf 134705745018918) (lf 55530505183301) (lf 55530505183301)) (lf 13208400242012121219110) (lf 3162479)) (node (node (lf 3288670245) (lf 1053947873035092032) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1044942874816839688) (lf 114912724082885) (lf 114912724082885)) (lf 974899) (lf 102265050841116)))) (node (node (node (node (lf 548899) (lf 918820090991411228) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 8634112159970596012096) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (lf 958565)) (node (node (lf 1155209) (lf 954857684640268332) (lf 1155209) (lf 1155209)) (node (lf 12953460905) (lf 8634040113371674230868) (lf 12953460905) (lf 12953460905)) (node (lf 118211661586583) (lf 1044946177512521798) (lf 118211661586583) (lf 118211661586583)) (lf 3227927)) (node (node (lf 50031738740763) (lf 15704342600) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575901) (lf 1103489670777962516) (lf 4362575901) (lf 4362575901)) (lf 15101321435) (lf 3490125)) (node (node (lf 12013838499) (lf 7896161326730020814902) (lf 12013838499) (lf 12013838499)) (node (lf 14362927298) (lf 1103500669115629636) (lf 14362927298) (lf 14362927298)) (lf 1925227) (lf 3449251))) (node (node (node (lf 4630618117) (lf 100066832859176) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1080980466318344264) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 1044949472692011028) (lf 15101206733) (lf 15101206733)) (lf 1693419988264583256)) (node (node (lf 10134659219) (lf 1035922479141126188) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1080981566367072342) (lf 12550824083) (lf 12550824083)) (lf 66526963769431) (lf 3309861)) (node (node (lf 33537051025429) (lf 126458065109076) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362575921) (lf 1103469879971020826) (lf 4362575921) (lf 4362575921)) (lf 123709890961617) (lf 3473755)) (node (node (lf 94569275629730) (lf 963872580610621498) (lf 94569275629730) (lf 94569275629730)) (node (lf 12101460469257547055112) (lf 972891876976427088) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16175177901) (lf 11543085067))) (node (node (node (lf 1122313) (lf 837761897721184296) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 1035951066443415624) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1044926384021225508) (lf 14430134467) (lf 14430134467)) (lf 16510599358)) (node (node (lf 14295474325) (lf 131953610063926) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 1103472077786349576) (lf 135801968320663) (lf 135801968320663)) (lf 12765696388194831515674) (lf 3309873)) (node (node (lf 4228128799) (lf 15033204832) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1103496268921569316) (lf 13624713411) (lf 13624713411)) (lf 15772442819) (lf 3457381)) (node (node (lf 127005875298467) (lf 1008908577824047162) (lf 127005875298467) (lf 127005875298467)) (node (lf 128656552321218) (lf 1044917586049024008) (lf 128656552321218) (lf 128656552321218)) (lf 132507057856721) (lf 15704342535))) (node (node (node (lf 9887797121270128132100) (lf 11543314476) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695688749) (lf 8486457149184428113996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 7969876242132420296752) (lf 1761367) (lf 1761367)) (lf 3260681)) (node (node (lf 10805764245) (lf 116561118134336) (lf 10805764245) (lf 10805764245)) (node (lf 32439015923739) (lf 1103464381473275916) (lf 32439015923739) (lf 32439015923739)) (lf 15101305045) (lf 3162439)) (node (node (lf 12953329821) (lf 837769591081353270) (lf 12953329821) (lf 12953329821)) (node (lf 55531042021381) (lf 1103490771766001706) (lf 55531042021381) (lf 55531042021381)) (lf 135805324288199) (lf 3375473)) (node (node (lf 97318121824421) (lf 8265060184905422045248) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849485) (lf 1044946173351772168) (lf 121509793849485) (lf 121509793849485)) (lf 811059) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 85768618442780) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 981896874993221704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1044916486805815308) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 1319049) (lf 1035922479140896812) (lf 1319049) (lf 1319049)) (node (lf 1080969475564863656) (lf 1008922871475208276) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 135804116066455) (lf 127556637278278) (lf 135804116066455) (lf 135804116066455)) (lf 3195163)) (node (node (lf 120407060603027) (lf 117661435084876) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 134705744871444) (lf 34638576148527) (lf 34638576148527)) (lf 1843297) (lf 3342673)) (node (node (lf 15235080355) (lf 963870383869182006) (lf 15235080355) (lf 15235080355)) (node (lf 126458200121538) (lf 936857581996605510) (lf 126458200121538) (lf 126458200121538)) (lf 13355992207350703931434) (lf 3219847))) (node (node (node (lf 13221568645) (lf 112161460944936) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350181) (lf 117654455763016) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1044931880639922198) (lf 1728595) (lf 1728595)) (lf 1007677)) (node (node (lf 10403111059) (lf 1080958476622889004) (lf 10403111059) (lf 10403111059)) (node (lf 3691405335) (lf 1035951067651424352) (lf 3691405335) (lf 3691405335)) (lf 66526426865737) (lf 3260711)) (node (node (lf 10478020867438799962124) (lf 119861129461846) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11806208975238779502624) (lf 792721503199559712) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1013431976714698912) (lf 3277151)) (node (node (lf 94569275629700) (lf 1035930175722291258) (lf 94569275629700) (lf 94569275629700)) (node (lf 58829979623499) (lf 999917872787210328) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929871) (lf 12482723847))) (node (node (node (lf 9740205152082650513412) (lf 1008898681950765096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693858444) (lf 126450683117640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623812) (lf 1044943976207532068) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3252619)) (node (node (lf 1237015) (lf 112162668904506) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1103489669972656136) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122610245066955) (lf 3391803)) (node (node (lf 6375596059) (lf 15033368672) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1103475378334548006) (lf 14161600707) (lf 14161600707)) (lf 1603345245797105732) (lf 3408231)) (node (node (lf 126456052375714) (lf 1053944575440011322) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921925) (lf 1044926382142177288) (lf 44535388921925) (lf 44535388921925)) (lf 132506990543024) (lf 983051))) (node (node (node (lf 13758734477) (lf 119858310889516) (lf 13758734477) (lf 13758734477)) (node (lf 62126769446957) (lf 963882477154910284) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1044942878440718398) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 14563860617) (lf 12885721152) (lf 14563860617) (lf 14563860617)) (node (lf 105015911276715) (lf 1103473177566429196) (lf 105015911276715) (lf 105015911276715)) (lf 14832803997) (lf 3293511)) (node (node (lf 123708011454621) (lf 7896071254737473241142) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561924366530) (lf 1103489672657010736) (lf 116561924366530) (lf 116561924366530)) (lf 135805189808295) (lf 3482023)) (node (node (lf 128104984289447) (lf 954868680830386240) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898132676) (lf 1044957168468213768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007267) (lf 10469802012))))) (node (node (node (node (node (lf 286725) (lf 7084369465202851627036) (lf 286725) (lf 286725)) (node (lf 128104984289417) (lf 8486484164185122619456) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898083468) (lf 6051198665889813790732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023603)) (node (node (lf 918828892453707908) (lf 11543707692) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333678120) (lf 1035940071327170636) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 119311441748119) (lf 1044946177378304068) (lf 119311441748119) (lf 119311441748119)) (lf 3244303)) (node (node (lf 972865490509791368) (lf 13690830920) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104466155454618) (lf 1103490769752735756) (lf 104466155454618) (lf 104466155454618)) (lf 53332690034767) (lf 3162443)) (node (node (lf 1335331) (lf 981884780365283382) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1103500667773452336) (lf 1630279) (lf 1630279)) (lf 1108013067185733798) (lf 3424627))) (node (node (node (lf 1089541) (lf 918820093944234012) (lf 1089541) (lf 1089541)) (node (lf 129205167022243) (lf 112158239719496) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192781) (lf 7969714092754625363980) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 1712305) (lf 918828888695078956) (lf 1712305) (lf 1712305)) (node (lf 3959840803) (lf 1080980466855444564) (lf 3959840803) (lf 3959840803)) (lf 9076798002144061472918) (lf 3522845)) (node (node (lf 119859250954395) (lf 128656551526476) (lf 119859250954395) (lf 119859250954395)) (node (lf 12953575607) (lf 1103489670912180246) (lf 12953575607) (lf 12953575607)) (lf 1585320401457315920) (lf 3490133)) (node (node (lf 55528357404707) (lf 864793387868880954) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453641) (lf 127556637384774) (lf 44535120453641) (lf 44535120453641)) (lf 129758144315562) (lf 3473789))) (node (node (node (lf 13221666949) (lf 11275108392) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672459788) (lf 1008926169741606984) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107586627) (lf 7969876230037792391194) (lf 6107586627) (lf 6107586627)) (lf 1941725)) (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 134700912828448) (lf 34638307581975) (lf 34638307581975)) (lf 15101272277) (lf 3260715)) (node (node (lf 720662262378037388) (lf 131955757547606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624206496) (lf 972865488697360416) (lf 106115624206496) (lf 106115624206496)) (lf 7181475939) (lf 3473761)) (node (node (lf 88859811084653856798556166) (lf 8043735281518988918842) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233316286277107722) (lf 134705745477726) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13503521126143398363182) (lf 589835))) (node (node (node (lf 221195) (lf 918826689671823400) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1080990361923141704) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1044949473899970598) (lf 119311307415701) (lf 119311307415701)) (lf 3416479)) (node (node (lf 10256777044239291965446) (lf 12483067962) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120705065) (lf 1103500665089097736) (lf 8120705065) (lf 8120705065)) (lf 999920078253801626) (lf 3162431)) (node (node (lf 53328528793629) (lf 128658296356966) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530236715075) (lf 1103496269055787046) (lf 55530236715075) (lf 55530236715075)) (lf 65428391780423) (lf 3441003)) (node (node (lf 3288670247) (lf 1008911876090298432) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 7305793433487435923464) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1007735) (lf 774704902646890524)))) (node (node (node (node (lf 548875) (lf 864776895194464284) (lf 548875) (lf 548875)) (node (lf 1044928033423917192) (lf 1008911877701107776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (lf 1108019663920054450)) (node (node (lf 647199) (lf 864785693166534700) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 1080976068808933452) (lf 12953460909) (lf 12953460909)) (node (lf 119311441649815) (lf 972885279034245188) (lf 119311441649815) (lf 119311441649815)) (lf 3195157)) (node (node (lf 118757994430600) (lf 15033172040) (lf 118757994430600) (lf 118757994430600)) (node (lf 4094124077) (lf 972854493581082636) (lf 4094124077) (lf 4094124077)) (lf 12913153249393488019486) (lf 3391821)) (node (node (lf 2886000675) (lf 1080963973643829302) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 127556100513854) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131957033582760) (lf 3375481))) (node (node (node (lf 4630585349) (lf 1053928082765594652) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578930204834) (lf 116554944118856) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12396716473473078771788) (lf 7969687075554907602964) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16577781975)) (node (node (lf 1812111379) (lf 963864886311043116) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1008923972329013334) (lf 12282388643) (lf 12282388643)) (lf 48934106603593) (lf 3277089)) (node (node (lf 18143888236565) (lf 119860995244116) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 972859991139221526) (lf 4362592305) (lf 4362592305)) (lf 123710025179345) (lf 3359067)) (node (node (lf 95119098552483) (lf 864793391090106426) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933166948361) (lf 134705745313866) (lf 48933166948361) (lf 48933166948361)) (lf 15906726093) (lf 10469212171))) (node (node (node (lf 188423) (lf 11275272232) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1080983764853276744) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1044953871543894048) (lf 14295916739) (lf 14295916739)) (lf 2015422)) (node (node (lf 14295408787) (lf 12214632502) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 1103464381204840456) (lf 105015642742935) (lf 105015642742935)) (lf 12765696389844703002698) (lf 3211569)) (node (node (lf 990879889489035404) (lf 126458467762266) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033730115) (lf 1103478676735262756) (lf 5033730115) (lf 5033730115)) (lf 15772475619) (lf 3375461)) (node (node (lf 100616656707747) (lf 981886980059775034) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314784459) (lf 5460866824533992112136) (lf 129207314784459) (lf 129207314784459)) (lf 202317723713616) (lf 15033171979))) (node (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 131949449314376) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 7674728333653995716650) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178761)) (node (node (lf 14429905047) (lf 12483231802) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487963) (lf 666609718516678668) (lf 33539064487963) (lf 33539064487963)) (lf 14832853205) (lf 3522881)) (node (node (lf 1297089471455674396) (lf 15704457322) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 55531042054213) (lf 127554489901094) (lf 55531042054213) (lf 55531042054213)) (lf 13208400238163494748198) (lf 3244399)) (node (node (lf 26940786647049) (lf 105561169920064) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 7674737322161552801800) (lf 121510062301387) (lf 121510062301387)) (lf 1007715) (lf 105563585773596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856087936204828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 1053947873974894656) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (lf 958549)) (node (node (lf 1319053) (lf 981879282807144492) (lf 1319053) (lf 1319053)) (node (lf 132504104607913) (lf 8855401042256591503444) (lf 132504104607913) (lf 132504104607913)) (node (lf 135804653068487) (lf 7969930297422576746566) (lf 135804653068487) (lf 135804653068487)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 16107044936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 1103490770289606676) (lf 4094009373) (lf 4094009373)) (lf 15101321431) (lf 3178833)) (node (node (lf 15235063971) (lf 8265096208204882935862) (lf 15235063971) (lf 15235063971)) (node (lf 15436669122) (lf 972885279906660420) (lf 15436669122) (lf 15436669122)) (lf 61030076604459) (lf 3473785))) (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 116556286296136) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948557) (lf 1044953870738587668) (lf 16174948557) (lf 16174948557)) (lf 1007723)) (node (node (lf 10403094675) (lf 94566053871660) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 1035947769116541018) (lf 837769598262853778) (lf 837769598262853778)) (lf 66526426882121) (lf 3162407)) (node (node (lf 18143888187405) (lf 128657088397396) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575905) (lf 1103489671180615706) (lf 4362575905) (lf 4362575905)) (lf 123709622460577) (lf 3490139)) (node (node (lf 774711505958748292) (lf 981886979388538938) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101460473106039078920) (lf 134705745363024) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15906480301) (lf 94566053412871))) (node (node (node (lf 1188972292462395396) (lf 864783492264230952) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062946280693907620) (lf 1053965465221333064) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 7305676355290286866468) (lf 14430134419) (lf 14430134419)) (lf 3162371)) (node (node (lf 14295408773) (lf 12214796342) (lf 14295408773) (lf 14295408773)) (node (lf 855784546461073558) (lf 1103473177297993736) (lf 855784546461073558) (lf 855784546461073558)) (lf 122610379350219) (lf 3277107)) (node (node (lf 6375612447) (lf 126458870415456) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 1103500666968145956) (lf 14161584323) (lf 14161584323)) (lf 15772442787) (lf 3506533)) (node (node (lf 100066833784994) (lf 1053944574500438074) (lf 100066833784994) (lf 100066833784994)) (node (lf 128657491853515) (lf 1044919785072312328) (lf 128657491853515) (lf 128657491853515)) (lf 132506789224625) (lf 15704342539))) (node (node (node (lf 11610988677) (lf 112161729380396) (lf 11610988677) (lf 11610988677)) (node (lf 62125695688745) (lf 8855392030659290234956) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721031) (lf 1044943977012838448) (lf 52232775721031) (lf 52232775721031)) (lf 3293449)) (node (node (lf 10134659209) (lf 117660629778496) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550665770) (lf 1103466580496564236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15101305037) (lf 3211591)) (node (node (lf 15100813469) (lf 8043618185729653817398) (lf 15100813469) (lf 15100813469)) (node (lf 97926090784102505085681668) (lf 1103496269324222506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805324288167) (lf 3408241)) (node (node (lf 92919941079177) (lf 8486421113790339317824) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 7969930263337716285448) (lf 130306155323589) (lf 130306155323589)) (lf 679987) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 1035913683047874588) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1008918473160097864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434569) (lf 666609718046916620) (lf 62127843434569) (lf 62127843434569)) (lf 8121147479)) (node (node (lf 1450121) (lf 1053936877918814252) (lf 1450121) (lf 1450121)) (node (lf 1466419) (lf 8855446078252865290324) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1044949476315889738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277083)) (node (node (lf 120409073885339) (lf 119860458373196) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 1103472078725873686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332690018385) (lf 3375445)) (node (node (lf 12013887651) (lf 1008906380142968886) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1103496271203270726) (lf 44535120453701) (lf 44535120453701)) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1035945568885194824) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1044939577221431318) (lf 5839167571) (lf 5839167571)) (lf 958525)) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (node (lf 4228309031) (lf 1053965466160939104) (lf 4228309031) (lf 4228309031)) (lf 66526963769417) (lf 3309863)) (node (node (lf 10478020865789331144716) (lf 123159664394326) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691323553) (lf 1103489671583268896) (lf 106115691323553) (lf 106115691323553)) (lf 1013431976446263456) (lf 3318163)) (node (node (lf 1368103) (lf 1053944574500208698) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 134705745428568) (lf 58829979639883) (lf 58829979639883)) (lf 62129856929839) (lf 12482723851))) (node (node (node (lf 1188989886728839174) (lf 92365688209448) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3288719403) (lf 128649974808648) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623764) (lf 1044949473765752868) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260675)) (node (node (lf 47830836371475) (lf 116560715481146) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220062870) (lf 1103490769484300296) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122610245066907) (lf 3440955)) (node (node (lf 4228112407) (lf 15435874404) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1103478676869480486) (lf 15235342531) (lf 15235342531)) (lf 1603345245797105700) (lf 3424615)) (node (node (lf 1384489) (lf 918839882200711232) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 7305676339897124077576) (lf 44535388921869) (lf 44535388921869)) (lf 132506722107568) (lf 1008911876090232839))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446953) (lf 963882478497087564) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 1044953873557159998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 10805747849) (lf 126456722931776) (lf 10805747849) (lf 10805747849)) (node (lf 105015911276699) (lf 792710508083281932) (lf 105015911276699) (lf 105015911276699)) (lf 14832738461) (lf 3342663)) (node (node (lf 1581217) (lf 8043645207327418089526) (lf 1581217) (lf 1581217)) (node (lf 954875284410613892) (lf 1103490772168654896) (lf 954875284410613892) (lf 954875284410613892)) (lf 1108013067185963206) (lf 3506545)) (node (node (lf 128104447402121) (lf 954868682172563520) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 127552476528648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007251) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p31726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df438147558efa1d52330c7ad0cc11d6e3d687628e831eb43ad46eb8dd61d0238ec6eb0e391cfe39f87728d6b1cfc35a42ab8ee20aaa39ec7710e791abe3b886ae8cb71e7432d46b38f3a1aca320c7ab0c811e263d486408f071e9c32045f98f1617e236bc7890bf119863c185f885571b5c15540178cc2005a32fc65f002d196e32d80168caf195c00b4d3b80a234ea6abc0b3009e355a6cdc6391b3511b630c846c88e71864239446f8c3211ba235c61908d511c630c84709b8b0d6c1ca4dc38aaa00926ddc5af0c911b263be86c89b1b008c0dd46e98e7e1ba26acc2c51a891c2e375870a8d7f005c6c686be8f1b008400c83828d2b02dc012468981d6031a0dbc191036d1a1e0288dba81271a240494683809a024c02686830d0e1e6c3c6866f0d2a356402b4dc18132028c0a74dbf8dea19ba331c04d00d6198c6d6469d8d3a1bda6cccd9902e1017e026805e9acb35940494d3b84ce34ea6dec6f70e131e743844dbb857e07326dcc04d1b71359e0498d6701c51be604986830d0e1e6c3c6866f0df236e602c8009071536de26285409b6b0eb42154db3858e35126d8c02900e936b6204804d06a236b26d7c04d1b5b0e9c1c64dab81360972346c68d012536a602680e29b4f19cc38d4da585ea331a6d1c683012506f60de81c68f0b1e8c3c285f89b4301340f2802d00ad367e33986d09adb07a41308d45809a35b439f86bf038a00440038d449adb013433b86991ad935966b281ca9a8f024c6a381709a97005c0498d4b0cb51bfe37586fe9b3b01041278d4d832606ca342c6850125045e0498d4d022d19fe339867e9b37110c28284d0843701a410d46dd8f461b72070c04d02a605b40708d999ad61ab2340c71d0dd61a026cbc579073536560ba81489b27060c2a04d91898a251232cc6590e39363e0b283449b1b1cfc330466b8cd61c9a6c5ccf70a511cc63d187308f271e543c9468b8d16024a390c7a30e41362621985dc9b0f05d40a746db85f219b633686da8d871e6c36146bb8f1a1aea6c2c6ad0ce71e343394d5580a207a46aa4d83809e024c6b380e89b031b341434d7f8f5a1b6a33ec79d0cf935f669a8282998f17e43208cc70f0535ee2af8d438bf2350c3a74d79832e157a3d2c7a50c811b163ce86c49acb359435d4d7782fa0d226b7c0511add19ee0a88131012601cc341879b0cf51ade07c83488ccb08fc14146638dfe196604986650d19016e35b86bf0cb2198c33786fd00b53586343809280b7358402d4d7581260e343438d738f1a1be26b8c6bf0e7e1bf26b7c18f038d358e0278d628cbb013c0f980930d061a1c32c865d0cde1a546b6c057000a0382367c67d0f3a1b3a6b1cd63012535ae3c686949ad30cec69b4d678d2a35963c686869ac71a2467180e08dab198c36a4d6180120e32348c79b0d21357e0278d5d805a34ce02b80931a6619ba34fc7710d3d356e0ba83489ab3077c0eb82b901c11a3e34786b69aaf05640704d558056015a6a9c33b050135463cd86b68d3b1e7434e4d4f832608c237ac79b0de9353634e8d4b8f3a1a126a4c16d0126351e69986a88d2f1a5c3b886bc9a8b038402b86ab8d221a3e3cd866e819705b406586ab0f3a1a3a6a1c7ad0f05350602780e09a7f00dc0d64d3d8cc61afa3b2c7a30ec906f635f80930cc61a2a0dac1b5003606f269dc18f038934e605e812a9a6f0a0469ac0930d9a34ce3cd86829a6306440eb4d2f832207623bdc5d10cd319a43bd4d2d883a0ff2695c183069134a625f842919f1349e0cd819d0c1d1bce27f86f28cd719ac3cc4d258c321922691c0ef05b9348603d840699a7187431a47a1822604ea333c6670f42334a68fc6350c26347668987908cdb19b43cfc79f0c81346e68a85269a33188c1c4847e9a1b19042958d0d0f41345e2948d158e86344e33387a10c8134460ca80249a1f1c84686c7a30e85342e30c844b098613f406a846c8f0f1e1c2fc4d09886e1772391c7950e45341e05283489a0b1cdc3a586e29a071c7c397c7ad0e5d340639787ad0f1d1ca63d6872899ff007c010855899fb13fc03d817b02951bce0bc807b029511262fe8cce86ef11042248377002e1bcc3cd865699f716bc27883cf07f933e631a852719ef1e4c3ca874499eb185c257843f08b933ce192830699e3126424880c699df0d6c1e94ced86b60f62675c6b70f361b32674c51b0c561292673c4990a351b9e3cd86e699cb0e945f94ce38ee21a5a2bac3970ae315c42ba860e99c318542b181978c821d4c3ca87a4832b06540cb860e894318bc1cb84a099bf13dc201473b8f361cea66ec4f7080d336e2db864899b318a42c644a7894e18142504cd586aa335266bc353072d33561f683d299a316dc6684cd38c261902668c5ff199f13fc3244ccd8c720ef4665c4cf199319043978cc78f5a1e7a662c1990451330e3c887518f461d42660c6410d921df43d34cbf8b6e32f627b86489977183430281d305b932e631c83bd09a92ab605d80c502912a7e0628124952f2a5c54f84b115592a5e25a84bb152d32de2278451004932d613e85d2996718ec150831b061a0bda658c19903b932be31c85050886133a653c4b30846329a500ca01096a12dc4f34a0193c612fc5004cad896a12dc4c44a05940a283c25989ee995709f412146358c2618d2654c42508522a12653c3890765) (ReplayFast.packedGroup 6 0x86478dc3bd0b393c6622684e89e2f00a402b4f158a061942789c7830cd2173a788c5b10b5217f43244f0f8f061d542ae477b8ef61e0a786c1a91d613c2e3b1859a9e13151c2af466d8c760c3c3364df98c7637e2783c63b0cd93c16229851909d53c0e0c18efc9e03027c1a446db82261b6a77fc7910c693bf628b853a8efb19fc3be4efb82ea0d1277cc66b08bd39a673487a49def3a3c22e4ef58c2618d43c88ef38ea2344c2f7855e984f04cc6134ef183320762434c6ab1a8121960c881f503b1216e434886506da216a777c0ef089611ac66b84a48cdb08643364eed833e06843074eeb8c1e06841844ee9995e12d428287310e8614a2773c19103f20762772c41506a215a41c84ee38ad20e3a770c0b31acd104e03584130e953b7e28f850e9dbb0c040914edb832608a276cced917c607ac6314ed983ce07cc5ee4e6b88a639aa76bc5470ac13b56310863487bf0f7c1ee8c109c47388c1c54ed38b5616bc1e94ed1814a025c60b4dbf88160e9c6df838e9d9f0e9c1c740718cfe01c2766c5af0b493b2e061812a9acf013c6b34ec980920092763c5510c62183a762c5cd050d3b0e2478ec1817a03ca75fc48907353af6180832a9d770c041144eb986460ab41824eb789fe02140a74eb5830613d474e4eb3814e1502758c5450abd3abe21f84ad08bd35ee2a28d7a9cb313f472c4ead89ea1922755c4f508d53aa622984e49d4f02dc0914ea5889a11aa751c6150f053a862d686489d3f0d6c1cb4e9d8a82029c1a44e9b8aba3a663a987668e1b011c1c043858e1a0fa21bec37d003a0e1274bc27d1d2b10a4749c7830cd2174a748c3f306aa0dfa747c7270f113a36277844d08d93a2e1e78e149d131c843a8855d0be61172743c44d08e13a1614b85da9d07112c2374e818f061d8c2ce4e7f889611b273ec63301de0b6a73dc225061139e630086489cef05f41a24e7589e20f3c2714e7389e639aa386c75b0e1939c63a185269cdf0d942354e6d8c6603bc26184a29cd7047c2724e698e46117a733c2970691399635386409cc703642384e618976117c22e80c906ca053c2038165083a14b272fc44d09c5397632685fb0c91396e2ff86489cb303542364e57895618d272ac2910691394e11285a49a3b347431a4e51844a0c12727c7130e69393614885dc9c9701ac0328e409c9301ac0348e389c8f167431a8e458f261d9a721c2890685390621383e69c7f192c1834e3d82d604f271dc5051b36363e39887431b1e14a271cc5470b3938de2d886489c6b110426a4e3380a21bf46b98d3d1ac200340e341b3803206ca718c4f109d133761eb83d906aa3372717c38d1b7f36fc02e4e1b8922386c26f817b0a3538b61318333063d38ae2a785a29c53098c199868b0dd20c7a713c4f9029d389601783a3071a388e6df80589c43114c2714e1f817a048a70ec5b70809386e26f8a9e9c3318ac3274e178582350270ac45309da144c2714e1381e6122c0874141816e05040914035806a0f8c03a4e118246049c06284e29b97011c6e54e0f88ea143a6e1c5571b8538362ac860e9c1713ec6924e0989fa1922703c62d0c9938161af835d0c1d380e37f838a9c0307ac69d4dff889611aa6fec441099d37ee0c48da10d1e07126fcc2a10db537de31585170ca137d62d785a89be716b42d34df1899604626f7c4fb0c9137b62d98cce9bd702d4079402b8056015a6f4c565072d19b633682f69bcf0d4c1ca42d385a60b2c3074de589320e6a6f1c3531bb505be6c2816e9bc30b146ab4ddf87c601ca6eec4fb08d9376e24c83949bb3038c6ebcce30cbd37561a984890729374e01183809ba30ec402f4dcf88fa03a26e6c3530739372e23383829b9306540dd4dc78ce601726d8c34d071936be315864c9b531bbc3204da3832e15826c6c72f099d35b6175832d06553596339805e9abf0d4c1c04ce586a60e0a655c5b104b10d5e1ac83570c1d281602b86ab1aad1eb631585170c991eae357816c8f5334f433b80568f4f1c543c442df83ce071216bc2d70c0e0b7a3d1c01d1b1906f602881bc888f01446b24377888e0dda331c4110cc5016e029805a8f3b054c6af44a18942128a3cdca0114091e560a98da88f17054c6b64787881636ba3bec0651b611dce1d88ce480af013402b405d809a017202cc04d00b1167631b859c8b3718dc2cd45998c6e1662269c63909a5133e31c84ce8ac318542b041c580a2071203ac06500e90876034821c8233019c08c438d80a60e32038c06500e10f1603583c48717014c1c5439180a60e421c7c053071d072602881c8839b01440e641c780a2071a0e5c051039503a602780e881c7013c07140e5809e0392073c04f01cd0f0e03583c2878f01ac1e3407380ca01ca3b8c42707c9118e30b846288c3185c230445f8c2e117a10fc069043d0f2603583c885ef18ec17b44d58c721352268c63909a10bee31d82fa85f318ec17c445d8c2e11723b6c3131955158e30a85628abb18542ae455f8c2a157a3b4c7950f0d1d7e3ca875e8e5b1e5439647538f2a1d4a387c7a30e1d1d2e3cd8da28caf1e6c32b47078f361db2378c79b0e0d1bbe37886ee8dcb1bc437246cb8de21b2a353c6f10d4d1d263a587488e6f1d2c39b47278e961c9a38ac74b0e291c163a587048d4b1d2c35247638efa1da23b0c77d0ec11c4e3be87128e07)) (q (ReplayFast.packedGroup 6 0x411e17188d2a08b240c46a82e312e1410e27883011fe941065a48bc70a462eda81fc9330fea237c49b903b0c2a151c1888e808beb18dc2a38e8085f716742fa854705f6239a81ec8e706221ff281dc63b0c6e23aa81cc4bb095a252281bc315061a1fb281ac2e7109540ce42582e511a540c625c84bb123140be4758311100140b646182e312313fd632485fb0ca13dfe27c8f7e9ab307ac6ac4f5b86da3d6a76fc40d1dbd3bbe2618eee9857107461547a186221e827edc5b11fe93f560198fda9fa73f4c7ea4f9182ba3e427aec4f11eb93b8e20c8ee29e0713147814e1782be385a751c4f31d451ed627787b49a9b01246a650078812401a039c03100e53ee627f8fb89cd713cc7354ff38ae63fca815c049070140a602081baa04f0f5c1ea844d06aa11c2812c38108d5408e323864d0ca6181418084e4a03b15a402d500d8be61352751c11f09cd392e3238e49823e139430683089983109c29347d9898e14e23e7c60706091f360be8f688f6b047c80647af8c0e33ca3c0ccc10489134e15682d887cf134c3e687b507ce1f2c2d787d10fae185431b8e490a8e1d9c3ad87ae87cf1f343da87c70f021f6426987d106da01ac032842507ce1c443a987150c2a158c2ae823d0bde1e223e6c7c700d601942d885b70fa21f5c3e5836d070a39223d7c7530abe08f43cf478180d601943c044d380d6019426987d90f0316b42d987d70f961f44724876b0e2a40941f444d38f021f5c8118e4b0fa6019c035876b0e6e3a8c3148f730c9e140c26987cd0a2a1f3c3d787cb0b6e1ed4189830f0f860c943df4ea38ec61e043eb86371d461f42725c7810fae01ac2dd901d1ea51e062d787cb0fa240943c047af884e392c2e987150efd1e062d887b500ca01a43c08245062e1ebc18987c30b5e1f2c3e8864700d60fa438887150f261d4c3bf855d0ba617a420e84270f9e05f43ee8e570a811e062d787cb0d961e042e984250f8d40961b687c6a04739243e85021864a193a80fc3271f3140763b287770ba1406e00f801903711be637c8003001e388a80cc3831f820e02717ce2f0391405e30585849da73b4c2d247a98f52072a80ac60d05b9404e0fa8d30a02337ac087405b9c5e016a807c18903c607127c2c18f1f093f7e31584530a32127a7e7c5191d5131161b98ed6984f0c5c4434c239846309c6224fc589ea11b2615c3a71fbd1dce6158bf90ee62fea615cfcf1f8921661b9836f10b101c66158bed005201c27cbc0c51f2d353610182491a99403622684e4a017183c1ab90098aa60092803c34f07ba0f0a802c1990455400e13682bf088d01c60388056a00318ac24f4fff9c0e0caa7fec5af0aaa0f342d14ffb8fc61f940d487fc9ff30b541668d270c1e0d8c0124ff7832207727fac22504ad3fce30185fd0c1207f469381d89fe3019c05981591a953e7e2b48f9e9fdf13fc0a74fed89f611c27f5c44108b93fa63a1852c9a2b34542964fe78996146a7f2c4e1024914d629a86489fc7054c6b34fe185723af2611c137025e308a7efcc85075a32627eec4f1080501ce09b807282df05bc02b4fdb847e01d232cc659085d19ae33586349fb31a6c375850e9faf07a4130874b1ace19bc00280569fab32141d78c9a9fa70e8c1d48c8c9fa32e7c1d68b909f9f0ea41d38ca09f9b063c0de4d6f84ce35ba6fdc1e51bf53bbe3198eee9f972fcc1d08bec9f9316d43244fc78c320e0a7d1c11f1f453f1664c83b119353f0e330878e9b67182430184a497c72f8c5ee467b80ce19ea2c3c26d1b65160e2c386030b053f0627d8e7e9f7f003c1c84fbd8d2235027ddc3cf0b453ee62db8085080d3b860ac8ee09c5f00540038e2e9f6f15142ae4fb5887e3462712c43f08b91a5e1a68e2481d3073434b80e897c707845f14fb389e6047c0a44fb1864a0d1a7d7c4f30c913eb60d28eb09f573d8c7384db98cea1bec1d38db89c5b05547164fa984c206f202dc05b038d3e9e304860d03453e961188fa3855a0c1a7d0c1891f3f09bc0e34dc79b8e1c6a7cec54f0afd3e6e0aa83311a913e66316864e9f2f137c0954f958a3204aa7c9cd2703ad3e4626681189f1f056405980e89f1b11547c5c3630c1d3e261aa804700493e1e2708cee9f0b099c0e64f83818212540794f81830a10d429e4f7f8296389c05b812a9e7313047928efd01ea3ce2682c54f0bda17ac71585a5077208542678d0505ed3df63c187630b311b8e371873709a13dee3b187349ef3337466f4f7782220be27bac7910ea215727b9c6290c993dc622783809edf0dbc7b6c5470ab93dae077863309513da627c853c9ecf18b419386508953114c2718e9f09513d961b6855c9ec712e47b0c36f1d113d7e3bb85d29ebb0f3c2024f5b8a8a15747acc3e51eaf1c543ab4f558f061c4c1f54e9b8a8e3a6c2cc47a78f4e1dc27a9c5bb0a9a16627a8c5b7010a09627a7c7530ef13d360cb8eb09e971d4c2af4f4999a6330c7584f478e521202629c6290c9d30e661c82c518a53d160d485629e8713cc0a54f418a06193279fc5450c2a331a79ec4271a353cee0c181089e73112c28b862b09453cde0c183449e6b0dcc2ae4f3386e617e62fc8f318e4e1172797c4ff08053cb62a2856a9e57153c2d54f298632193a793c63b0f113c9627a84c11cfd3c8e32086a7027d3c861de84ce9e3f110422f4f1d8a8e) (ReplayFast.packedGroup 6 0x18dc62290e321de0c4c12087ef1c7208547254c458ffa23f47258313042a43823e7d0f1110d1dae10a8e388beb04d41dc86370ff23dcc30b85b30b6a1dac18b8c4521de17d4495821521c60c943e74c458ff2185c86f82150f9e0c9487a89648ed716d444385b50ff2200c878424186e61d9c3b587530e2a311412083e8a2170c4c87750cb8c0a19422b5c7970ec215aa09ad0cb0269442630e88d0a20f0a5c1a15105897e2422881c2ad220318c416e4ef78c2e3bda730c07b1cc143fe22990fd8c6603bc25150fb886614f287cc29b069143de21985d88f5f401426941358f5e04d4837c7f9216104d609a906f0c2e43dc3d787f30fca20043fe87ef06e60c4c87550f789e63972837c1350f5e3dcc1dc906f0e23249c442896112ce0dcc037854507d24144388506f8ff243d4874892b20de259287ad0f1062e438c83790aca1e70b8c47e50f190de0b8c43950ef86e6185c3c487a50bea1c543a983e9047631127c5c3611f1543b6171886ea1d7151c31b8f0ea1d30c5c18a8872a0df0dcc2a386370c2e3c3a828c7530ab941263a98c44a08718c42694e998c0a139209ac1350ff21ebc85841358ff21ebc824906f1d321ebc09a87ef20de3a6409a87f920a13a662768e5c826b3a643d78f73026a43a448288fb11fa23cc47f84bb06e6410c66950e98ff23dcc1dc83150c6e185c87590e90976344c171879119a62342874c6370c2e25548748920a1d718dc30b8965125643a63c4878306e61c543aa83e91dae0694036825aa1cf107429c50e585ca20e2871c8f305c6231282cc2e710793a663d78e989feb108c7ad47af864a3fd432884db0f5d3a6610a813520de0ee47b987f920b2433c870905520ba38e43b38e990ea60c547b6837311e5438630b90df20ae40f286fc961211e257a86ec4b1097a2902747ce8f08c5436e21f8e68a1b3108c68a50d786e6389274cc7f30ffa0dcc74c50d5855a3b1a869c35b07a9434631b8d12a19f2594723905712dd41be2798e49823e41ba09ac4f1026a39241fa501b909e0b8446b43f5826a432c72e83f504b2096c146901b024a193430383088f9f1f3c32850cd8c6e151c6bc50cb89e239727bec6370a8e3df2864c4b70c69431e4ee882f02262ae2862c62b0c1d430e3c88731195d43062ee828d0b2142fe18887f0a17b14a467bccf70c691a56235846d06aa1a5285dc8db061a23c2731c4fb06f6398a737c4ab1cdd42e6309861512c905060a0853aa07b411c4804135a07a04d285bc17d1efd39c63988e70a16b0b9c41f50b3803a06e2858c93b215f23d417188c6a15b412c47e509ba13623ea855c36f123142a64a990a591f20b8c465503f92de24043fc9046a07b13fc72e4e6182e6052a668c5e90c691fe619490a48c7f13fc3c887990e421d2473043ef86ca3ee217dc2930bb904d666883ef05f61fe4817863f0c7a08541dc903f207a11042a3859d0ed61d8c39b8e35026a1fb417786d70c36193209ac3b90ff20854817903d0a8e16743b587371c6a1d9c3918441062204d4230836f11b51fe647183110ff1429e317849ea14b18b432a500d83c615b22f2c7270ead0bee1f78cd105f5178e80685e30bca16747bd84d4a01b1e7c740872f2019428e314858885f708541dc903f0c2e40ec3cf872f214617d417d88e7129a044c3fe50a391d6254440081131c691ffe3ff831511fd428625d84bd14b1427e16d80bd0249427617188d0a1370b8c466506985c62352774c329208d200e192865287df0fbc66888029c8f201418a89049007200c27b8e5c9a3b17ec32648039a3a194c1928215077241b483490591ee6193431590391c8e3ba440188050ffe39167228f529a3b194c19283b9042a0ca4836896f20d2415482c895111a612ec31c86211a3942660888306a12f1514787509588523452849c76521231ddc2e7508f8a9a3a02846c4291229422e25a84bf1451422601282b5210f115c3074d038882340c71a507d85ca2332681cd0308b93a662a38e990ab9410e74487909f4b01241c143ef85260fba66ec6070ca10fbe1108cd107b2007483e802101b60d541b18361210a093c0dc8cdd210e410c1f785e1040a132408580f306523e92821c3d906aa410a843c437080e1914315860f05fa1942842c07d04b9420e0b58d16a1030b9c3f14d019a0218d283fc8d305ca25ba83eccd120f341e41ec4ee9862a17d44a6895512ca25040b58ee8a0f300840925059a0b6416266ec43319b9410e21b840699a333448214e078976118a668c4f1010a3344703814b0146353c12e4e07a0f2194c7038ebca06b240481a896ea0234044086507b906e0b9445f507999a20214118819320ef0a3c12e4da99b520cf274cce990b393346278811f19a2139283ac3890ad541c61b78cf4a087410c83850739a522452838c4f120df396c2724e4791fa241447b85470c3e391a825c2e3119d410e821904aa0db184c30b893aa0d7012412e506992aa1fec4ac88fb0c2a151c18a8e818c6e3a02833c16b1a294196401831111d90bee32087830dca1d8c17d4e459c8a334a7a5cf4b0ecd418e25c84bb14c5418681b905f91b20c443f7505d91fa0c543fe505b8fea0c5447a5059926624dc82bc6150be9415640083151201414e0b5813aa0a3201417187eaa09f0a441a1504d833208c2825c231003e048a824c90112de))) (q (q (ReplayFast.packedGroup 6 0x47c8a184bb208e047c8a1863721da047c8a1916f234d0f061df91ed07822ae430a88871292254c81c896f062617d428290ef0e4e1cdc68b918d12563abc0b2811109fe33d21e0c3bf23da221c4a4903912de0c4c21f86371dee0dcc8f2892a877f47c48f68905077e47bc50484bb0c2a2404460916f11ee23e42a3843f22220ee41de88f309fe16cc1e081111cc10f062828e711a5a468a1dfd13f141212ec30a88730f82240448188c122de23dc47c8547087e14148888cc30c6a347c1df83c1047206ac0d387910f1e1cc43b2872909a2474424085bf1fe147c68f691f11209412630a8637209147ce21f91b2a3e312ec8f84fc39f8618d28f8c11f228624048b788f70c6e10fc68f91b323ca45da8f7c3291f3147b649d913f215d330e31a8cc31e1147ae394878ea3d30dcc1b78a24a3cf12ac3938fea9c9f393c1f251e5823e39826c6cd8d0e9d478e08f915ea1df18dc87751e181023fba8efc11102913eae25c8faaa3bb1c143ab51db8ea61d128ecc50508fd475e25690d6a3ab23f41898880a1df0ef487751578886455a7a5c4271a2908de2a385d1046e08f47a591d0a3a7185487551d18a8e166a8e7d1cf1e113bae7759130a39f1b2c3ac51cd862609f43c051cb89720dbc7f551c99e9e174a8e3c36f20853eae2148faaa12310a47b19090a22712e41b7844122253c2e3c185471e15398627f8e60a38b3dec2cc51a3a346463278cc4fd023e3c628e1c3731ed9412682487a4a3830c4c43a476b877a0dcc7f58d030e4a04443b1876b061146fe25c910e955f0dcc55751bd8c4e331a8ddce05073946e630a90cca36f0dcc7f591b58bca158a8d9c373222546c621283e4a35f189c24045f58c6e17d2696c3651a5946b68d08526a357115486251a988aa183a8d3c3131a3d1dee13e877a999333248c651a58e5e13428d1c7330e463faa8d0c7490efd467e021814c8eeb0ef47a947418e821dd28cec3131209457e192915e99eb03240a4466b8c3e19ac67a519b86d633d2834d0691205466620e85030a4d465e22083bd232b12e41b5842308ba0f948c9c7130e4946462818f72a31f0c9477d518d888213428c5c149012e05328c4c4411971461e2f58ef6a30b1464735517f920a0c4c44350e5a2fe0b8c872517f906a0b9c460510584f63a4a652c99f097226424fdcca513f5422e845891912ba12e449d508ba11640c4882508b921e12f44984ca5897e27824cbc997097a2622627c27d1d252abe21f8ef6945b28b481c908b22fd2a866508c4f0a463292548d161060928b65169183155d28b65488aa1096e28b28c1c4b1097a28ea8c0c0a507e92abe52d84af155d45fe54c84b3146d45f62138429120d45ee8bd84bf096625228bdc91922f312d44854e719b361414738517790ee0c4c479517590f60c4c47b51738a9a16ec2cd51718c7218dc4a8516f8c42187c464516d90ea0c4c478516ba136257280dd01b120945a644283131201459e41c8313106145968b08306a2c7112c862516185660ad4012515f860e45763039020a2b70c941a25159885232d255cc6390c6e2ae28abc5051999282631c8637141145561ec8404a2a70c9432851518f3e1cbc65c514f86aa0f528a6c5051ce232ba8a5c423097e149a8a4c0d51b0d451e21e846aa273044426a4eb9855a44e23d7c3231d7218cc3d751458222450e1568329060d450615683290609410e31c9042a27f0ab489ec3290c5a44e289dc2651a6d40fe31c8d1e8277200c09d903e9c13186470451398f5e0c1288fc63107af154c307413b8276447c1eb513785ce2102899c4fb226544d647f83131105427684e88fea26702041bd8406a26308ac184512f85c6230a896c4fd01aa11c2895c4230a4d44a625f855f224f330c31a511f826a433e30c8def8b6637ba75ac60b060904ee401813a9cbb131c75a4e3d80de38f23ecc4bf120d04ee09a87b5223e113427784e51cba044431b83b92172221c69091270fb220144b28905217218dc4ae87a50f12433c0b587530d4a04ec09e80c9047611c41b28ed6a24f20144828111224e24ac4ae806f0f121a9471e51258c5e183a891c3550e19440e0e991029cbb04d43da8e5d0fde0b8c3fc87ea9cbb447c09a87b5089a13bc2728e5d22451f6621987d8a247348430981110c6e0ee489387890d4a1c54892912320a60324813512391e6448c439512787aa008c00e84c70d29449643f8921224701bc1f4813f06ca032423851218b6a349288fc5b5026a44762778d24a23718c48055119895611b288bc4ef089a012488ac04508e139362da8e4ca22312d488851139e623db2887c36f1ede3cc679887569cbb16cc72e5079887e2aa2690d0e90fca0c4c3f743f589fe348209ac13507b2008c88783f50b66193430385fb0456333c83c830887eb16cc1fa8e5ca223141465787330e5a1da415e8480a21f04d41eb510da1c624aa861d0c30c691bf639f86fca21715fc2c4858b03ad43d61b98ef6a1c312e41b7845c87eb13fc1fa50df82ee3da2821c4411ded408e1b98e889c970c8c71cc1d32085311642382e5119d1c4625d8a468beb0c4c3c44135826a1fe43298325216109061b68908826b04d42d985b507723dcc3e782410e222002120c1350bea09023e7d0231c95090632983250b661fe47b985b507721f3c31b82411256259488589048483) (ReplayFast.packedGroup 6 0x32dc01280d108d944fe095814c894f03bc87e84a708aa0e5a89ec0851e5d329607782d6941f183416c49ff994a26624fdc9fb13de27fc25c8a0e93f727ec25e84bb13cd1be60bb853e8177014c37c40b9817202ec30750f189fe3872877c4f309c543b64ae884505ce23ea86ec42321b93dfe0bd80791efd406e872901aa1bb0dac25c8c8884ff24144b8827f109d42be03c8258a15716c44565075928e12dc48b506fa0de12f4258890aa0df242425b892c952b437451984b7152941a64f084b713f13f0e25e84b114713cce1b790ea90fb0f0411c8435047212ac27c876a8b3718bc2c043c18b3608e41e0913f10f934b62a38f6490fb13e468580d502ee21f476081488f9f08543e74aa9823e13a2456c4f90c9121f606a81088f9f0ee42ce476d8b2615fa3b5c17b0a81166e11c84c7078308e4696876d07820ab481e906f07820ab4300829f0eda166c6f6876b0c6e151c3e7861521c60dcc456887d10de110431085f8915b0c4c87790a48f9f185447c88c111e611043108f328ed708e43068aa88b3741bc1e082ad0eda1dac8768239025a166c834476ba0de0f04156829f0c1a1db411c8aa911f211042a386370c2a23043108fc287830f043b6913f20de40f489f87cf214a1dac11c88ad21c541be89f906e915b16cc456506fa15e1db2557c32918a50f063b683c1227e41a21e0c7cf0eda41d41e08aaf05c644fc4694aaf847204b42cd887d08822aba2cdc6370a3a0c4c2cd8d1f042a45043d6916e878324dc43c827d04720f0428b906e878324b430f86350f2e19a42e885bb126a18a41e090b0a0eb1f3c47a890111f2110488788f09ef7187c68f4f69854a352a50ec3731439392628b8f728edb1db411c8e491d7313e4735c4c51cc305dc77e4e499c9234b411c4e49855a0a7c306917f04722aa455c861512a625bc4a488d71532151c8de4aafa21e21d2554c5151ce52a962dd90748edb25bc49d8aa515521db411c8aaf12a5363e1928df6955f144c7354aa58eda08e428b84351ed205dc11c465fa34a1e7a155c2ab0cbd28761b78a2694170dbc7a248bb86e62872456c43300f63de23b6c2391a5a282c3b68aa5115a22ec3b588aa954b1db45058a990c722abc5528a17151a0c4c87a4aaf8eda282c49d8aa98ed624aa3b6ca0b0f9e1db455c8a9b15522abc5404a1d86de2872505ca0b0c7239248108d8e9c9317ec3148ded12de221c4b5823712e1363e505893b110e467485590429a5b05f48ad4a998882110c54c4a0b8f9e254a11bc5bb046d1f3e11c84f90a2a1f3c72447af9ef632e211cca0b12aa08e48ae8e60847308e468582391cc21ebc6968a0b1b1e12d44a04d8f929a363c4a04e619cc2282c69682ad2159398689e8d2d141642b2696c9651417282c6968e61055a181c810909a9cc32574696cd2d141625bc15688d30c0e0b8c81089009a5b3ae46964d958cd24562696ca0b0c0e40846968a0b055a43c411c8d951a5a282c15690a522f639826caca0b0c1a047c279823909d203548a84d2d8472342c30a8a0b053e0ab431b8547047234b48f184fd11ae2524313895308861da43998d9b022203546ca515189fa11c40a683f3204d34b611c84fd141618346968953023e13a48f280d5204d451e31b9150a22318242c050cd8c5e183c804c5512011415e2a981d10b09412e1b291469e2b24fc25b890e9417463c505913f22d53bae1bc84709d2f251468589369c77477c6cd4a0ba31e282a6c7ccf3064a363a6efc1a91985363e0888e3a9417282c6c78d0b22f5363e8458a0b9bbe18e450586151d2e45a448087890e6e08e468582e311a6363c4a24e979d2e3ae668582389d2f44fc6ef8a0b047243c4730d16f0c7239848d388c09cc318648b785470c72185417188f70a0a110c88883bd21c637b44818d2911e1377e8c7913f0472282c3d790a4941708e4685918f1415363e8a28d9a9417282c696c6390472186430a896f110e24144a4919d0a0a110c666892b1bda25c474b8918941708e44a987af823e0c1c30c844d0f6a192c775476d94160c4c45843bf8c66348a11cc23912aa0efc11c876d22be044408f87af097634b431591530a0612ec1928d8f129934b6192894d1c7625023d7c23912651db61df823911fa44fc82543bf92ca08e61df82390beb0c9470c42c39a863ac211cc2c310fe0b0c11c87af077e461431588fb0eda256430a894b088217d484d476d85861ebc194909a8b370c4c82b85470c2a1e7c3ad859b082a1e943a98f6f1a261ddc13e876d239a43ac2e981ab1bbe0dcc340842a8edb473c3b645f5a28604442fa873714111ebe4ae82c3877e461431582391a5a0b0c7308eb922be454c3d781110a0612ec43e886f231a18846804eb98c5621cc1718eb910dd3986192832921e10b0e1618e19077d363e6c7918c858708e469683bf230a0c9419490a5058612ec189904306de44ba161c239077e46146968325065242942208325120246fc47842bb9a261bb419e82bb0586331a696c3bf230a08e44a9896f088246fc48c4cf58bb6029c2ec42378c2a08dc689879f219a1ddc3ad85d1046a474211cc3bf0c5624ec8108cf4846f08dc3bb87510eca3c2411c91d099eb33d43158eb9215d33d619490ae94133c5426843c186523ae21dfd18f227e45ac8f683bf078244fc876916f141245c425d91a69413)) (q (ReplayFast.packedGroup 6 0x4bc632185dd0b254bbe1d38b52a5db17ec30092e905b94bae1b792a2a5d3164c0e9858ca5cf24fc4a3842912154b962b281df0bf6180415c81d316d20b7413081cb01f23544573866f00554b8630c818309914b6601580ad0d5603926dccbb716b22cc457580ad01ca338c33a8db91c462d8696c8ba4964b0e9c5d24b2196422d841628b2496430b0415f8b20a5974b2c96348c78c3224ec30c883f918e0b9441f4d9f9b3e0a1a966c0ad01c94b2e9708183259a12ac97292cb20354b969708183259a473c4a452e189560324970810ea5c70fac7ab8562a5c312ac322928d258d3fee09b8ffaa5bf00ec0dc8193036a190c04a809f04b14b762eb8592a5b705f429d4d439a86157296ccb9900924afa96bc5890b194b3603192cca5ab0ebc1d88b92971b09bc1308b8ca5a70624968c261038d4b3e3378056a59b186425580c9021e060484552cb8bfe145c87e52c98f5a242a95ac43925694b1e30c908aa58b2a8c8318aba953b12f454e52c394a6418c5174a9d897e2a72960c03d19c94afe30c8ce4a57b10dc1be52bb8c8a370295cc099029d4ade04a810ea56b06042a0459b8b26166a959c54f0b494ac6145825ca55f01e412e51d184e64742956c5891f260b2430752ab89123712954c36109ba0f62721c3271c854a9e19283429c730ca471c52a59d4e38c2121c30f04854a8e7448efe9ba7006c6e94087807e021a733c0a51ccd485690a8024a39307c40f991c90ac54a863148580a237468c88d4c638a8a21d47b287552542318c43f52a1a54238a443c4c638f2e318c25f8886a543151443a8f650eaa1e5c43a8c63097a221a631ccd3110d2f8e6318be317b5318e63181e903ca316a631cc5503de318a93fd27d03de49fa94fc44b253b18cc07784a499f3187c2828cf8a537131c23952998c8e0962126c24d053939b62258e6c9b1b11042a383730aba0ef46c652979ede12f489352959e4a13d42609293808e11aa790c4431e414a462a78f5ca51f13f42384a0f8c0a283a80ec41920392cd659a81e303da318a59acc5b03ce31522f1c6370bc514e629c80a50a752be630b8d1295ef2be459a813715ed2be6099812f15f130c61938344985f3064617813118614a360508540a51706a44b2527d805a49f2944c02d00b13ab630c8eaca50f07a43ca4e1186023842942c4cb02494a0e1ac8380a5033bb4114527f9b3e0a0293ec1ef00ad10461a88411071949ee310861f130949e627a84c70a8149ce00c9272a4ef008400c85af070149d615082f89a6b099469a8ec4a4e700841c052718046008415b83569b33054c6cc8d40a4df15940c481c6a4db06640eb526b86b60e72934ce33071a499e00780150379499620d840f0a4d498e2da8256a4c30f3c718525f89da1454272525d84e6174a92dc4ef1f9d4966077810ca4af14142945255a49e468c1df5253881210b2928c0490375493e2a883930b093bd630a8ef50bd2179c6bc524d8a320f4a925c5cf1e9e1572924c36f097a491e8938562a48b1e5c66951d18a8e1d543b191d10abd424e8498598a32701248e650ef8a3243ba785c6151e15045e256877123263892000c0670002001408b52438af2335a920c1f71a6138061628e00a3e3058423c91f0a47f10441a8838a834308b411481a10b4548f605e8fe49b9f05846e7523b8a0a48e62138d0ca46f0c4468f4e738a9e394a71fc6070c0a047c71f8e729eef0a847bb52358772168a919c1131b3536160b68d8500b148c61d18c8a9b1712fc6c58cd2a45f1e5c31a522d8c16180c16e4ef99df218d28e8d1d1034a085412b522b8b6a0a442ed522989ae168a878ce53044a3ad2729c5b11ca5414e18a90529b73102c6dc4ec584ca3b127aec5ad0b493ce604290f0955313cc5544ee58b5e3d72752c4ef1d4938a627a8f388803055471443ff8802191c1ff4d718ad23b946b881caa44f054c8f84e23875a00bc02c47958d7a19d402b8007038d004e6dc83a719c61e5400980051c453b860338ee0a44b00ec68852238c2a344a779c6151de54876276921c9dfb131477e437f808e0dfa7e2c4c71f894886189827d0679487e31d83111a25487628a853ca43705ac294507780f241da90cc5a5198a162290bcfd317f503c60788397094948568d191a6a42703ac16e52118c0a181c063520f8c62074c2c0520d8206053a8fbc17323ed482e0e781a2a41305f47135207888211824ffc6310b0903468b080d0932f265c4ff5205889a114409540d189fa32dc0688024a407009408d9164a4030ab41df51a98c6646a2344c0cd0d1147fe47882e71075090e10c8242a3fb0c344385069a0d212c425e89e2a3f720ec25f8844a10f18bc84351f981a6012a8fbc12b029547d610c82f68367007c0d951cd86aa00924e4d1cd137212f44e451cd89764732071c0e300161d2a8f8c0ad01c547b6148825ca3cb46f4443421d8b2e08728a8c36107a5265e4cb84bf23c941e6076810695370f542744a99953241e454d40d1a2a2034408d80c701f605228f2c983131212ec4c851e38c62468c30751df9c2604128e7d13711ed42d685a88f4a39b12fc4d951bf8182183a8dec8ef043225ba8d3c633210d468e15791a2a34b03b408250ef88a643ba8d1c2b10049050e0a18145021d3f5e0288fd6a33b108c296517b85ce20da8aec63308ae0ac4307515189fa) (q (ReplayFast.packedGroup 6 0x146c760864b09be0b2c0ca92fa837b1e543578d5902da300409692cf057e303c0de806900ce302c60180bd1db906f63a581bd0cde001c02b52cf8396111c6a88003259d33ae0f48bcf25fa1dbe0f385cd04de15a420c8ceb0ede3e7e2b484191ae61aec1c680151f3d33ae8988bcf04de15a41d28c19013a03f46028c0106760b147628ceb039544c613781e9074e40726bec3ed229d170e1308051037a1a2c6be8187031e1cfc1198c0b0b863aec114859505fa44c2980c4991b894bfe0b2815302a230046018fef24791dbe3b785c6836f07dc0db45c5981a307413281df074e407460485cd081607e4603802d00ba19bc33b87070daa0a0c1198235181640142ca85c49c6304447188bcf01fa30641d292fd8142305a718c05507520e8c1d38c191822305c07d848b0a5e384c28d8019004203041c083ed1c614bee1ab802497ef01e40a745e185321784050821297d72fdc5f583a719112fde1cf83a317ed274631b89d0891b0c3c18988d8890b1234242860ea5f3124424b8d26a5ef4bdc0ed4afb96aa2d441f18afaa5ef3fdc10952f58c66128a4e8c6390c762742913c4ff07f930ce9138c3307c2305a913c3e307ba30526e3cdc7244d4bce0118396a5e300ec976c19103714bae2058525074a10c2974c0ef09914b7e6d0868f1f414b6601f80da9d23010c30c8e90a59b0f7491385970e321c241e25253808e036a913c3dd24a5471623a851d099146965cc916580864afa833c31520cd315662a81f117b944de8a883d31b72183a893c4d9024d4496061812290170c54186880aa1370e9c1cf8beca083006c01183828f4305ac3d0501788964492783c30d05420c6c7834ffb884e14b2617c43f0962117a611cc23185d36a61868da89f3b0ef48e284ce9efb18547be4e818c0e182c2bf4e1d83a6084235ac44309a106b63039016802f005c35a81ac9baf18a47ce4db98046008415b43d78c520f5a6dbc61f18c5348e0108459024638c2631d1271ed92c7e2db8cce95ef035475b4ad395a608845484ad3804a04848b24ac786f20f2c70e48cf844a3f6c3dcc09904b51a4e28c8dae8a7b0c5c68942d98b1237142d14135812a041201bc6932596032401b894905b218444ae87b9065a14f409a47b9806e2524965869305b224143dc8949019236e23dcc61112ba032414a829b013e164c08291a51c264102308c6451b6d14f6322816b2572201209ac2d90c3224ec4b28b45158e2d0c262895d1232108c214836f125625c409a828d25d104d630c893b0c8a18442ff888722fe345c8218ef70a06254c2f984e3079e0ee44b78135237a3a0216cc6430692241416c853d098a257448c84290bba25c229ecb8706762d1201bc693259600dc3dc834911ee0b6489b89410c3224b4322890b06de2b4c19d8b45167e132429e8dd5119e2d02569c619125a2504485836f069223dc16c91370c8a2e1c5be84c90a7a37545bf88cf874e018c56947b98d2600dc1a480c90c861ee447e82e705c60b6442388cf01de2bdc48881090bc213144b1842912a91ee6349803725960d2406486450c861ee480d80ef020a4b7c04a92f116b2053c12e8b111ff62d223dcc3490c861ee42f08b8916922edc5df833b098a23c458f89028f730d2430c8af721622bd496687b905b12bde2fd86011a4603bc0ff81048f730b8c3dc88d511860b8c97b909a8f7317ec30092d885b32d0c19d8b82806f1a4c0648c63006e043c08282d90916347216ccc6305c6232434980c9006e0414087832d05ce4bac32285fb0c02186448584c90a7a1ee416c81d303fa3afc59247b981920ca428a92bb1a722bda01bc32d05ce4bac96585fb0c0201840fd8201040e00dc7f482dc806f0b8c19692cb0c3242c446787bb0f72230c1b78bbf16da2d245ac8b9901fa062401b838316620d2c0568dd7244d4bae064884125d3406c6dcc0ef1b71318e6318d1ca5cb17f42fd85930b1a07f42c44b2595d62c945db52cda5ca23c2631c6930192318c04f810f091604127f4c0fd177d318e34980c911ee0d146318db9813e0412631c0c90c8a318c0a48af78fee026457b4c63864e3b02569cad306762b6a349cc631b721a4c05192cb12e205947f48bb3170e17345e14fe98c3224ec4b284c512323fa44ae4db98d2625225b0ca1d12752c8e1d383ad16c11a4e05192cb0c8605fc6dc88f711e21a4c2f08bbf176e240c2628b1f885223ea349c17f1b7223dc05192cb0bf6180497881df25d20ae469180ef05d207e40ff81d30db22c7c3488097259a1a4c59152e991e223f430c88f525cb230431092ea9b7305fc05181652596186417192e90b9636e497290b11192230c467909b098a23347f4c4291ec63fa284dcbb308521eb484d52e58b26163497680fb25ca2e1a6dcd2e905c60b9c05192cb25e644dc5df80fb1b714bce96592f325ea230c5df8bb725ef131421488cca5eb03bc6dc52f390762efc5db8429098a21126dcd2cb1b714ba617182e701464b2c32192e90bc2251c42688d501de36e65df81031b72069410952e98146190c97485dd128d4ba617185fb0c02318c46a92d9a5d2348a631c0a315eb190c2ee46938c86097457a80ad01ca1a4c671867d0cea00ac565823f1faa220c631888095eb190c12e8acf15ea00ac11f8671110219f4321825d15ea3f5411f8c6311052c7e56a92d9163d) (ReplayFast.packedGroup 6 0x63c17986c7043e165c60a8ced01261a7c08c84cb07b133b605f80bd0042106c20c8c1b182633c41ca46c780ce023405586c70d8a1a7c3428119083210542658c1319da3052502c30704610936075824c8def4c1c5e7857b9b5a1712126c0c1017e007c57881dd049a304c191c57b0afa183a18fc2eb264d093600f81d7049a4c1c5e7424d803e307c20c805303ae077c05e8c0300ce02341268d33005a30740fc8c06849b05446028ed101461712046c08d183d02467738c1c811b4d1c999801f04e209ac1328c0f181630340469349012236b40ec40919c56074c2d685b1049a0c8c114408d84ca303418f93472666007c04681dd03ae07f46eb408da68e09ac60585a104ca30341388c0f063e304c9998091011a02ac00f8af105720ac416782d10c1e300422d80c518061bdc2b2857f140a3e5604f8bce940b1a5c6a08c1119c633546a68675182e301c1d392888def076443281df03f6301c5e7802d14090c7e60f8271181e0c7c60a93472666008400c801f15e209ac1328f95181630342d080a30dee07740eb857d051608a484491bf02091bde18f8c15268e09ac60585a100422bc415886f6863f4d1c999801f07720c7c6079329183e09ac1328c0b181a08a42d885a31fe63072994d34b26660b3c15880212652302c18080c708ae0e529a5d333003e4c2e98581dca68f4ccc00f8c1f04ca30349a393499b5a075a9a3d333183e09ac605904d04e20ca46075333a66630229a2c64d0c06168a69ac04f00a234d46005313881e029c60b500782be013c98984850cde19cc3488d410016401a242caf11c4630441ab8059074e0ec46098c1d18323fcc2bc848507314c4e0af804f000600146a08d6b200f307c6c0c40f04e235821c6c569071930ce0f4805c8fc3081c96e421d84d6087238bc7170e3307b460347179dce079c60440e981d23074050809f181a4c4404e8c0506b63054035835318220d740108af1182e0ffc61984091b02306429283ab08561f8438c87170e121d2c803815302a2132c6008c031bca126407990d502553606988809d180a3afc9898579183e30242e680510e960cec0f38d8081d30e5c074931da61630227cac265268503a61ca84991802124423a83970aca2bc498e8c1d0aea307c1378ee101d2300c60782ff01863e529a1c09f18194c76050931ca6830cc40b8533f9dda08c26f8c23107b20bac6f8533d83f2307299dcc112673335c60953378736304a954c41b183d469e2bc81d89da71a6c37f838e8cc7198c6024e178cde1a4470b4dad83fa307237bd1a70729198e0b2865b81ba041206fc199181601a40c88c0718024cdc23e8c1b030e15945788c1f0832196c60a80df182e3b440538c05181a07bc3ce465b8332066c2a9802307ae137476992a881bf0d44029802d1b5a198c37b80df0cb54cde0cc932918154cd6204834f07894cce1378c1ea6630b0460040e982be013c163800d1ac2360c35d801103990036005800d01d14cbe2ba8c1ca65b054c0aa932b98020b3c60751bf859e03cc05f91bea5e7029c98e4267813e2f3c01680a3180a029c60b815304ce30249798409081635b460a8c1303b2077493581df057211d402b86ab01cd4bce04f8bcf014630141338c0902a600b40348af12656304c97981d903ba077c15c80570f3a19bc1348691181e039c16482d108ea46ea995c0a3180a027c5e7815300d201340538c17074e4a24337874b265309ac60f4d6d95e21024205840d182a304c60d92f924d5099e0a982671ab1086e12f823524fe35b410d53278b2a08c2071c71b0e2e35ac071523d8af20e5a6c2ce2724790c7e1388c1e8117019c045800318060c7c6c2932585d64c8e0968122804f017c944805903d6301c0138c090322473297dc0550146041498a80ef014e305c1ef8de7182636b41d386ff0cf2017c944805903be07ac603802725da30221efc0a7182e028c6028c1107be388c1d6866f0cf21bc438e90070856132c28e85230a36306a7d4cc0d03e6059402a80a9021e015c93e8027000e301c97d8fa9181206440fc81b8a64301a41348d60a62b4c545e7809101de3f943d4c2b915e2379c1cd8395182215943188e05005e0b3460481eb0f514c5607e9314a62f09840538c0ca62b03e498b9315182d4c7e7028394a63b4c5c60b531b9b8a305298cced1262f103c60f53158142043a7f2cc131d93106460f46cd9fca300a23bc3571d910a16578927d00ae301c0138191005e00941ab8c10836f014c204806b08ee0e7c1d28c11183200f404f8c0d26224c4c3a586a90d9a4c3c214833b050e0a140f381ed046630240db8c06a627054c07e8c0088ef014c204806b013e303498884770e3635840a98c01247e4bac986523f8b9a307a69ac2cf181111de6b9923f1a6a11dc60d4d3588120d446b9838d247e11d469a815502a605446078c0118063b041678c09261315a460f4d35a62210241a88d73071a159491f847500a601ac3a586850d521b343848d35180e4c3c28e833b2612146c60484cb03ce0f0c21382869a6b014c0358409067607b469a8c1ea623099460f530f867605c223bc47d08ee3004986c0fd18314c2e2bc8c1ca61306440fb81d8a60f07fc60e530585720392981c3a7074a2f3c0818c189f9b01a47e652fb80922bc40ab815502a6054460d8c0f1802300c297848b017a))))) (q (q (q (ReplayFast.packedGroup 6 0x30549a186ad013a301407e8c0102a6102c029800d04ca0cec9878d6102da148c033812d0d9a306a1cecc13073a1dbc604439d813a30142e682650816014c983839d0daa03f4600815306761a2c3d990f90f610e7604e839c849b304c1268c08873b301419d8ec4849b1dbc60f40bf82ae3012047c2671d7e30641d88af1181a10ac1ce847509324be4600824d0cde19e4348871d03b2077c0ee80bf0572300c073808f247e30740ad9243182110ae75f8c1907620d2c1a9835b18223054204842b03be3bc46058c1f0b9a4b32215c353182200bc1ad8c151d7e30641d8923f1b8d0b6e1758e2c84cf099c6d681da84cf2194603802d014630140538c17009a4cb40f88c1d00ae07f433981d91de235b4605932104ce4caa134c1870436302a0dec1e91ac9039691f843081830ea41d7933a8177302c76e8c02815730346028bcf181202ac600826103e6013419d800d1c26306c9548157037a15942c640ab858a1e2a049c04d19623fdc6058c0700d209a46ae408d811a304c0ec8565183e4c4c34b408da34e307200ac5b104b900360728c131d9203946098015180202ec604808d001a054c602809d179e307c0528c17260607ac80e400d802a300405d8c09058a307c00a8c01011a02ac6b180e5182602ec6048569001a306c0498c03004201a403587d31816305427083d90b42428a05dcc1f018202ec0728c13002a3004055801f05b62f3c1d3842b0aca0e3c37d86ff19c619e4288930503ad14460728c13074e111e0ef805e88570b6c5e780e51826007c22340c181822f3c16dc093180603140108019003e2bc498381d703b210ac8f140c181ca304c00a8c0108ea02ec04680ab003e0b6c060815f181e307c0068c1b0176024c60180c501860394609801f15e2192c307842b088f15ec0ec442b8ae6307216dc0e518260e9c0068c1b0126300c010806b0006305402c84e107a619e428d83db0e3a147421540c1809e358c346868305721bfc00481dd0aca1e1a05dc00d1836024c60180e518260054600804f011a02ac010801f182e0294602815301422f3c05d847508f63064297851b0996138460a806b06a21a143418709005e00b41e18c11180e0f6c81540bb801a306c0498c0301ca304c00a8c01011a02ac6b380bb00d60e8c60a8c1109c23352006c50301820ae400f800d18123dcc0ee40c1801a30240608015180205840728c1308fa024c60180c501860234055801f15e2373c34d86ff1b0601a4035800f181630541c883010aca41340ee85a105a2183a060cc0f01ca304c0558015180203046e7869b0dfe0034604816108fa024c60180c3011a007c6c1800f072215940ee862d05b50c7e2b28fbe801b0c7c0728c13183e15a400a8c0102c211f404680ab001a360a216ce3324ce0e42049cc1f002a30040498c09058a1442049cc1f00ce00546008159011a013c088842d088e024c67180e5182602ac00f81dd03b20ae415886f71b06373c0638c1708ea11ec60d845b183214bc28d444781ca3f92216c0e51826007c21681d705723b24223442d8aea303408880151802056403380e51826013c0468c1f085a4c1c20c81f9179e1d2c603866f24f915d600f934900ce00546008159011a039460980a7182e102c05582b91ac514460728c130832111e00a8c0100ce0564055808d1ac510b69088e810afe182406340e599d6039498e431f802a0b1460040e5802a300416280e482b700bc6e3842d182a0f6c7c340e5863e305c07280a1179d03960ad8c0d00420e5c2b28395011a0394671928726390c7e18f8c1b01d22f3c223815b1819111e0108395063e306c2448c19011a039434c8ce31a7a0ec433a824d043e302218fc021072e15941ca845708ea0054600808d01562bc40b0840d1b06019c0068c031812030c191424d9c4630449218c1c82b74bcc0ad421f83d230cc00381c481cb005460080ab08ea03920adc01518020234055802115e2028c60281531ac6019c60180c3018a4cba060c015266102fe0ee839d057211d47c74015817a300c01080c1182600540ae8ddb1835005605f8c051da2307c0518c0d0b9a103c10f8015181e093460480bd1806019c0ad85c2817f307c67680bd180605440ad80bf182a307c10f824d18120144033808d0156008400f80930d161a7c39f8fcd0b92302c2ca8df082b7030460980211bd1030605f8c15183e087c1268c0900a202f460180670182023401085690832144460281510d16111c39f815b0b2a172205fcc1f043e09346048051017a300c033808d0156007c20a80bf182615a42888c0502a2024c34584471f9a1a7c39f8c1b18163e4418f85c88a2302747689303203a2f3a05fc021072a307c20a824d1812014405e8c0300ce02fc046847519e2306c0ae84cd01261cf4288444780ce111c93482b91c61087e06080bf00422bc460e821f0aea304a10fc24d18121b1c60f418f83d62f3a0adc3d907aa13c42724015983e02f4601815b049a30240288067011a063c10f868b1ac234f46b98a0508ea33ac6098569072200543434ceb80420e5a502c24d181202f4601806702b6087c010839d182615a480186c799d607ac7ca8c0c843f02fc05e841b0832105460d8c13182a33c4935418f8c52307c05e8c0302b60c641268c0900a2019c06080bf011a02ac010801f15e2183c2a78a051816) (ReplayFast.packedGroup 6 0x57c0718bcf009a003460b8ed1014e30146068d5706661004601932502d9009e0048c0102be038c5e782b9004e1974606405b832211da013c0e3179e01340048c0102be35846b582b9001a028c1338c050c62355c8038c03055a4c8c7cd4011804e1d2c6b08d630cde1aec00280111c4601640e68c11074e159499c4027814e305c0048c0101c62f3c034800b181635046a68ce3182219d4711400f801206fc16b4009804e03bc004802701c62f3c0078c0904ce18bc049400f8012028c01380e300b6003c37a8009014e305c013847501c62f3c1d38ee3183d024e00786f50012029c60b802708ea038c5e78af104ce404c2b28c07005a024c7c9849518264bcc767409381c62f3c00482670aca029c60b80a3004e11d40ef8dbf00b7043c2478c12801f00240538c17004e038c5e78af10cde003c60482670c5e016c60c848f090e304c69383a70126111c0eb40938012029c60b80a3180a009c02d8c190916306c291800f18121aa4167932d2682303a02dc02701c62f3c004800f1812099c317866f014e305c0068af107624a247118c071822404c0c882cd08ed003e33780e3179e07ac00480a7182e009c0718bcf1ba230642478c13074e017a004c0270012304c2478c19181a016c604826101c62f3c0f480930762305c00780c10d5e15943ca4093804e002460984991836123c60c80e3179e303402d8c09037a1ab438d800f182e103428f80e4801f009c0048c130932306c2478c19181a029460281570a424c3a004c009181a016c16d4009801219bc606805b18120984013847501c62f3c1d48c192612122c0078c1a8013038c5e78c0d00b630240f480270012015c02f802f074e0ea46088c171da2307460c80ab09864af2004c0e3179e303402d8c0903d2009c23a82b90012306c2458c190752017a004c26101c62f3c0f484170126055c6028ed12606093410f80091c061b02049d3090859016e0138af101de016c6098495093a349c985405b804e03bc60680e3179e016c337927d0123301c045c191267a075a02dc6f5004e03bc606847500b6306c98880e3179e30340f986c30116303c007856525ee3b9c65881dd04d2301a007c4170dea038c5e7804d071e0e441d3800f1da202fc3a5408b882e1bd40718bcf009a058c3a5831f0125016e013847501c6003457884930936384c6938ed1260607742058565071d009e0718bcf001a2bc40799315036e304c0138c0d00b6302416782d5059a303c131832f03e60a1433786770dce1b54140808b180e064423b8c110d2e1594048408b84660cbc13182b9046a302c0cc822905d60c8202dc1b718264c240138c0d04c2038c5e781e9036e304c00680f3262a0ae434b805b03964b3c60883a71aa2022460e8ed10cde3ea46024027836e304c00680f3262a0ae40718bcf014e305c1d38027181e0b3c60481eb00be19bc6a893091c5d009e0db8c13001a03cc98a82b9004e302498480e3179e09b46fd8c07014630140aa804d0d2e304460e8d4d0506302a013c0a3180a05540db8c1301c62f3c0538c17074e0034079931505720134133856506621a5c97d8c11182a009c3378673183e1b9c0458d80836f0034079931501c62f3c16580fb1bce06dc05483df263506de00680f301c62f3c57880a70f5230341ca839b262e098c2a88631036e3022165c0e305963b4408742cb983e30641c58c0d04ca0b2a1c5c0e30146043a165c0e3179e0ec400680f3262a2bc42e681f300be19bc33b87070daa3b14316832f0b8e303c2b282cb2375017601783ad00b90b7e0a98c0485b7302413080e3179e07a480e8c1e850f44c460f417184be05c2141d3210d763e120c7c0e3031d09361d3805c81c7038c60e41b7a37e303a0b8c235050503a616d812281c7027460281711802013c0a980a1182e038c0ef820703fe08146068c09180e4c4419d82c5201e1af435d8d3d19c61abc3688d41261e0a1c00584210d15038e60f809f181a4c440508c17013a30140b88c0102a6013c20785cd01d2304c0db8c1925d611ec07141b79826028460b839d049903a60508c17081e027c6069311013a30140b88c0102a6013c19d80e91836148c98786b10d521b543a58ec500d2002c0f38c0b1b32302415c926c82e34bf416f809d180a0034578817102ae05540a88c1b181e300c24c849b182606dc60a92ff09c20f4c09582ff1f190b7e0508c17013a0b7c6098c05036e30540b88c0502ae054460d8c031b0a0d86270851a85bf027460280e91836055c97e8171a6860d849888273013a301420e800d05be304c19d80fd01d205c460d853f0d5210341c58dc501e630542098d3506821f7a1c5c09d180a0cec0b886a90e7603a47078c1a85bf0b7c1d2930c85bf0274602833b0816014c1b0931105be003c6a34361813a3014292930c85bf0274602833b036e3054006842b182200f48e6818708164c442888d730d760e2c23a80f3057203f41b082df181114463568170885703f41cf809d180a3064292833b085605c460486ad03ce3e7c60f442b813a30140db8c15073e0d8604e8c05067609cc0ff800d15e210ac0f68c07032200ec012836124823fe4084442b8692215a1cec09d180a06dc60a8387085635cc04f8c0d0a22304421885650e2e0e72288c00d007a47340c88719073910c6205839f1b6110ae04e8c05036e)) (q (ReplayFast.packedGroup 6 0x4b6a24ad25d069110ae4b784951b22125430f84ab098e245449b863508561e4224ac4950a76125c0c18900892f10b44b7449589ea13e4276893722e2254430b896f092a20047b388d30ca60c6419288eb205e0a8436d4495920210b6216864c832f18540cb44938732326a0cbc545032e3d92243c64d0ca618b41958431086613dc2d9813b012e100a242c5e50ab9111e263853a886313dc87d442d8c5a411a215c72120e22582055c0ab192d1086442830f062e23ac11c880088270df41c1804319bd102e71585ab0b623312200c6150c2e28ba1efc4fb08d50e762268f250982144c70a83551afa128407a853e872336e4702438f83ba08221c5c3bd0f5e1662199c3270c9d0cc60978d16865f16bc66743238a3243fa190c51922a5038e2d2831901c50c7e31d82a10f090b7e28c84f11ed50b6e28c84531ce90b5625a8cc285a30d946db42cb89fa053a163d1e9146a0db453b42878966141468d4285889a0f3c9528470850718dc74a42698c2e3a3a133c26704d2219a0b7c15302dd09b6488890706e62422134c85b04ce0dac42f426790b2216a131c0570676367a126c6290ca108d61ee8d1a807f052c01f8148845f1e942f7855c843f12dc1c4856b19a5086e2da911c839b02dc09241c786da151c7ac8f64838b31540f581e317b506f62d78fba836f008c7fe822e833318a42c8418f879e37ca0c5c4bb1a3d05c62d8822504b5058e21385ce82b716cc65e415597b2148c5fe40e986f63fb2072c44b1cfe4a7c23580d7019e0e4c88d40bb8176252a071c21505ed02ee3d680ba81c311541c984a48077011401d810a81bf16dc12e40c189ea150205fc3271bed02ee30f893c81572fac1d68bf08127153c2c6409182d62d1c833408f8a8a492a046c3bd1c9e3c82045c5ad2506168a044c36518c501ae2618e7e80d316ec2e740598962435a013c1a51dad0056144834880270c4c91140118b6208942d4400f879e37d2006c025196e0de4947400b8c72002630b8cc8800f16dc89e40058b5e38aa001c0091802038c32d800301464c44606400380064c640048c0101c6198a001c0e3179e0034578800b0006302400281df000e0b2416881f303e23034603819100b60234608400783be002460080e3179e075c0ed8d31180e07bc6068c1d014e028c2bc8c17180a304c06f8012800b0024600800505be001404486770daa19bc37a800918020564601800b00063024003800f181a3b4400882c905a2009c6098059180e01a4605819906023aec00a904c80d348fc0b840599da2038c5e7800d15e2064402d8c11086215940ec85c5183d009e76880091802058460d81591806038c5e78af1011e386c1914011800a022433786c3001230040ac8c030016000c6048007001e30340718bcf001a009c60580110121009e76e81791d7900460c5821a800b002c0018c09000e002460080e3179e01346998005005a358c60382b90115001e0068af100d201ac0338c0b182a300c0cc83011d76413409585b109b61922001c0091802063c0038c070312000c3378d51058a0712003c18f0016002460080e3179e01345778af300223034013832d000619bc33a867700b21abc36a8c050502054c0b6874b062e019c7914003831e038c5e780570112000c00340599aa21a440048c0101c62f3c00681791c02378405d4027802230340c7800b001230040718bcf004e001c0a98c051da2022433786791aa21c7402c8287182501660048c0102a63014768816118360564601818f01c62f3c0068af11c3601640498c11247e056a049c04906a600940c38195038e125c2b28dcc80b300246008153180a3b440b08c1b01c62f3c1d683b100b23042044c0091802054c6028ed102c2306c0718bcf1c46017c60893030762304c02ccdd51831001e0088c0d031e002460080e3179e01343a58d611a663f5c33786bb000e11d402f81c70712159499b4027801230040718bcf00d2019c0448c0b18063f846a24011801230040718bcf014630140a98d58801f002460080a3180a054c0538c1701c62f3c026874b1a6619bc002802f00be359c60883a708ea379c609400b801230040718bcf009a303c0af8027181a029c60b800b18120b1c6fd8c1d0022301a005c0091802038c5e78027181a028c602800f181e404c603802d00b21e7402b800b1c2d01660718bcf2026301c0168267001230040538c1702be01340ef81d724da30740cd8c0b0aee4c843398484804f003c0718bcf004e07bc0f48093180e0644604402781c62f3c0048c01181e057c01385871811009e00780e3179e009c0168090804f00246008c0f02be038c5e7804d1a66003c6078009180201a4001800b1816009c60381930126385c02c409381c62f3c0ef81e903ae302202cc0e300ae2f3a013cc0f01c62f3c00580091802057c16080aa801f303c0078c09004e0164608800d00d2302c0cc806b182a464c603800b05720024600815f01c62f3c0498c0d01573504355927c8127002407180a302090166013800b00060ae40048c0102be038c5e78093181a029c60b83ad10d20162049c02700ce300c00582b9001230040af80e3179e00340498ed1180a0ccc6a080e10d3204b437480e881270ae40048c011f7a038c5e7866f03e60172013c2b9001230040af80e3179e01343a58d610d5235ac01380091802) (ReplayFast.packedGroup 6 0xc444724787818604a223fc61f0886141431a91eb08fd1dbe282842701191cfe26183948e7b033c06b80248e7703ac88d440b8a9e102a339c32f0ce51c7630c90168e3713bc56347198796348a38bc3dd26691c26167832a8e0f13ec77546ff8a9e4a8237dc29124c51bde261929e8deb18bc92746e98b6a47b2373c4f71f011b762778e5e8db716b471546d188964a522fcc6170bf11b361898e3c8d8f013c7f846c384de35c211bc637046d1b06157911e86bb0d4c1ae84708d7b011468846bb89ee1502358c04503751ab6021835507e60e0232ec605202902ae0558beb07520e941d08be8815702ac32e83af07562fba32ecc8107622f9a055c0ab190510b62a284b10cc510ae31d8da888430dcc25d92a2846b184c25d823487df184c3d28d1f0ea617a47b24339897e44ac3a187450ea21e4c6688f64846b11043c490430e6e08d4267432192de0ce44a2861f0856256425a83ef0642240485e850308590ce64b783211202108448a82e311a640d419c896d0cba0a64194903b12de10ac4ac84bf067225b41f7861321b2249c34bc5b31a1119764b7832112020c3477488ea8bef17dc17c442188562564629896712de18ac328850307de362c48a43ef922a10ac4ac865d126e25841f78321120205ac400833912da25bc1b784210d5a249c2118697066e1a32210c9610cba24dc1b7896f07de0c84480842b12b205ac40082392076108434646ad8b660dbc0b28eb7010a03241498e0704ba1c9439381a50eaa1e6466885608d1b461c0c5465d92c20fbc1908901085625640b58801067225b44b7861909fa342c4a2861f0cba245431a87910d0e37b449346878ea2184c7b285ef1a25166629384cf083a0ee491343ef86422404215895902d620044b784b509763a5a19cc42b12b242342e2896f0856256419c89370976184c19089010d1a0fbc19a833b1a290fbe34389670b8a25bc2158959067224dc25d86130642240481a82e311a6074c1f786350c3e251490088eb061a3a5448a43ef92c225bc2158959067224dc25d87910f2e408c33489270ba610744b085c512de10ac4ac8339126e12ec19085991d120fbc82a468d8b8a10ac4b78613064224044428421189d1a1e4b7842b12b20ce449b84bb19a61e4434689148ceb10fc31f45c592de10ac4ac8339126e12ec2f385f122e240ec77c863501921e643a4868706422404215895902ca05ac7d98800867325bc309842b12b20c844808339128a112c2618d0b100241540b585c5124e109c32d91711a1a140c87e90468cb714642778fdf21a6397a2e2c44b12de184c215895907be245425f84290cb6179c68a433992de10ac4ac8321120212d430f86350f2e1e6433487490d6220042e28927084e1ab429685d320760ce468f45c5885625644b784b50c3e18d43cc87490d6220044b786350f321d243cb86690856256419089010b8a19d2358c42b12b225bc25a8321120205ac34346af84e610742e946ad92de187c2158959096a18d43cc8749084e33e429389510a061ed2355d1dd194d1a7e2a291d70bca3cd234bc36b0856256419089010be245c481d919508ba0ee43908743225614b4281816b1d462002341c5b51c1119d62968cb502ca2bdc4424673963e08e2190c32112dd142e68984290e863d042934321864225142158959096a187c34b86750bfe1a7c81d850b124e13c4339450b88562564341896d084e142a339c6731a3d1a7e306860522a6137c67946978642251430f842b12b21a0c4b689510a0a41ca33ac69f0642251430f842b12b212d431a87910f321b743a485270a06142c49384f10c9a19d42fd86728a1710ac4ac868312da0c844a284b50c3e18d43cc87490a4e140c285850d0a5a1e5c33487910c260cb43ea87d702c6174c13286968d3f10ac4ac8683211a25b234bc74b0ca61aa419288eb243e05b233ad01f11a6194c2728319064a3ddc47543218cea1a5c425832110021a6614a8d5a8d2f407c83f468d9ec62582190c68d06421664341896d0856256448a84290e861e4429385031ece234c76a896e8d1b18ac0969021205d1a1e846852c8d0719d4341903b06870c9414d83428d0725bc34389450c3e1a0c68f468792de1a0c34383218c5645c4190903a8d1705e487c46879a3e188480f88d28d0b187468f46758cea2452341c42b0842413c3418325205d1a0e215842102ea395233cc325209d19d62158959097e25ba339c42b19b61082331c4851c4919762158fc90841196e1b289610b8f347c31a85ef1ee91716215908d12b1170e0ea81a28b43110c68c4599a4462582215c42b12dd15ee24290708aeb13e474e442b8aea40d42bd817700c610ac49b84c70a230354087442b885615ec2ba90350a2a018c0bb851112a2145c4a284430c3e45c430984b11cd2344c06487911cae043a2c3c4c71cb115ee2ba890105c6234c316842b0a2a15ec215851512a2200428b89450886187c28188eb0226134439989150f2643222bfc62d0af7450c1568329213d15d6288842b0a2a254428b8945088645c430985030aea20042bb878911d61cdc192902109a2181c84c45778226197a2bac1771cee0d2419382952065144628881770aea456c1a488eb051e0c3c442457592020c3417188eb23de234a2b5c3290c9d144682a902f0943456c05192a6893b0e7c796449789f2))) (q (q (ReplayFast.packedGroup 6 0x3cac08c8f1104d6289c4d88a191126288c187861d1a3e062c2588a1f0f5a286a135cf111e560df408c85c90802163438b89090b2a0464220837318e20f846248c870776226c17a85ab1926150c2aa826b1a860e5c642856709b6104244dc373138626f430e8421085a26e428b89b48e2f04644dd8a2f1136298c52e830f0e171874609818b0dfb28f43d68a528d430c34667469d8232333a2e4c9b7149228ac525889711760c3c66744db8dfa172226cc37317321922254c373199d0f261e486430b624a04315862907ad0f866488c87099a31221ebc9191212244c1368911085a242a1e4c6490bfa168a1e3c4ef0c323a82181c2251d6a00420afc15f060249820afc5af079e169a0aec4f119b5003e27883cf001e384427341199b32057c6ba8d670c6e18ec31c83d702ba0c0c28c84c9145a12a427884d909ae0df48a18b3b175a2e5c6f5834f165e02cc0ac81190d421c2c38b83c7176a0f8404d8b0e871b28dc50e8a6282bb0f5c0af8d751ace18dc31c84a909e20df40ae851909b2135c2648a2d22862eb45cb834f16661b6c6f98bc5073632c420a8ba316d60f246de838c82bb0f5c0af8d7502ba106e3498a2c82bb12a46b387f91ee6057c6ba84f106fa191c1eb863b0c722dbc349864d268a13243018e9f09b62c6c5cb8bbd178a3d745d18b3b083632c41a680af02ba2dac1c6869d023112a61eb815f1aea12a42558a2d08a614647ef84e306b63dcc1cb44a987ae057c6ba84a90a3213245648ea11667057c1eb84c9171e18a46c1864e895312a432685fb1d4112a61eb815f1aea35cc2548629166512a62c68b8f1792132431582db09523dac21d80fb17722d2c291916a971f16345e04b6f87ae3dcc0af858d178213243158b339b0619421f3c6031ab10f5e6ba85150605057e48c8d7311e224446ba8d99089a13bc0af847106ca3a3425583e71226153c1eb43e78bde3dd466943d79ace35d422686190c52183c156912e860b370c30743039b06194a0afcd7509de113430c8d6701ae057c28c84c324b63f7c36e86951d3e0acc1eb427189de1454263853882bf35d4277844d1b32367c2748d751b322fa46b3844d0c32367c0af860f060616aa0afcd751b3e1b745f480d71ace048427786190c0e18b4314864b1bd60e6c18285a31d42089c65883e719b200945e68b6f171e2ccc5d3834b04e2057c2b48c1a9b3f35d406b8d6707a21cf48b082271b060c126ccc637064136462618e8c9b0b060490e4d839ae6360c4784d0fa436343c7574d839ace0ca48164d8186c2168a6bec55507a535d631c890c9ae712846b34d718b5a176a6b6c3271df535ae28a853a9acf18ec46d4d6589e236ea6b1c3150cbd332e31c8cca9ac30de41ef4aa58a9a2a926aec6291ab314543264d578bce17c477c4c3986de30e26a6c36519c135163cc87491e8233020f0c1e115ad350618885769a7b3a8411c457b86de15142bd4d3589de3a1a698c4cb07a5348e31c87a49a37021406f4d11861a1f4a678c61721b530ee16082bf18752bce5798c6499db153c8514ceb89623892671c22706113356023919e99a316c473c8e7a999f185484b40938c52024c1ca85889993187c91b4cc586da4b8a657c295194532ae5f98bf924623262653c28f194705fc1a44c9783f24b5a3f3c30f06221f9a641c3b9195d30ae1b6924697e730ac84d8bf2826b3b0409a4c81834a3bd2628cef109a5107e2de841f0b9d313e27e84728173186405c84650d7930fe30c8a2d177d090e36582428a4b31442928ca2983b051c11c812a8afb0d4c1cb803d06a60e0c2be92bf072a112c2619019019e349c012442f991a326c1cf8ca080eb01d421741f783ee4bc226ec4dd22a11a0631984a51b66183460e40758d0201d260fccb708e130768d492149837014c20c8d7498331cf423740c7824e031a16ac61f05a911ee6a0847b1da5305e2a685bb1f39305631c9096982712c43424c118fde391c6909037044a0b8c8a087ea981f23cc18a87f2981b0db48d84c0b86222012604c063030202a2603c4390bb92ad628a8fff0ca52a5e54b8ac1156a12b45534c058b62155c601c2230b4930061128caa97e3116c0634beb83fe48f42bc802303b12a1e17f912494eb288c53a836f150d2fa62aa85570e792f9e40083d301de15547c685a505fa44da5edccfb233239d25e7c61d18c52d1e19283048a43324c6388597190d147e2908c4d0a3e2a82579c2c5187d14862908aa095e302842ee4aef819a051a563c453094529de323876a946b39948294a059f2e3a9c893846c92db181c305858092cf15147b249618446155c90549598c5a145432849518a06439c1f2494580c6082249bc6050c99249e98f8588922b073c107490186de17e2471c6390c76238a475c615243d2216214891890d315dc2f58d1e8d9f109c2e946659faa1b3c3324867889601ac26186f70e7a0d4c23548658a06486a42fc58b19e9216e2ee858c90b3184c87548578852419a425c021003a036a371c6e324e92006677915109491f7e0248ce48faf06bc0d880248fab112c75547d3863649d2134caf90e86185c1b58423097209a429681371ea91ed682c88f28f6725543fe816b11f91ec622985191f9e18ac70f84a28f5f12a42458e1f1d511ea630386010c1a4cfa3cec8cd097e230a3c5c78b0ff51e5609184e88f17) (ReplayFast.packedGroup 6 0x145c21c8185098a14fa05fc91108020e2c05f8a33146e28c430e901f13060a841eb84431452386418c866d112a48ac657859087af151c1de81190ed21b5c3b387550b3a3c747588215112a069437d40bf817e0bd6536854708820dcc08c8f6d058e1d3c30d862d0cc20a844c840bf888202fc8d982c7096218b431582f5147d02fe1b9811914ca151430e842d1a86108452082a114ae02fc4c6438b8b5a0a6c6b885dd1cce164217ac3730232151430e842d1a861084150898905db1eb44c242358046442a059c2a7080204640598a49145629444f2830d0f4a1c8c02c8a39117604643d68a4702b312ec34640b3854e0bb4059890902b23dcc28182351b1a27b211acf730a060dcc1868d8d1ee6140c08c8a6d046a410c52b8e49152905661b9840102b227bc4f689eb179e0bc64fd87ad20d10566186844106e604640ac83bd0a8e36347b685030e9e1d54326872f0eb6186c8c4859d05ea1b5a0acc119212e2992059c90901260bb41be837308820bc42b286290a9e3dcc36d8c5309b2140c1e983b919de0bbc2c584cf0042428c956812b06561ccc3848b9b164e2e4459b82b90e461064059815908f63faa178c2ed06e60bc44f789eb0c3a10b44f184210f5a279a178c2a708020bc2199c5ad0bb2029c6b842f1861a0dcc08c87a520861d4c79a8fb70bd229a421084b108162952176c2a70126100408c8a2f14c627a4220830d05da297c1de9147199a140c7b98a5d0c3a15346d2908e85db298c18684410b5a0aa41768a5d1ee61b6c629850307720c642678d051a010bb630e82ec8553298c83182a885db0c3408c8d130f22046431a818b055312c437e42a7937626cc4db89c306e60a9c4d9901f09b625d47f587270f323b52153c9b713660dcc26d90bb208509ae1478d5a8127024c48340c58a8e16ec30e8f3f0ada45cc17182e705520a9c35f8d3a81272424200809306fa0314135891106e618a41768a51149a43ac7b6830d0eae2794393833300b2261c51c86210842392452342ed8802024c1be80c5122218a419082c79e823632135c9bf137626dc4e1844109b646ca062c58d058e0bc41b980c514d629bc533842d179e290c3d690a0818b0dcc0628a4b149a16ec64940c586e60314220826b14ca29a46c691b321d612ec28184ab0622295424b881e84d711041b98fb705da31241358d391881031608c838b0d4203144f2438b94ca27ac18690ea818b046435089ed077a0312178ca4914be298c5308a5d08820ef42dd8e450a9a305c1c590930956418c2818113083a294c37c881c858f26fc4dd89b7138226f41de8373018b16ec74d4093812603142a786290c9a3e5c0958ecb0042183c1e986430b4504a68c88008818b241c484809311b6163469c811106fa24441b98b9918820bc41638a4b14d209ac79a85430bd2108452a84f902521e1c06290c507ad0bc669c837318820dcc5cc811102320b1c5258a69088209ac79a85e9084229541788ef70962102e3d68a3e85e30c3c32485b111390b1e1b981111f6e1d543cb826b14a210b466984bb05e228e2135c7570e4e1d3c39784411c6a3fac2688461077611e40b091f10d361bac2878edf0a3a10ec645409384d6183430486050bfe0b1c26c82ef081616247b98e050922024a26dc9b3139212c43d689b489b3375c37f8cef08150b1e483890904d61824163864707c3168c177c60509ba1932163c26b0b1a0b1c2ff843d06fa100426c837307c2312426d811905de29a477b84b1097628fc7818a5489b7046426d8ccf13d5136e08c86a11dee292c53484b10976044c51f8a551cd6207a26cce370e2d0f862c68401061e42ec32485b10e2e22741b982ef85da3122163c9bb1366270c4de83730c3a10b421089b50f5a26e2135c26b0c8a191c16386290a9e38ac307864f0b4a33bc74092ad2502428c64b81d303fa0cac26c90770a010b1e483826b121216341be840102320b1c1dc8cef07c20dcc62485670b9211041b984db0226167c17682ee87c3100408c8a491376298c52e844107c21a146098ccb095628f4281900087c329745308a630622207427c8a53084e12ec67c8cd3147a18ac6a242c78b1a0df420082c706e631241f08a4f0b9327045378a6702261874411842109f229621f0c37302320f842b3c9b714a2292c30e8ccf08420c4452384f910310f861b98c49190e11041f084cd1136044c2b382ed0b3f207c27c843b14aa109c64542ed823215147db8ccf05da1d3a2b3c37302320bbc534881f13d613e4186823514a90bbe08c8fb70d421d542b3924513dd0bb608c82ef05da198463e861d0c4a0c9c4c8456793f613e440742c78b1a046452489bb14c6297416384f9103a0c4460987ad14790b1e530843b14a6109c25d8c9f1896334c26687990e923302135c90704d633bc1638dd70b26153c67790a303a618a43278caf06551366314864f1a560caa163c26b19de0b1c5248a2b14a2292c45d842d0c3a28e421082f18f5a291a163c90909b216341be84010232110417889c114de299c53082c70c3a15146248c7105ea350a178c44109b216341dc837d080204644888373189231c426d82f10f4e1a7452a87892086332c38a84ab12a1136e1b989c3137a226c2168fb7136a1d5c31591e7093d13662cf89090b1a0df426c891088230c3c186888c87930a54695426b8792)) (q (ReplayFast.packedGroup 6 0x106c48888db0012124417c84db0a061464516854d1212243c80f927b0c6a1e443cc8e890e920d94293841d217e3ee416b44dba1163d9c26d86930a99136e48484db0c42230a26dc90f0c6a42fc16b85b709d50be624880090836236c26d82f90a32143c28c854d823214e668f861f1215143e1868411062227844f389e30b6e203c21f861f010a18fc31a44db93f60b8c26d42f98922002420d840105f2236a275c0850f2218fc3a88e890be60d942af8fb9034a029c12e42f985f236bc51642f9a17613c4178861b0bda187c328831902321e7c6bf82f902223f3c48544918012106c28a86e7092112560c1921c89232424004849109623564316862b20d20b8c4c24491801242ec08c8d1f0c36356220dc90906fa0024248843b092a289c537838d14b6109c275841b191113ae34984c8892b124448880090836031448344918922002428a849514de3d9c4c782e5195e218a24ac009092213ac25585151ece24442008495092e289c1c681191dee1e942f987531e69125e08c87a51a3e1d4c24b44eb89da145429c44978bd2188479a8980892b0024248891111b60c4448c8515092a12ac25887ad092e205a24ac5151ece03144c088150c4205f43e68635083a1e5c3348494818b0dcc062809289232424488847b092213ac5128a6f14b2428420544eb91b60c34004840102321e943cf87231afe143c513838d14b61e9c21391d70772291487784530a322094275906702221f4c26d450f823210043d2875305c6136c68f85e904da157226dc4ab145a0c8c4cb449193be27bc4fd840b13cd11ee0048911080242ec2488515023211ec4ef8373212e3dcc4f5447b88f613463168d588923002428a88db02320e344f786a11ee629a223dc11905c61e94391898100b21a4c4c2447986763fea218c515030610c2205c373084203162f485eb1e621572049d0231dfd0026062809300120bbe2d9843705dd0f5e27f807b23ed0bc608c8d1e85df0a6c2ee42ed82fe3952062c0c5121106663cf8d7f02263dcc6298503063217dc6b140c58802236c0cc82ef08220f5c17680c50e222942062c919088228b431581190976031440d42ed8822100408c82ed14a2279444b8a47103214f40b5879105e2345a176c41108020464220840b13de2234407853d0aee1e4428182ec88172464220841102321e943c487930e92334c171840b085a140c90d87f0885b3dcc326862d1315102e08c881b14aa46442bb43d7921a024c00488db05de0664200908b08222464220811920861e7c3d2878906ca1cbc3c9874919a616cc487891323221662177c19911b6024c85d890d21161004177438b85261a5a177c38b09fe0bba1c5c4410232410c3cf8e6906ca1cbc06482ef05f7021479c814d077244e2178c50319a63dcc52542ed9ee6334c4f5419991b60024049840105da066417882fb12190bc620884f7086616cc17884ab0a82025c7bc42fb89ee10cc17d84ab0ed50bee2088119088210cc2d98ef706ca489c1dc8ccb0a06437a0ccc4330b663ff43d685d90bba0e5414c859103320bd62a7921885db024c176800885e32434177c441023224643f88af91a821e442818cd31ee6244a176c4330b660bea16bc30f10e90aa66e292188487090c78440099212246400482a9203e046446186210316347c48784b125910aa600488db121a0c441878093088221d43f885b7010a2c7c2fd90b7121e422c31f86350c42193c19388c2801324244868009123104a62db808504b5002600488f081c719a48e885d08013002448b40c582521932004c8db061a100404980e3122211041ed81190f06344c36486ed225e18b406285b705523e6432683190a060024665841506421f1443a90eb0b7e165c13e9221048a0dd433d42a9823210043bd8874818b046418687830ec61d8422083210f8a1f1c875836906ea031448982ed1a3e0aa42f6861f23fe21d448581d30cda0c6465242a9864246e40d281190c821b9468f85ed0c3e47fc48581d3194a0efc18c87a905f2096c08980850fe104a6281857681c7243420080930252236c15490bb05de246422085af08020bc484581190c821b9468f85ed0c3e47fc485891303a603bc2a780e305ad0bc67fe862d0b5e13dc3268503086a332c1dc841307f90bbe85d89190232344c3c88cd305db12c4964908a855311042d78119055242ec68986410f221b9417682ef13de1884178863485df32cc10a82e3256629a2176c98b1c560ee48c88cca8553110408c854505520a8431290bb198d0aa608c897b13220c3430e818b1a3e262425882ec825329244dd89e9061a0bbc52e82a90b5e110408c81291cd2410c088811301920d9440e84ff23020522177c9bb061a298c08c870a8487090c3ac42c788720bea153c1a105de4a0211acdf31afa3d72049c093120d02fe18791f4816718a42d6854f0db6136467783d30b16428c90c801d05264bb46d585dc8127024c20082a70166244405f8629203e08d41638a4d1456294445d89870a8e0a8431081190842350c523843f1c9228e2163cc530632407c1638a3313060a8414d866d112a16d4726809b0dd2353c12c42c785ea407c31482c7131a18842108a571c9210e454a829b1c9a177c8db889f0b1606a443042358a9e1b6c677823507a502fe48880bf1456294445d8a4b0c3a10b42108a39148e) (q (ReplayFast.packedGroup 6 0xca47d1481b823a2fc240cc619222e372240bc31511f9205631b89d6901f1244478480b862a2be2404cd4d1d55200e22a90cc8fcf0a541a447d389821f523e6c31724451f1e2898ac68f8b0c3c91147b987a2168a3d0c5b5051a095a35fc08509fe052a1cece8b073916ae35f80850b5515d61448d2a82fb05f42ba42fb89fe0bea374c259032a1b5e02081b88a9b185478742a78b5a0a9a23dc5ad1c32193c32986070c06360418344119232002480f8410885b3c74190441180121f1c46142f19ae202cc2c842a98b5a18a42a782a90db50026004891884ab1a0c12a40098a9a002212ac61909fa34f2004c00911e1066628d8f728013244400482550822184c08c86e908f6243c43a88db05e21fc40cc853d0e861e4434986d708590bc6685890b0dae187c178456d8b1616cc67a447b801238a42b6847a8dd324440048255082216d434187b90fe2236c88e81998232184c4878d130f221e0c3aa86410d4e06644868cd31f6e1e8437484ab06ca03247414199823206623dcc00904aa1a0c714847b898e050430987f10f72236a0ccc90d0332244a208c4110d0611ea153c2a704690d0614a834084ab246412a87c50f8f0b94657883a8f8b095480f88c28f3718a4810425584aa15368f786fa84ab095447844018896433212ac919122e002412a84010fe224443e2861508f6046437d890f02d61534736879b0a0613ec8be8d0c8a9b002412a840112221f1436b854c8f8b050446d87f11c5218543dcc1190df62434485862d0226110c7a08d628f3718640728eee828313d42268e8d24be14540a0440191e212ac12a80090fe2130c20089188a9b095423d854c8ed703a4012447b901611ec4d345399ffa0e546eb425584aa14e48ad81750a7116ae27e8e8d08da114489f42558a72002412a83fb81aa13f430c864907f613f4226845102ea04ac0a443fb89fa4a3c1fd8d8684ab14e400484fd0c32192412a85b901aa13f40ba814f0ed61814301928f1ba61ab411485aa8ed713f40ba8149240a13f40ba814f0c3219249478dd324ee010c6e180990c1e0d1c19382b68d7f13f4746846d08e6114422786be84ab002406a8539001213f430c864902ea053c12a83488e2f029c6bb4709851e35da0bdc17b0ed51a6e25a8f7a8a73002434d85390e2e1e1c11c87091a16035427e87b913de278c3cd89e713ca187c2828635217a1e440b287311c751ee638b80090f0e342c8e086e88a73245c478871700121e1c27e80d51a16046429c84ab1cb23a34627844f0702010c85c91c1029e059436b8a2714b6291491d8a508f5f141468645398e2e002468591c10a711e1e06a876f89fa05dc263876b829e026c2a04717922e002406a871702e63ada38bc0090d361c2c06a8d0b0c321c4438b84ab1cb2313c302860d08a2113c1b28dd3070211dc02181710dae289c52d8a51148a1dbc536471792320024685870b121e242c8be8cf912191c4627e811f1e323344813470b81aa13f40bb8bf68e130f3c78c46af8d5e3ee237ed27107011bee81688f08df3398c00646eb879e001234dc0091a1642ec34d86e98232246448586d71ef514e608c8539123106b61ae81ac8daf45e448746bf8702010c89f469d8f72095a208c411134e0c4c444469b8ada002234bc609241d1a36105809f041d18fe304860d124d15b627e858701aa131c0bb853b1f2e0522004c0090ada0d0c004856d0c7e1a342fa8a2c8d1b00242b685f50c7e1324004856d064a193c80f860719b233cc63f8ec118860b04461468b8c0e2d1a33dc31710e918fe004856d0bef0c9479b45ed8a2a200a2b6c56d11e1172611282348adb15b4004459d9ca6089430586031be60c241b0864c8adb47bc81645678962187c04944db865237da24ac5552355124618a87f0890f0ab41948e7c8863370c7294401862a153217cc16b062a3d2a16bc5151ce909b666d832f10f905e60d291b880132424004826d09e205e426d800905f209b40bc84870862236c48c890f121642fc2484179890e0be413685b3001213c416b851921de3dcc1e58e9f086e05e403d83f51fbe372c0a742d7801209b417c84870b6615b41c5843111b61004516891112320b5c08c87a50f26334c24a856689b714647b984da885b219421645679476295c44c8a550c3e377c67a858b10b9125e2d9818f05263422243c00904da0be485d84870d26246448784959216124608c861f0315063e2d983cf0342063a243c5150922121a136c90900121a4c24a85c90b3a09b446d8401145a17b42fb8497144e29148f98a6c892f04643d284970f260c9c62985668bef04641888825102a205c410901f087e016430f854710121c7c15086608bdb0464531881d199228f224ac26d05f2125400445c98b3a09b41be82f911b6002420085ad203e1a4c24a8a2d0992244417687e70b92125c513838d114220940378c288b93026c2cfc0990bb9125621c84948b3b09b434582f88adb13cc2d68ea10bf617f432685a309c20a6c0bc814b01361772216ccd305c610b22b3ccd31446102c52a447b861a0c44407426d801211ec3498a2d217609b2287c6530c9a1814301862d09ca3af47ae44db8c561ebc3d8426d84da136a275c5151a39136e08c8ef7087e242a248c5151ab20f9c32986050c5a3d7475e925e8837107465a42c38a8a188c16142f99232) (ReplayFast.packedGroup 6 0x478a466d33f02510f2e4c28fcf0796047401247118c5a074c2c585828ccf18ec7494017802e40f2168ca371181005e85682d12162199c00b861311aa438c4f087110cce131427b80171cc223324f0c8c90c3e293a46ad0ad06e6470c8e98757119a1c9c0bb84f900b21bee77e88c885a342b400b866705a2233431b861323a6344c1b287910fa6232430f8635096e1bea168c4c71a1603544648c4f05a21bea388cf330df5199e38890b10cce42b44fd86fa8e2345ac50090ad0e22005c31b88d523a6347c1b2861f14a6232246ac71109f6186466d87ec919b28e446047118c6e005c30989e10e2228e451747118e2245ac87190ad081642c2388c9e1002e18dc3098d0b01aa291c34187110f4a1e4c464916f195a18d2388c30d1192233446288d5117e1c442138a251195291e31b8613146e28be3c1875521c642b469686fa93c3005c46047b1884e32d2117c7910f261d44117441f89da35aa00bc01720790f0621381631ff633042e9926504ca055c6a4401785c6005a0e6c4f10f61062e1b28a46802f0f0400b81cd03161eb4517418b8782005c27f8e6b002e342c0e686370c421fb40c5439d82e62fda0e6c3c1002e29443d6862113c2107c82f8a4d0986112c27d846d13620e740e64a538986112c1ef4a51802e188468590b121e6293e94b86fa945f34844f0ca2f0c42130c22584fb08d60d944f04a4da0b64a5c4074a2f8c6e18840c5439d89f6112c23583650c420e744f0d16b21e61bec25f8c628317062c8b543c185c644341e0862121e6278485884bd0df52786631809306da27821e0c3c11c52005a1e0c3c122d6280625f86fa8ccf45ac25d90b088430a4c95743c1878218848b590f32162108487143c18c42199c00b8d0b0c4218d43c887510781005e17180169393247425b8906936729cc25a8a7090cb272449684b51261198625b84108b7f03540e6873c86cf0a642ee40e386ca34d2044c9b30c1d005e310801721e642c494b88f0802f43cc3e087c311ee02243f782e501c613d426386370c42184c37d84b7143a330c31a836506da0dc41b387910f1e11ac886875110ca16fc0c382a50f9a005a2dfc6370a8e15748258660883f205c40940e38112188450082e522d61bec3f788f721e6184c31a8791149a21cc3cc87490f2e19a43a887c10f8634b4517910d208a16dc2148d29083e038c2e9852d0a1a16fc6b44a4d8c6e14f2517c6350f221d4431b8d2d1ede1f3488690b110e613ec89043c1901e28bc82e41cd856608840e6830881130f0431088f711e243cc25b9297216203542638089189d292e1b68c6294933dc46274a47834a1aba0c5c18b21610f0650086210782199e31a87910c6e199a3e7c5050b311d962268a9a8783188431a87910eca1d44879854719863db40d2836507821f3c37d8d2d221929161b291d294870c543fd4a418146346a51fc4231251001e7dc91cd000d28ee41c81a910e51abe3578d1a94730c543f54a37862621ba519c42900d128c67ef8e9f130928be6968c0e945710a45414a298b76038a1e0c3c121e512762dd849d00d11fb63f68d208a23131c288440b8976102a136c4ff04d911fe25a847e944b12d467c49b38c0e26ca2e2c6370b891ea617e87a88e0f113c38345778c7615da072c61901c908be30a822e850f18e41434a238c664952131c04d1a6507ce0f98262943f18dc785428589e20a12467c5b1119d287625b8db6943742744b54a198c462a921e0c3c109191f3e09487cf1e7115261b385490ab927ee94b85eb221d27be25e84108c7f181431f49ed897a12dc4ca49eb8b6e01f495849e7991231d42e68c8e91430f5445049b38c1a26cc92f49e580c60604808437f8c1e0d5c232837e93a3020402542d1896e0b420a0c14113a1278e17288d493bf21e418988f48fdb08e424641d183a21fb24ebc903061a23b2485c90b11f925e631d863712f121c628b853e8fdb08840d147e590e21f9418787ec939312ec8c149c38306043a4e0d2f7042126fe3109108937b061487c499b8c3a266a4ddc8bf061e21ba246c48d23fa21ca438c317062221c24cdc61f0c42266a4dcc09704b126de4508e8c936b16dc70549b38a2a2a1c328413589fa342c06a8175029e04d40a444018c3210024d8c4c3089613ec6b089a78e7a01aa4cbc17714ee026c71347f18a2e1b9a33dc67b0fe111762f8845c932340242c0498f82fe43e24c6c4f5098e4ad24c5c61f0c3a250a4c4c28b130f018c1094041808201140a7445782e6053a078c45701e1261628c8e2092f732dc4bd498383063a724c0c0f70cb925ee39e8fc492eb12ec2588a7a81e318cc078495182d64672493c03d0215242e18688e692130a347ed48158c76205245dc023045106860d085a68183131c0c180c08e7f0d7439f48a1889a13bc3ca80b709d1227e65b860e913b20dc18788309137010c0a748998c32113430748979076009244ac619196e478a449c0fb05b9223618688de8d2b20ec34a488989f62194236846b06f21cf2432c4fb089e32dc39e837b08e5218e2a986090aa21cf423646d784ae1b5c12c486182e6034c082485d8b6643da3eac6d10fa920ee949846c904b191c2ed48238da213043eac3810fa9160e2c085830aa20e52410c31521051be606a86f89033113440c451182ee14423e2c63b0f89207e1589212903b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbc68f467b917e0c443f545298cf61f94192902122b6186c0b286350f321d2432985030a521fea6c2c62b18f1360e31d8a949b0312fc2084d6982ce35a26bec929124a16b46be4b2f8bce18d43c8868702310fbe1f7836d165d35f62c58e8499ef184c7a58ffb0bce33da618cd05045e104431a85e707dd27be4f78183186135e61b7866a9aef110c2bb4d7399e624424f7c1831ae627ba6bacdd3056d31fe622883f107a45bc04984b110820b9446449ef8792311441f883d13de031241ecc7f107935ce26380c1014238a48084d6b99e610426b3c0c1098e060c3d68d63814240426b0c28f1a55127624e8d2d1249353e3d6906e938f18d468f87910c7218ec4e78f61138d31ae3148c6a934716b44d141d1835e0742541c44d15051d96277876481e3008407845c38aa6170a6a6c54f1d99352630c91629a8b113c6b042c78b6a0b1a64bcc970b2505ee27c817a9a8718e46b14c158c2a3052161c615058515de188857681cb130c07246a18c761a826a0c7b51255147e281851e843f187c10f4d3b9c563cac32192809a733a64326487f9a7224a243bc87f10ee102c43c4d3992b6102c49c4d33a3120c82682c36d082133160378cc49a0336e47c5466b897a19aa67cc6f70af20efa647c165191d33ce25e836b08b932f606a8c4e939301fc8fc489b81a6226a450d23523611dd68b88d1f0afe41820a0c8a1028241844c58613197a1e0c3b18669064241d43ba89c8997b050465e4ad386522b4c2bf4cdf8e7a34d266cc44b09863062664c4f51ddd331e81a863718a232f68308d1e98a318b41948c5122811176309845d0f2218d42f3918688bb1c8422e4cad9b32347a654cd211a3d327607784c5021519562d184dd0ca926de43c8e2510f522864db8e8d1d4a0d544504c9589fa006406c913e992713f48a44c8f821e4ba408245c3855e170a593c101164d322666b929c93c7342c63c49778c7218ec4bb48df93c621323fac7f5243e237a63ecc7d0c72238c4978d8f1f85321e83c8024908b41f44224c85a3f60b943ce4c7f85ca231223dc32508f5243e43a84bf10fd2386212917d121d236e46d84b711c131f62558183083d245e4ad84bf122d1f663ec89208cf719ec25f87fb8ff60c5c43f490d922612fc4ab477598fa24343ba891298fb12dc2128069128531e678a84bf22f11df63be8f16821302740844c758c7224ba22ec45d1a2531ce778869c85eb16b417a4c718256462a635c54f1d9a31aa2b8c54f1d9a15c22cdc54f0b353126624860e98d7153c621860e8ae3310c2b84c67886a2f1404b86ba9893068c65b4c439ee613747954b8f971e37ca614c4c31d052976208839714b9306e31482d98a9e0b622b8c54f0dfe15c48514c178146051a609c6471c552ffe0ca8e0c97fb16ec1de909297f710a48824bf78b5a17725fac5911ae12fc60cb841097df3d94208445f8c261e9468f87230bd6187c310845f132912b62568a849347193c3298603245125f61b9909692e725f491989728c472fbc4ce862313452fbe312862715652f86457806f14fd2f3e55d882d02d6284a256c4ad14fd2f3665b8fc4979310a41434bc5886a337a1b3c5b3086e0d9a5e0c36f08212ef62208cca94571094515438d95120e325d6c6151b4527561de8ff4901b26b44ea816b101926ae31c863b135526be1be8411145a132421d89ae93bb18ec31b89dc8b4b16946be85a6894f145c26284a6974729742084b97859e04323dccdc30f7200925c7c4d70c992dbe051820896d7150c5874b4b81360ff255fc629146b0cac32742d78b5e18a40028dc505e9003e28a83e705ae003c8654a178b5e32f2417c5af1c1514d650b882f0a6a28d455f4b4786ca1aba3bdc3130ef507462a981d0967701bc3c04b379d3e168a29aca17062a20ba1f8c5350a5e0fc42714a6788da181488849af94ce2a24644488b935e222a599c02903e52b1e04f8ac6965f179c2e34a7b80c208224d7c30f062626ba445c88b061a22420dbc555036e29ea593c09524192c6e031810e95f302ac102842e953b4b0c54e92c49547018c0c0810c885f10bc5518c8b074a3212551c3ab074232622f4c7250e4e1d543cc86350bd21572544caf915122a8a587c5af0b452a261b5836f15112be61b6836f14f1289e6548a26958f08142ed4aa58b1a270254dc545152b18546bc4a83804213bc1e8879493a718e431d89d2939f18e431d89ce94f70f346fa4a7398f2079c63347d59c0a12923e9c36d06de29ca260c4c10fa60d4c3ea4a77842615e410440cb99522a3c2118ac0815f02bc0654247862e01bc1234a5d94ba485a401c54f210e200c0124417882e10345f7471d8a9e1c7252dca5b14ee0ebc1d58bf894ef2fb41d88c8a94b7323465083ad17f5289e5378a27084e296a538c4fd09fe0df2536c4fb080929ae055841094cf32a45478aa721ba2b02532d2910b2129865fe81eb18d5297e023838294b3266c68f452194be14841d18a5894bf2fd45f0859717fd29462148a5080073c5c015800294bb3f4c7e54a59993a32542cb8c728ae715cc9564a578352090a52ac423151d29468d685d2949f0e5438c851a949b18547994a4786de46d48384a398c2e1e0c3aa836f146f15742f98ef6945f3d047d5495986522562500c4351b091d96226876506aa13a24f0c2ad0e32468a46acec72012) (ReplayFast.packedGroup 6 0x243233cc7bf012117ae1208d4f2115090625085eb0c42024433c861909f6336c3f286350f221d4434582412076347a33cc5eb0c42185431a878b0f2117ae25086790f3a17aa33dc0910b5e0b6c1e782411c561d544cd922e8bd71bec4bb867b0c2a347c2f587eb117e26fc46591910aed1bee04886fb12f219ec68f869322dd1bee33d85af05b60f3c7158a590c7622fa33cc5f7012213dc33c8183082212dc37d4679812219e43dfc435018119e633c88d30f7e25dc33d809109ee060c2088efd1a3e293430f89948cf302443ec882f0fe219e23ecc091105e1efc4bb867b08221f6451c883e8fb319ec3df89770306024427b85751dfa0b5c52c47bf8122145437347bd8b5e13ec73f89b117d2300a3dac83f097621123c5c7f51ec21042345c7e502c519e64f684108a5333ec04d8ee4898301f40b8449192fe25cc40343738656386218bc433218221720afc497037a1824301815f0c9d0c461138a90860721d443c836f136d09061e7828506ca2dac2ae41638c2a238c6894011879e0044181860902bd024604890e30122058c462862100120694188809102c609042b288c5107a24843108d7d120e4644694431186421f646614241924a151449088c50c4200240d29129120d058e04888c50c4200240d28e5d12364924483409181220b8c196801702c609048b58d871185090604882e3065a005c0b188c3065a33cc41a90b11c521d7a0b1c32d062a3042048c24121ca077c0488009034a1f043e188c10c420c448b58317208a058c33c916a862f230431080170b5a0c5c43743118482005c048831121d216c4756905b0ace1eb43af4311848200240d28ef5049312ac87287ad13c90906048800906e60c4412081b520f64a9c81082490d1509061b98311048200240d281df092214a414492a70f16419445f87bd0f7e18840b1cd8102c5124614b92a70f161f9445f84c10c4223a418bc5450921058e18b86350f2e1e64334874902c61b3c7fd926504ca35a21b9c24106e62cba33ccd8708210dce1208009034a19e414483728cf3090400481a50cf23bd4208891711c233144874679848200240d2829706e74a9c208836d1b0e338431d88e48483090418883730306456c83d43738aea17dc3f242419ace00240d28ef518fa33841b9824089b7374c92844c18b1648aa248d129082102463f787eb05ca32bc3f140098012248c04880090cf212443f9905d128225543d9861f096a1a6c85e863b0a061fe447344918cf2002482e87f30122250430f849107c3347c31c863b07c1124625b891087c325344ac88e681cb18241f04091812219e400b84db01ca002430987fd06420c54868874309822554736850322962442048c0090f6a19e4072849109b6184c3fe89550f661fcc2618e6d0a06244421184bf012234340528bb48fe7002433c90ac8f6b136c0048679098242b226dc0e500121ff449983151ae5124640b8c10838f073c1df40e58cf20024409881701ca184c8568e6d0a06130450689e9229612fc3a287490f2618d42f3878881cb19e40048813102e27f467989e8801319e40048c0f0012071c18a80e50fee136c24840e58cf200240e383151822415440780e51a5a290c3ab8423097e1d2419b852c838f19e400481c711ee203c26dc67900124184690836d143a233c82a41c78cf20024690906101ca23ec205905b119e415440784230672071c28183b9077a1b7447c40e58cf200243fd84db20c100263da800901ca1fec63c862d10221fcc490891d02d6187c7a090bc902319e400488f28f6b002407287fb0c26216473685030a321ed43f989210fb2247c0b586391a2d1ed63fd86790012216473680e50a32104428187b50c2620444fa89f3097e18e468f85eb0c3a15dc4fb8e391351216600480e52116104448d84a786de1172072c00901ca1fec20884d1123a247c30f84b7207d0fbe48d89071af22472072c67900121fec26280ef0f6a145c97a8cbb094d02265168c308013022433c800901121fec0778633128639b42618c3108220db46c388590a32252c19088010c72065c072890c801331e41f78008982723ec20588f481cb304c0724943a11630c241bc8fb0d3623da2a0cd8723fd022633c87fb106e130464286790ff620dc260862d0112131c27a8009106a24f431c81970302018c4a1854103a6029c1044871898a21c241bc6790f5a363c41b892c9b1f33cc0044d6b8b620f9a230c37308c133be81a8d2d23fd32168e7883523fd130626086f687cf18b40e982d88113186422683e70111292e30c85ad223a0a9a3fdc679002e1fec69088cf20c127be2658cee91a339cc55f47fb8cf21fec8b5910d1b0e44bc33c87fb22d644346c388f090df217c47f47fb8cf21fec8868e290ebe20de2088835896e0fba3fdc679221a35ac858475f91ee0b8c4644679a03e32bc622901f195e20f433c87fb195e27bc42288df084e20d417287eb06220c5c45f886f119e0c843cd82e5137e23442dd80690ebe1de241ac9ef195e1fec41a87e30c420c4418b88371062233c1908411190a292a33cc7fb1b1e0b943f58311062e22fc33c886e9b1f32bc3fd87e306220c5c41b86791061361e25f83ee8ff7407c3fd4b2f990a30c23fdccaf107a27bc42287fb1ee6140c19c84108ebf15143a9875f201a3ac23fdd01f13de32bc4df883d190a)) (q (ReplayFast.packedGroup 6 0x19d43b582911a111dae8ff91cf0de735e485a467581120c5c17680f08843022418b8619084237bc17684111ee635048768503067110860448590862f02242c9431190ca473c87690b50c3e19d431a40f19a8243b420590b481130224210879d0b1616d426280f106223324379831700110c462628177062249640ff83be8de716d40d881f9040a0efc64e831101b5128e31984c501de32ec28b84a28843390c21086f30df70a342db8d088de70224210858d092f074c077922d0c66207c4f5876b0fad1086044879d051a162c2da80ef0df6125c208842102e601e403181a5035e07e4054825924023294916841d1ffe08c428185a307721ee437947bd86de246a379d08b1dea1bcc923861d12491bce53a87d30de60cdc6c547b986da3d642b1479d8516163404481d301de25140e99101245a06c48d1876b8726428a37dc4971a16022224bc089001206940d7820303f20814900809320c206368458ef4812703bc26186f7021a042c052873d10ce0e4c323885a811302240c6809320de1e2c0a6c093029a02141ed81df0466132458f8b0d0efa2b9a0a6c207040a346a049c0d5010a13fc0a687070c3218b4341858d03a61bec71c881f240a1f5c4664089831a125c0c68089012618c471c8d591efd1bce1b7836d13e1022637980930b1638e414584c906fa10ec63c83ef011234144f389d68de7024c0e9818d01aa13f4379873f8f3a16ae31881d3103e018480484fd01aa38e42d5873f21451bce31881d3103e162c0d781b10fae402460f8353192d0e7627e80d50739024e2c682c701250c4630088ac81271dac0498143a0de262c1f78d050255024e3b584c920de16344c583ef0126050c04489090621050e3b5858d051a262c0c681a5040a1bcc1568c01028639ea379d06f07de1bcc04983108f6b16d4316881f180a19343dc851a8ed70634341858c8df716c416c418d9c86063437d876b0f1710d4145807d18111dae8378009034a0fbc38c86f28df71bec0e98631103e38e40c6876b20de18843c5879d851608223c5c0612012428c5278f728ed741bc04183ef0e33031482d46fb831a163414686fb08220aac4c5906f06424a5c82d8cac8df7262c0c6906f001206941f786f30126416a379d06f1de906360c6858b06ea16dc33dc3e70cf6131c2688d4507b2319a33dce3907ce40ec83084110c2a31e468f88370c3e24fc4a388570fed19e630c844d0e321b0439e876a8c43418464043758012069471c9061237235ac19040838012069463c8ef48097020c06b837b00950aae21b8bf6831b1634867858d0c32063427a8fc8831b31e4004818b834a262c31a87910ea217aa058c95b128e19d449c4091927224d4758818b1f6d01664c588650c6a1e643a487970cd21e4439087510c2a0ae402c809101263a24479891d124a1f2c3e4837506d230bc21f85451d6211e43c987910f4a1e14186818d01620aaa23cc6390c76247c40e88dc812321fc48d88f508f20242269c32909a517ae75887ff1de9117e2d7913308be073209ac54f02e613fc09a445f8b5e0de41e6922688930f3401240b7810a16bc27f8a410252346c75b814b0446029c05b8f2f1f12101a188c88d11e909b608081031d6d04762268e6324c204746e181bc849316bc27f8e5b062104d61fa8449092101ee03d826b001d01ee007824900f605f42628135079231fa124c00f026a003c0ba834900f60a54422883f081620f203dc07b0c32003c13683fa80f70924007817500f5112608d80cd029104ae631832080f7003c03d85af09fe456c6dd834908921bcc09580cd257501ee87c800f08be01ec7f7445f8822003c1a4845f0c560a5446f8845145e20fa22fc0c904721f9c41f87b51aae117c44e82e5137514a627f8149240a3fb2095c1bd0255125e1448d5a89233ff4766822700490fd606991e086230f3c5544249801e09242d7807b086a0fd49048bc5008e0f341c1424990fa1b9c28a807b216d090601190b2839b0c44901409190fe1b3c48d4059927e24c402c8920801f0734007916b1b02073400b80910922188431a87910ea209041248e7309823eb450d4249839a124431086350f220b8c12487ee84830734007916b0922188431a87990e920b8c3f787910482005c0488d2110e61f342e3863906ca42942268bda8923024412081cd001e005c29485eb22d6005c33c875f0c3e18d43c887990e621d24248844d092e39d482284110a0634a2248c75f214a124492b816b0fd519e626187bc8a530734048800f22d6348433c8241002e3bd40d2867b0ebe45bc34d85c70c720d94294467b89f6186422584c300d626c4315883b17d2089c1598d27189119e60e68d2104821864007916b0122005c2d7867b12ee1a1468f869b1436186c3af92b308963bb44d8424991d62362120c1cd2162005c0488249048217ae73984c1143606947a44241839a348412045298a524292124c1cd20c242c4120cbc108b9003e0e68249039a024400b882f0122073400b800f0482429485887ad0ebe187c2f584c1034a492420845eb8c72073465442418122073400b800f0f5a1d7c30f9061207e42920e6c091048207342f590210f7e36122f5d0211a9e18ac43241cd848202442f5861909f6336c3f286790122361430c84ab0c2a31e42258a53136207341b28eed11c6474c84b83211a9a) (ReplayFast.packedGroup 6 0x264104408380b2024463c8083021204ac87691cf23fe187c05b412b89fa18c40e9881f0272082409581410146226a0a0c4fd01aa18c4804838106ba162209cc4fd01aa0254593814f1cb203e465d412b89fa03548968c4f0c1a224c95c410980b2020c27e80d50c6206d440c81d3103e38e463840839a42020a048c98b0b1a31e431a87910ea2024408481a5021643b405b91fe821713f406a810b00c22c9c5248e588217370410941098c6a1e443a88317016103c60f8877c80b3407c02c4089839e06bc10540718e4e438202cc08900b201c409c80ef01e213148ff812b216a12f41b78bbf191a042452f804700460e4c34041098212042a095c6d109ea288c0ea886681e304e403880590112050407885b7025601c4876808900b204e48ff84bf028242d44fd903501e239cc16d80cd21da47fc25f8141216a27ec81a81611bae12247b94161a3fe050485a836f21da12fc0778bbf191a0c8c2bf9061149a40d42a7859b1bae45742be92530215050687691ff0c32112c73685030d820ce44d88d40827304e42da808919e904e603891cf00b2022409c91ff02821bcc0a1c4f70c62131c431858103aa22220a0d1ff096e187c6a08567185642d40d2870b001104e603891cf23fe1bcc03891cf0c3e43b425a91ff016e050409c8a4115ed04e603891cf0c3e43b425a91ff016e13ec31a87910ea2016409c81d50286006401080cf183e0d9444a8f6d0a9e40d20a1c0590272075403880890c32473c30f90ed096a47fc05b86350f221d4429c90351eda0d943ba844d0cf2435466f414180e243b48e780590112069416a8539206904e603891cf0c3e43b425a91ff016e01643188089103e1bfc3ba84d30cf102de31a87990e921e5c33487910e1e35043438423233a0db41f58139066e019448187c1078101c602c808903a601c4146820b0362288c02c871100e301640e9808900e225b41df407180b218c40e9881f011201c405b81770e1605041fa900913fe37146728f38828302dc038870b06fa05040d880611391050602c863103a6207c0448990816f01c402c878b06e901c602c863103a6207c0448071016e05042648c3f163d05063188697225a1be46f39056816f01c463c8059011202dc264837d0522323205bc63103a6207c34b80d509fa44b46e980b70b56083a05bc6190fae06b423b407180b218c40e9881f0aca022411982b918f201c42648c3f016e31a40ef820f18c201840c480db039230dc35c86b31a7d02de0e98631011206c43eb900913fe3814156862080e301c42db867b00b101c61ba805980b21eb402c82c700b201c426891ef1efd01c64c58059011201c48e791ff096e18d43c88721016e039c1c48129216a0dbc6754129898e351424940e791fe0b9c42440b78012069418b40b19d62244a038c0b100e1012e0d8804a81631e2c02c407987be26042394071801206bc0d88071001206944c5906f0522491a038c059098e13d465b8bcd12f611ac1ac84f50c3218b41bf82ad1c6e050202cc08900b202c4685807901e2050c05880591a1601e40788085216a04b40448233016e09043ce826d23fe0e5c7d2836f17e601c45f682e72392240a05bc5b7016e04a40ec8c730f520efa03cc0e70df6016405880e70b6a077c685812d011208cc2f08ac706fa0a4403c807081cf077c02c80b11a16022411980e707b602148458b1f177e2c44136877d15d5033604284ff07ae033422b40e780b202c46858089211610ec1be80ef08ea0ae42088291191a310464582fb01ce324475f80631955039e0b0840d1fb2039a17dc42910fd0a462088d050f79076673e8ca5055e0762058c05901620a442db82fb240234bc63942fb81620164148818b216a47fc1b790ed0976418422e429181e20024261879c816302244c4805905220b7c2bf90611902022402c80b121150a4604480590162422c00481a51dea1c6460740b18316002405881af051a2094433418b89f63bba058c6f70986112c30c80ef0c6600240d781b110ce191c27788010afe031c208828b06a60d7c21d8a5b012a09642d1933e80b3016405885b503160a44078808506210a460c586830161062e02c90ed239e12d44c586350f221d4404880b10112050e2da812b886e1762058c05921da473c25a898b016216dc09584ff010a3494188412b9316016487691cf096a02c431a87910ea2185466385eb034a04ac90f84c122f62362095d0810fdd031e0128cb7018d02c631a87910ea235046778d410c6a1e4438787510b6247fc7b2836d12ce150c450896881230a44004405980b20e2c0958143084201660c5812b10ca262c31a87910f2e1d44398866900b216dc04280b101223a241b28fb90d5e10740d285d31dea3ac42af83350be60bec6618a1485f73ce40428ee5079a1f5c06682fb140d02463cb86690f221d440484421851a02246b8412b83161a0c210812b093b186458f412b931631e431a87970cd21d843c88751082204ac1b68321093a24a2210c18b0b62382218bc6350f221d447588c2b12490ac688e857e831702240c589888097018402540c7856203ac06780c6831731e40c54291834a17aa044c089058e0c5a044c089062e0a44210838b0ce91e7607782410076468c69783be884303bc26186f70b2233e41c982af2346336439e89268523022418b85b50842))) (q (q (ReplayFast.packedGroup 6 0xb2a095c1a5237238e44e98edb19c2310c1b68a8c821718b430c810b04aa0a9c8bf8d0b0c2a2574495894912a6455c190410b8256163408541638c5a035400688191a6a20741b2888b0256056431d88ee82b3185484b896a828729a41b68a8a828318546bd413983a64402094c975136502ee27b8982810704bc6cd405992b623b402c8946801b407c006407981aa4adc64940598c761a6a006c00d0f5a0164006803b010642d487684bb00f228ec77a80b1890e123203cc059001a00ec04190b509760b9c8b3807908b9020e00687ad00b202ec00680b10076020c02c8d21211610440738487135628e447a408381760164006803b1a4202c4845841101ce129c04140e78c660b7c2788fcf03a638e440f8122817700343d6800d00b200ec84580bb082223d41b78f6108ba1e442468cd31c7223fa05dc00d00b200ec05880b7211603bc20880bb01060dbc7b0845d0f2212346698e392269020e30a89df10f224c449786390f061a14334893522b2020a05dc4ff0796018443040b1801a1eb40588059001a00ec60988f2816300343d680b0816f0abc0e340b180b2003401d8877062602c400481a5031902c602c800d0076422c4a18907123611e451c403b8076062c4d882af03aa0efa01dc44b0986342c30c80ef0c66002401d8dc8810715b449c407986de47fa006c079001a1daa03cc00d20de01e4041898b0c6a1e442088f610c5a262c31a878f0e5224d4496864d09a2140c2d0892e810701e4006906f0106016450084111c72123428e81290f2218d430f80bb238e24b203cc00d20de020c02c80e7131618d43c88751016216cc208807910de23d41b78fb680f30164837898b0c6a1e4420884c90c2a02dc6908079195a344c1b7815f18e902de390830300262b246f640b1a0de262c31a8791082202c447d8f6311e902c62c6906f131618d43cb8669099202dc09c83890162326c1908ffd0731039e38880e6825312340b140e780b241bc2088e39091a0b5c81d80e71ef628e44fc40e7864202c4496893f06de0562058c61f0c6a4a5c3cb89391262365443c400d801a433c04140799a4208ba006c079239e187c006808300b247fc2c984b70162050c094838901cd02c631a87970cd23484876810914763bd203cc059010602c42638889039e05042c6827100f21a320d1c4c71112073c157862d05ba10d40d140798106131c44481a51a8a0e642c6801f001a18640d6807908ca18b435e407989f601e45d141ad80b2348477a86151bba10f43028a0f0822193419484b70a06236c49e85770fed05062638889039e0abc27d814310c6440421a8141040a068c0c0810e8347131c07a86ba8283073c15781a3018a38e411640b198f207244c586350f221d440ef8059001a0ae40d68c79131618d43cb86690ec21e443a8858d00b2348430c8139016206940ec868b0c5a10441568d1f237602dc1c48ba68163050405841d98b1a104405b85451f6e0e241b2856f1d4a34d40df8101041d072602c800d1a42020c31881d3103e04d40ec81c9106d076663c80591a4218540e487831a3e19a430f8138839338e447141358c32113433c813521aa1b0439e41358c32113433c80e9055a2352006c08300b20354383800d0f0e31e40e481b5239e47fc30f81d91476330c81a813501ce16441cc838918b904d631881350db6371417a41d98f0e31e48e782e70c3e18d43cc87490f221cc43c390ed0b6603540ec8365225a34d421e87cf108507668b385c68393020c006878718f2016415c81df02c2262c31a87910ea207240d6c1ad18f2262c31a87970ec223c447f88f705d215141c4821f0db215bc1378d51201d07263c38c79131618d43cc87490f1e1ca43c881c90f0e31e406a8365225a34d421e860503b221d408c801283b31cc42d9826d03b218e42cc80130a0a21ea0ecc93f03b2255a136c93d129e07667a08d18839318d43c887511f6e44d42e341618c62074c2c58697241e207c2a986f8801b020c06a8059001a1dbc8e791ff096e187c31a87970cd21e443a8859321da042451d8cc3206a3ac429c80e682130b9c4269159106100360b08c7900b200344c586350f221d4408481ad9dea3ac489a41419d6202da084c16101aa0504478810906ca34d447d88f711f206b44814141801a262c31a878f0e521e5c334876102c204241b2855b225a10f4302860d0281003602c80830c62074c00681a51dea134c24641ad885228920b0c0630a2105064c580590272104405b8389090615bc06e81bf05b904e64a392e7196a21ea084c08300b20694006898b0c6a1e443cb87510cd23edc48988ff016f255c441915912d1003606a8631016e074c1bd881f001a170c062887d045903162d783e68107020c02c906f07de30c406289de8107020c02c87870012038e27a84c709b63aac239844f0e7a06440c9865d01ee2634755844f0c1a038c2c68a5c81c7186475685710b71020e02c808318f204244c580e3034a3bd418b916c81c704244c58c7900b2002406a863501c61e4489a916d0ea2259c8bb40e389fa186469e80e28213016408487110369042630c8059001213f409c91cf1a8247fc084836d143a3a848b4413989fa03542c581d3041e2c9c53340e38c6a1e4411780e302c5042687685411a8102de0e9863101aa44b4627860d1976024644980fd0596) (ReplayFast.packedGroup 6 0x11cc22787d714f60e02025c0410096068c020804b01ae131c7148069082216341cd80890122073c0dd898681231a3410884db01422be2044c4110b1a0e6c044868d014e07ec3b9408989b608045d1406989ea131c0e9818100c6038c75982088097131c0c08b1a8083407c03490cf0196012c0448069012201040068e470b1a01f455c8163034a262203ec1c700fa1c6a048cffd01cd01a6044804b0196010403485b5051a0244158809301de02dc2618eef0462018c94c80970219024e065804100d216d40258089001a024415884110c2a086c0634091851a16d406780d70c32039c011844f0c5a35c4327830505922bc404987b480d3003402080cb00960224048843b0c2a1044723858d02560c845dc91d30f060db43348a8b00d22a3a095ca2715822954537410b9dda1a72048c5b117d2039c0488b370ded024630a841103b2391c541809102c2274c0cb40e7819e035c39e87d723462582044c00d0082012c0678089026a032c06b900901ce391c10281d301921854417818b1a8a0404085828b02f20822085c9d3218e14d2044c041001a032c02580d7019e40240738e47040a074c30a80890822042c0e481608217033c31884ef089a04aa073c6310c320ab40e8889e811308146b5404b8096433c065804b0216063402085b505620a3400684110c2a02240738d35018f05841b680c682c329fc5428827138a2a042828d7681cf0d94063c9dd02c10226316864f17ee3ffc05280a10a36041469a8a83059e40ac4a2404b8082003406580e70b6e13ec383806b009620bc0c5858d15a627740e38161018e0d94044809922a9071e02591a30c5a18642268bff1311062e025862d03a6207c80483952145039e020800d1c8e104430a818b01ce063419091d306ca0db469a81d481cf062c00680411c8e1044316861503a638e440f8123038e039c61481d503930db40d6418b801a01047238411019618542d8818b031a16340ec81c91a6a02444e9819703a9076615683291ca107261b280cb0b62062c020800d0392274c0b041c9a4e62a0c3eb8988831718b430c81d307ce38ac6528d9109862f9a0b0ce4702b1042e14685b50b16176a073c00d0082391c1b281ac8197032c867841101960104690800d0c2a0584073810b0316087a085c0cf01ae18b4690861903a638e4102900905ae08b40e4810b0c1a0762085c1d301ae18b430c8dc907be04041048099014e042c1ff41c981ae18641bc846523460722073c0cf01ae1044316861901ce20644f081352376018c2c6868d0426073c053873d06f232aa0b0c00d0822032c27d80411a4218540358161043f25744a48953179225c20eccc49034a46e419041618e0e18b430c844d103234d407489e11132018c0b081c90b1a24542ac41c98e7604e20b0c6191ac9050e27d8b4b14d9032e020800d1a4210440b080cb0c3207240ec8ab902850726690841102c2032c0e480cf01ae087c6908142843f18b422686190c6e087c15683050641087e52589dc82c30724102871103a638e40b081cc840b02dc37b83930e790736316851b0c99058675380cf24b605820e4c1c903990766316856b054d073669084110c5a050c0e6856b13a5073669081430bde3a3469a84ab06ca15743ab87490399032e21d858d0286032c5dc41c983921c4442f864700d507260e98e390c5a207c09181c70822348430a81c903b230a40ea41d98392348471c81d30c5a207c09181c713a618543c487490f061d542088f650a860734255846f197603ac6738f7283ab29fc5478a851502289c14341cd92ba24144958951100907266908e3903a618b440f8123038e274c30a87830eaa0d9426d855d0a8607240e6806107020d4c07541cd96de043a0e4cd2106ca474c1908ced1baa3dca0e3cd911a6a1d946f38cec835b474c19041638c2a1e0c3aa8eb112d5050e0ac81630285063622584c3191230a20b1c6150f061d540ac81631d610246534809115790586277816082c7156c4958f65123105863188619089a44742dc854f0c1e0ab4095c795021737142c44041873a0102075c62d03a61622062c1d30e7d01066b6804081232adc5458ab308460a1a020c00d0c2a042c316841122fe010445980911162206407540919a1622bc25986390886141414387a508521cb445e8d1902c222e2020c0d502161c1c27e800d0122031443e8329039a117c0528040818b0354085862d001a0244062860d103204ac6278163039e224c294412b801a20644e981a506ca45fc67040c58c3203a46e4409181aa1c1c095809110fa0ca40e6409181aa1c1c09591a30c5a13f4062912d189e307c0e780910cb9031607589d3025645fc3168d0b06ca063465b81cf1f4e08b40628158831b0354383812b2346342c30c8e590c1e150c2ae874f0eb21cbc365818d0df2370c0e7922d112603f460e820900da09cc8de8244831b1a24088895312ba366c4a440eb81aa1c1c09591a30c5a186469a844d023a2264075900b0ab2018c0e78209041e0a642c64163a052325465b412b81aa01841bd89d081d703ac40d410b801a45fc316861902c6042c0d2812b04aa274c15391b919c23414546412b834a45fc31680d509fa1864095846d08e61834228836508ee33840c9914113a504ae31680d51a16186426d8411087644b4306812b0b1a46ec6558103012a)) (q (ReplayFast.packedGroup 6 0x205440f81350352031e4169067142501f6006891112aa10a401d89410b1a20bc063807d035328944a640c795762ac45318ac3018e2b1201dc1a90f5a00ea0d4c03b0392003480f89410c3e244425b91d507c1042631c85051e79010604a8097008100ee20881090076039e0e4800d203e06a201dc1c9007600344b180e712be18740e484bf0c6a1e643a4800d0076258c316800d0c9a140c1b3914b124506a642382e711f902c630c84ef035100ee0068955039212fc214803b05ce184c0ef901f10e609ec2e987790f2618d42f3861f17f602c48e741c9801a25920d4c2011ddd00ee01d8109801a255201dc03b203e459c0d48109239e121c0e4863b22f6214a0e4c4bf0c26072441c4109897e172c30f86350f2e19a40848838835300ec006886a8077407c0e684bf0c2600348ea81a9090e03bc05b803b045207540e98139194a48b414f8319041640ec0e4888f142219b44d6420b99da3b347b98f2b072649320eac00d090e12fc21485cb0b1a257c30e8d1f138e2ee416f843a835300348ea84bf0c2606a471c81c720761a6c0e48a02838f0f9c32181c68353475425f86130852172c2c6895f0352262c6698d1f0f321d241cd852d174e0cec1c48a02839b407c21481cc839310a40e48e92839b45fc00690b9142622dc13e81a91c72199c4ec41a98b9616347498bb9014e2e2a0acc3530949052e0dd92512229021e8e684028083021c087400d8296010400681590f5a25240d4870b1276104408c857b064225ac0ec8d5d1efd06a6208884f110e1e1c0d48a47127505660a58041001a407c0e682c7001a01040a58805203e07347238905082218542c981d512760dbc526832103b223bc31d815909a21eb412241d58c5a38a4138864d1292254c28184430aee350c8a288ee839b2414208884f036a221c0d48279045e263449d8a47030210e4438894882970104006820b203e052c10d88ef0c7607540e686830716083c49d41cd801a407c020820b0296086c47781d5120a213c8768615100a07340b59035237207b421583191f31083e5b0908b041d086e5578c50839b07640e6869305260aac17841cd8c5a193c0ec85b5039a0a4c6b88bf717ea2bc40528c1b043613245cb421b8c32113454183950ae633b20d0c2730855052e020901f21da082c00691ef22fe2414427888704f206a4316821f0c2a23bc12183210b5a086c0a5864d034224ec349850307722ef44a9421f900a3bcc0b586ed1e520cf20a5c5ad034218b432681730552146c1b08bf509e602640a5421b9a16035431685ad055219340d08bf506c2026460b420b8082003411a8971109e407c136821b1276082c4ae421b843e00344ae89711a1603544428949001a25c44ae804104fe174c3bf87490eee241410d83370a5a14ac25585051d1a254a10dc00d12e2185410d8d12843f010400688ef03aa18ec13f897112ba185410f426d801a407c11a826d11de0034723804104fe25c44ae861503b240d4141891884db00344ae901f1c8e010413f89710c2a18ec10f420ba116082a122c53909b108d60068041036a25c4427888704f606a480f822f853a164c62d420b8416246210fc8851d25086e0ec85c4840b0dbc7b18204841f3bdc2f9854c84170dbc7b18429040b1c048e483b68403112c360886683ab0c3448241d18226254a0e7c4fd01b2335494741c9867642520e3c1d30c5a0f9c67685b11b8a18fc69d41a386da1aac4b340e78b160a642ef80a10315012e6ee838108dd010602587ad001a039c4b58041127624642bd894881cf039c025800d034615d47258088834700340738e39031b241418688ee81cf47bc0734119887e12bc88740e780960104006841101ce1eb449d811906de056208cc63b13b615ec4e640e78822012c0068041094624ec477894906de18ec21f84af21ea410c4958a0112a5012e80f804a81c7302c4774089910e0c3c477404d8852149c8d085ce8097003402680e312ba01048bf804b031a1bec4b5890521162464495833712ce476c8ce404b801a010402680e701121c44025872481c701340068119016e038c0c684870532068c37d896b0c2a24ac477863b12f9068e20884870452068c1b781ac83470aac3498234831b03bc31981d30b1648b42c0418b8b1638720b0c28d03a6162c51181b10415046608c816082f31514331416389fe02140a680cb19350586026800d01c61c44208895d12d615140ac807180e21572071c04101c5031e0638a32809b013408cc041001a039e5e0893a80c31f5c03040cb9b8a379c2024061841e01844c8404d808200340658971127601344ae4089927602247128948809b45fc11981df0fba013448c40e3801a24ea065c041001a24ec4ae861501961e0c3aa9031146d032e2f785f10232121487040718be201c43ab40c78e822862026c4291f563d8c84884b90e021d0c3bb9265076e14b42e9804d066e055c89d40938b1a322a044c95d207224ea025c7551f6e25aa020d01f00822634020804b0f16010431684c70096186403480d70112073c39e8cb71d562a8c1ac82cd06fd022602084f5098e012c0348091051602242c68210812303fc94640898082012c03480d7001a18b42638d590e16391c1458e3913a6018c10481a5035e32dc404406985163f14228844f00d21f5c0e9858d131101a626384f51f8a) (q (ReplayFast.packedGroup 6 0x112c30c80950872306404d839114d510e626180950c5618649388043012e1cf4643442b8c56112c30c933e85a7130c210862b001a186412d825905a630a47e0842a884316dc21042d3819e035c2618e290c5600342258619032a027c169841103720a34101843b0dfa296a00ac62b0896186499f80148857012437e4015898626d4210828f00291086315800d08961864323883b0dfa11aa00ac62b089618644dc8257002a1ba220fc5b5052609720e8c1d111dd1036723800f20b91026146813485a7112c27d82d281bf0df41c1804301bd10161f685a287ff0fdc21d43d987b249ca1fac1831e76270c760809518450fc6532859287df1984006810b128106060c0843524f10fae14488b487cf0c3c79343e1809237221efc96b001a01ec07343d9803e22243c643d7801a23221eac0231ffa08aa1e6c4291ec63d7a041c08324ad0f2e27e811f23150bee17d83d4819b187c0664069818601a21e0c00d0ebd0efe30f9296873b003484e418f84de063a1cbc00d21c509b600690a482c709b40b1408589fa02121bfc99b0c450abe157897086f700344634379801a42a2032c0651a8d0dd6302865486c311543ea42b1856221b21afcbe503d631921aec35912ba003403d895486b300348b54285889a34d47728285028a498219ec00d00f645aa19ccf7d1e260f742a643379b721252191cf2923e9048e6ae8123030213446ac860524be1eb4760921d0142041218bcbe11051048e276851502460c5c2878181083e487408084d1026a029c55243178302487420f84ed062e356430285fb07e10c5e18b81811ab2107c28a84ed0c0a138c1ea84c710950c5e6ac8e3f02462ad2188caeb061b2e941d18b988247060c09185151ece48741868d5d0dce10e405380a10b1a27040ed81b500122f8c427430d8e2e4872091c4ed0e120c3409184eb1c6d0c3627684eb19b5048e27685150bda0c3418884e307aa0084091431188b6048a186c51509da34e2181c42512ce0db47ab83ea85d3254c4a482e912550bee13783d885eb41c42f2896685e3108c1f58f5712cd0ba6790832085cf0dac20842df802e42a488683bd12dd0b5627a844685370a6c09a42d39a8a225a166c62f0b2109be13783cf0b660b3421b915f0bba0b3e14c8134859b138409d426f8b6609bc21b85b30b3d0b2e00688d6859306947a642b9801a075a158c00d11bd0abe4b182ad848a0aae006904485531854665423589e608d214fd02102690a0e28f8525154108c6180823080fb388c6d3807c847f08fc3be427f8cfe00d213ccb1d0c9109c622986bc84df10dc7ee426d801a01ec6224245801a01ea121c27b14ad08d608f8cd0845f12bc100421f801a0caa10dc00d216100c6006910c805300a40188bd2841f0034856420b85ca2522100c00d0ebe25220eacc3b15e5074e4d2807b1341073617783d2839306d45ac81bb909e4a2c44341af984e20120d4c9e32115058e00690e482c30034079414d895a29e209ac00d203503be077800d021701ec00b40ef801a16b467a807b0b164392075c00d001d039e0068a1a819b12d486140c5864a43c205bc5471972414439940b1967a025c57f40938a8e18dc5d6409181aa05dc713408581aa4a6a03ec40907ba36d2034c2ff056d018600f80190375016e2818f3c801b0034073403b832a042a006c00d0f5a016a006c0690392018402d803b001a25544888d0b02c21bec25f893312be248c669842306d61e443cb87990e421c0c3a48463076e46740648055191d01a665781c9001a00ec030805b02c2257c3fe8955122212fc66987990e9201a4491895111f901a603086fb0075018602d87ad00c2016c07781c9001a10ec0348d0b06fa407c4b189551222248c499808506d633cc0499103121501a603081c9001a184c02d901f12c6255448887fd20ba248c25f8cf319ee24cc0588e6d090e25344e7850310d22032030c05b0076018402d80b7136207240068a9d0076407c4b18955122210a424b895f19a61e643a487b30a590186243849705be033202dc03b00b601842da828d180d0186006895500c2248c006862d0392250430f84b50c6a1e643a484111e82452a030c1c9001a016c4a0861f12aa12d431a878f0e5200ec2da862d10be257c48890cf12663d047da405b80c2016c0068941126624444b2892306d619aa02dc07d0076018430c84f5098e01a406b80cf01220a2c02d81d310c608240d78aa3196e0b4c7cc405b851618b42c6839b0422084c5d1805b059a2a8a03ec07d00c2003421d8a2d135e1324062861f0c6a10443c887211266466c49140c586fa2aac5498a3d21ba29f2042ca2b084e288203ec00d12c6018401d8085087613f406a800d122228ac03e863103a6207c06281b10fae40241ae80ea818f18e43d74085801a018485c843b203e24444b1894112aa28ac259807d1c72071c063407d928224442c6895f07120e6c64c406180761e2c006803b00fa16dc27f8085019624444aa89410966053409a84c902c618c40e98585103e15440304163801a25044aa8911096616dc0b1838912bd04d624e803a80fb00ec2db800d203e42e44888955128212cc4b1842900fa132409a8e3907ce031e48588151ef6031a09ac4b30b1a257c1c4839b193501f6006901f12aa24444a084b3217200ec2db84290c5a01f471c83e703a6) (ReplayFast.packedGroup 6 0x3c7c38f8d7f028102ee020804d001a060c123827500f2077c020811d088602ae1ae8505048e0b9440281df01ee0c9418c824911dd01e613a804d00820b940ba817d015601e449d40ab83da077c08e835d0966091c28281cd12ca3eac09d82ae8083013413a82e500822014685817d21160d7449d81ed048e2594055836f22262efc646832114e23a840cc404184ea0b940ef80410176294c4b283650042050444386df0ea63d1205dc041009a02ec123827505ca24ec22081ed06ba259405590e10e4a1d5450588872456066610282ae828304b407b8325063223bc07181d124e90106096804d04ea0b940f681df1256010449d836b01ee1eb4192908b024e07441be8c468083112c30c81df04ea0b94026892b025a003407b862b064a008418c8f93024e23bc07181d1110e01bc0208c2124ea079c0f181410dc1060e0c18d63018101360ef816303be0664262811d0306131c0f6804d127607362c989651caa06ec5234199809a077c0e681990b2107b600688c305ca24620e6c04d06ba130c055c24703be00340b185930b22259416689191276444c19083f10db649b411e81cc809b12ac0ef8163009a48ac48c81bb12ca221c0f6813b098624ec1b78a0b0bca02aa09dc1df02c625744b282cb245606ec1238639023a110c2828627027606641ef41ed898e1314131893a809b091c20881df02c612ac157827512ca07c44ae8429040a24ec2618949088614143138e71229a149c528804d0e861d140f68277082a1d4439685490abe158c240854b06e21b1a0f8c1df02c6259425584c7098a24ec4a4836f1ec204642bd8a470e020c841ef81f1076a0e1c6eb427583be058c1654263948e0472124c0e303a21b8a123c24705ca254a102c42909720812123c00d119501c61b785ef00e1091619280f6847b0d6c1b185888417123c6e241a98a5a0566214841082831b24123413b910e259478681410e9e0af47a3412b82c6213a08ec3d70416210207bc13502fe0d1409a40ef804a03b61b7821a81d7162c14b80e6819b0f9c38a8e4080df24ac402806f110d02ae49d8feb12a502a600687bb0fba0b8c3e1800d0fba01ec3e8409d89ae04ea03bc6150c81019e1c585c880b339ec15a8430800b1a4c70c85c9065500060b181df067a003403d800f00021044002821b1a16080403380590559019e006807b082212fc00780050436342c100861f0c6a1e443a8810b01de1a0c1ce896707120e5c23f818f06f1016625f861f0c6a1e643a487970cd20034007812d1a5210a428685d30b9e14b41328d5306761eac3694005882212fc006807b0216102c1b78d79072e080416d83790bd23faa000c245067a01dc0068163002e003c0ef809d055e01641ce86290a9e02a4375800506f20ee431c80cd0402342c10d841103523d8c214836f079a28e47d587011a060edc13a830f0a12141c033800104c502a6006800f072e102c213821b01aa342c1008a2506f234d444c9273079635d202cc245001a003c19e8059072e102c10d8d0b0402068c2084059848a0034007833d0152016410d40a9801a005c685820108220e2408e847f06f101662a2861d013a0abc122800d001e005c19e8613097618d47a487910f2e1e640d581a70f8a3d8474486690e920d941b480a92446016431c837881530d9439885af07b608cc31e848d06260b4411e82490f861f0447c85d106ee49942e085990f0a14247b4409d848a0034007801702c60cf411985ad10be039c4df809d031e0de420881a90c7218d4342879106263d8486788f4813b058c00680170b5a217c073800f072e102c10d84111a16068c8ba8d86810313fc2d79227080e020422440598466092416d8cfb031e236420d805880ef04b4075404b8b66362201dc3530e19009610789648043003400d8373002a3014147802100ee04aa010c619001a005400d8337002a301401080248037005441784c30c3218ac2258015119e065400d84ef24b61a544c2401b802a08942d885a4802b006c0068017012e005200dcd0b0076025c00d828b0269006e025809d1c520564055801b0c8e16d41ff806b01ee02a200dc62b0896130c025803b003604ac0ac80ed004a02ac1a9849f0c320274006825d0c9206e423480631c2502ae261803b00362224025865b02b242e4208812b013a2ae471480971c8e18ac006844b185211ac07b86470152097420e843b0372217c4b5864d0a0602ac01882df1eb50566025803b003604ac26188890c56112c2528d5f0896130c315803b0036012c30c846b18324a641b082fd0c9d02ae55d8bcf1a190276051804b0076006c09584c3014a18ac30c809d0822008401281590c8e4a6412e8e190f5211dc70280aa82b3130c315844b00d611ac07a81588257130c225801d10763364323906a812f0a3c953404b8076026404b8fb10076006c0958021009504ae00e804319b10086261802107b23362025c4c30076006c444809b01321044723865b15720254006802500960d4c1c98a5b12d607742c88209034a2a6c4b2404b898600ec036801b012a2224714865b1572391c04d804b012e1044315800d0896127c0558ce908d2384a025d0b91c52112c30c8fc908d604ac1b28f550061006e261844b0036007c01182b3009616fc20084ef146100ee261862b08961864210803b001a130c21582d30c56))))) (q (q (q (ReplayFast.packedGroup 6 0x5f456a40738822060c32286190c86026458583a7075a2c1c58280cb06f9014e11992dd00a500ce01980730536164a039c2330066014e0b181c88067065411980a7006601b420881830c8a18643218053176e2e94065837d17320eb41c683ab15d600245938bbe80a700cc03686450c32190c0fe820700a6101c0398ae515ba0f8c1c680310d320022039c411030617f43218fd11b8a168c11580230729014e03681830c8a1864321837d07b6032c2018adf16a62d941aa8da114be19c458b867d00e6028c5a0403383be10441c3803300aa0e8c1d38053164a2d540fe8b671b4219bc6a8817880a706cc0cc8b988067014c1c3806d0822060c32286190c86021c0e6803303662bac0cc81fb17322db41d0834d03122efc26481010a5e14dc07e8279178e2d245988157015a11f405441b38bae4b92043c3870822191430c8643010e081c572839f15ba0df4201835514be2b3401b838901d64b92043c4110c8a18643218bb715d60e7c5cc837d0f1a410401e8086833317f430c864306fa41041f685a30455065632281830c8601b430c81b306fa032c0e18411032a027c0cc83a7038a08ec5ac92dd16a907165bd92dd16ed066656c823b15a9065632281830c8601b430c81b306fa032c0e18411032a12ac5168983045e086a0cac19504660d94208818304e618643218295043608048bf838912d6217c0cc812320860de20d9c06d0306191432181b303a2032c0e281c283a318640e041c5836601b420886450c860e8c0e28407039a08ec5bd87e115b107365ac87e115a9071620883a10746191430c838d0012071411d8b57164e2b520e2c64516f22c9c56c41c396a608ec5ba41c1823a0e320d9cb5104762dca0bccb6702f23e845dd41b1858246ba0c1c183033700a40954183852a060c321813510be028c0538273082218440ccc619004a0aac10d83cd06b1060e0c182730c321eb40cc80250556086c1ac83cd082106660148195052a213a0cac6190239060e14982cf052e06d42c88b5902fb058c0dd417996ce2eec2b48b9e82eb2b5c56f856915d905562a38338808301041ae41298eca44b208dc40d1a420764830407f8566338a02cc2250b6201fc12d81b100b208942d8807f04b606c408d407f80fe016408dc11b08610476094811c80cf08d40334141852616d48574129801a1eb406d812902822344208821b041e08041ef906f06de05e2094c12301b609b40aa8eb90c72036c094815102ea187c1e0417581b605d41e08d7922d905d668f84b104010556006800f02a3036c107414d82a2036c31480e702a2036c0a6813b0c5a18ac20890ad21c60bd41e0415192ca0534495862b129218a44b5813b05ea24620a6c14d00e217ec50b414d8c5618b409d8141129205444b2414181b6005a09dc93b0253036c10d407180e2047606d8001041d020e4b3841080e318a44b5811d20da18ac30185fb06ba252449d8071055e259434f892b0106221c11b8321065e06bc4028129037a254a094c6390a0a002c1988cf0810718a44b5862b129225940bc83650d3e24ac31688d70c3617ec09d85b7028210747dc81290e4a020c7574129945204a41904083900a1cd43a3808302990506314896b0c56252434f892b0b6e180c2fd81410e8e149c282814d82ba254a0a0ca291ca60c82038c965029a24ec315835d023a05540a088ef08f645fc48c80711471050630d862b0c5218b408e815512d6151449d8949087e235c1ae906d0c760a843b485f90e6605045b041559292054449d414d927618ac4a4811d12ca05340a8c321023224620a6c62912d6180c4b285450c56252421f862d11ae186c72988ef0c760a844808410828316cc31589490c0606f42d18c8312a504ee47782a10c7610fc2a2869f05863cfc18f85f9125606940718777168d04c612281348253180c729411d8c5628b2087c129029903de31c865e81bf3e9406f40db995e058a05ec293210902ee30c819507c21ac423740b58bfa4b5a054c0a91bb102be0548d4a815702a47f1407981521962032c0a90cad0146054874a809b02a469b402983be0034014926d03b6075c0cd8045064218a413a804d05ca04d4157829f11de25941218ca7110d0116959864318d500a60ef8029009a164a020c41122fa28fa014c0450156077c0d9802900f23b640508a7303ce09d41628c3d171202ac0e182e5001a03cc07e841118f625ac1d2862f0dea31dc7c192248053013403c8275008a02ac16281c303d60b940ef800d053a028c04f8099014e2bac5ea8bd1005202d46f5896b0c5e1bd41388040805301e40f58bd904ea0b845e98029026e01445eb8151015d014603c81eb17f22f6413a82c517aa070402882e1001a3b0405e8e13021e29840aa848f02ae105c0324045808a02ae59a809f038901160ef813504ea01e416281eb03ce011461e809f17a9011602286b71db10116055800d067e0944129827500f2070c0f582e512d6027c5758bd117b201147d78040808b2014098813717ae2f4c5438ec1017a011420080da815709d403c82bf03aa0d7c07c834480f301e402a8ed9015631540ef828f036902ae13a82e505c2241203cc1df026a2f740bf8f00809b077c4c781348083091c0ef82750082047422180790156077c0268041023a09d40f682e5017624ec257824700f2201400683f50192) (ReplayFast.packedGroup 6 0xcc004861917062b6c5af80030cde354420883ad074e2df45bf8b890fbe16345a78b8d24dd000e02f800900ba2df430c83a716fe0d4c8b28a5f000500b600480cb005200d403e8073006600b405480750b262eda03ac0090c8606d436b81870466159403a8135065a017c33786771aa21b54968828104be2d7203ac593164500d6019800901be064c0dc8049006a2e0c56d8b7d075a104201ac03500e602a40f48074806b037c6ce8033032606e402481b504660ac4075803515ca173457640358c8619142038619006a099c5c940358b9a2e6c02e86710cfa00d458940eb80122e0c56d8b0116fa09fc02e40df801200b4065c593171100b601680a98b262baa016c073005a01d62c98b6c805b01f403980870562032c016856500664b4c6a8866f186602a42c98bb700ea01748d240cb80662d542e68b5a810f021c0658ad503d22d32065c1ef03c1021e0048adb169e07945af407d80e600cc004858f15d62e245db8b6d03d20ac42e68bca80e70024321807d010e163c778807316b2095c0be40738012190c0c88072810f0024043807d0b1a084a043c00d0322077403ec03300fa03c40658233010e01f401980090c32190c075857903f2104412e8157020a2eec5cf826508320e8c1d4927f172649f4196833506fa037c748866f04360f6c1a58bab0de2410c1e14105874e2ea413285cd24fe0cb415540eb806603ac03e40cb80fa00cc065857901d72edc0758bca819700cc082808700fa032c0fc841102ae05145d483a71775055e9778b54828b10442fe86190c8603ac5cf841907462e4c93e837d0cde19c41ed86f10cfa3f545858e910b462eac8028351078a165c5bb410580fa00cc078cae515da03ae2e682ae81cf0ab44b840a98066164c5924087815201f40198579176e021c5e540cb964a1042054c5fd0bf61db2043c5cd0052213203ec03300122e245c18adb0af22dfc1d3841080eb2d64004864304ba05f2019c0330012104405480cb0b1a164c03a8ae700fa2b741d08a7715bd01f6573861906fa10d49634075806602a406585930012163453b81df0822002430c807500fa2e1c0438ba081972bac5ac8bbf008e01f2054c0a5082200242fd861906920aac012821b01963eac0548358819717ec7a040a98a5e193204fc0090411021e1d18b9506fa0fe41ed823f161901f620880090c320ebc1d48b9116fe0df41fc81ef07b608fc583407595aa2d4c1d48b5680a7002456d83af16f9011e32286430822014c6f392bf08ea011c965827880e71b5c0da4033834a1074019807315ba01d41c38055082219142fd8619004a086c2b187570e0a1c9c1d984ab211612bc10092cb162a481c1bc87c70a2603d429d4075882217f42fd8c97061901ce0398049257e17f42fd8c9715d501ce30c837d00e61e8c1198049257e00a42fe85fb07b60fe43be8c97162101ce0248fc68067186401980558012341a019c0251782086a004c00900aa00cc2c880748067002401981fd00e500ce02a8183073601f4103805500662e945e58b6d0ad2039c1ef83ea80fb015400481830bfa190c03e809f0b4637140ba8aeb01d6163203ec0550012060c4b5839b02e901560048033030619142fd86430aca01f404381df040607f4103858b016a0b645768ad515ae37140c48fa115c21ae4362821d15b2027c02a80cb04960f541ca409f801a00cc00b810b05122202043c07d0b260a4c04f81b50012021a03ec00900eb027c57540558012186402a407383f62baa02ac37d071a2b72004c0730306190c6e286450012032c8b280a707f9002602a81df030601cc30c837d00ea080c0fe800900fa15941cd40098c3201cc03a81831b8a190c2fe85a300aa080c1c68009001a1a6400b407d96a22d8c96f8b9a80eb18641be818300e637142088053177e132428e80a700f9015603981830bfa17ec02a92dd072a0e6c01182b90b0101560c180731b8a1914321805502ae032a02ac075030601cc6e28055082218641be8a5b0992147403ecbaf176e01f45cc4075830601cc6e286450c32190c2c9859105261b6c0da809901960df403a817d15f501d601984110306186445188ab114e22a41df88a480e700cc20881830c3202a408280f1173e3f441d8837d174a2e841ed85930992172c149851d036a2ea45a98073081e00b403a40f1820a02a401984110c320e9c1d18bb71726164c1be829307b606d403980f116a9041605492dd00520652054c1df032a06cc0ef8195040602a45a981fd16ca0624006802d006610440c186190c862e7c7e883b106fa1e345d0805707b6132433786710efa1a443598b071a7e3a4458b841301e6212c0a28b291bc22ce2054c1df032a07f410180330822060c30c8643074e0ea41d1819916aa2e4c5b38bb3005a0df43c6800d09920f6c3be851d01523a4420980f316560b1408292e102ee009400788d6820b2cac02a8619168604140b7812d109506660ef81b3032b015401984110c320c341be83db164a0fe43be8b10806710440c185fd0bf6186411980330f4606d404f8fa5040607d42c08399062100ce053803280a70ebc5cc403380a600cc04c80a882f314c48ef4157a2ca0ff2054c4110306191430c8643161602a4582837d0196100c5838355074e0e0c01e8aca815310441d68b11040e2b2a029c09f046600cc0298073010f)) (q (ReplayFast.packedGroup 6 0x44b5418d800206320e6c00123c902260008088839700044d741af800206ba071c00101c507260008a98838f000460541c5800245fa0e1c0011c8d06ee0008c26837300043ed41b380021eda0ccc0011339065600089cc831300044a44187800229e20c1c001132505e6000892a82eb000453f416f80022a120b1c001104d0586000882a82bb00043f4415b800224120abc00111dd054e00088d682a300044cc4149800222f20a2c001116504e60008890823b00044cf410d80022712085c0011395041600088548207000445740ff8002221a07ec001106503ee000880481f3000443e896481e70db417840f1889a00ca040ccd501010006006800081df34d401940eb8772037e271803281bb12bc20840bd834a02f206dd197082103562618dfe819716d4042405380a61c3205ac1230065000e0018d00815b000c0ae40ab800638da054c0032155027e00183048123000c153408780063e2a042c0031f5d01f6001880280f7000c33940798006336a03ac003263d01ce00192ac80c7000c940405f800622b202ec0031f91015e0018d2680ab000c776405380060d5a027c0030c91012e001860e80930d7440288ef2466252200bc7ed1a25003e2788032800304740a8800f01aa0544000800f01b6005c27c84c70b0e02440bb8085132e18243568043013605242d48bcd0a7e089c7cb404780062c7a01bcabf0f5a071a019c95306f2003403d894c805f000c6f6402d884a1042015c00302b5006e00d859c804b000c65f4009829a4082003c2690821000e20880250006002430c8643005e1774003802b007a33940168ba5074a2eda003c02f082200942558003001219141d580370692364c07f8007163100ae0048643005e17745c98b9b16fa00ac2e68d2b055500be050800280574b1c012c003005e03f400486430056000c2ee8411005e18642fe8b87001a03e45a28349067600dc0128905172a042c202837c805700bc001800900661044016802b01f203f41a48037172900ce0178fe9000500be0178bbf006610440178b2d00122e1c5e180030c02164c016858d03fe04e40158b69172a0b1401b805503a617345d940338012000c3218af0805f000c01780330142002432180030c8a18642088bcb16622e245db8ba504ca103c02785cd073e2e641be810307b604045a4827902a602b403c91c5015500ce01780030012190c578802c805f347400180090c8a17f42fd86010c32190c02b8dd51d7e4aac24484110a5e168c1fe83950bba008c6958033005e2fac16e801715122e4c5cd85cd055500be20880030bf6160c0fb8047012a00ba023c063000500ce004803716f900be321800904ba0034014816306f6214443581bb057230e2016c0030bf6164c0ff80b48057000c30c92c0800734740018411005e00b41d780330056011c24c8de31bca4c046cb80530b161b6c5b183ef03d2213a019c049005e104401683a9075e0ec4001803308662e7a015c049005e12ac68e8003005614cc0864049a58e00ba016c02f0006186401680490866422a024c049159e00bc2088d1d000618641be8add07422a2456f8de52602126436d83ee809300b406e802f0956043468e86190a66422a017c411001200bc573805f15be012456e839f15ca341c01b4049805e2b9c68e86190f1a0124567848b02c1012630c837d0012000c321805d00ea00bc024807303be037430c837d07b62b9c02f8adf00122b6c00185cb0bfa190c56585dd15da012c1f682650832132457085a30cca11d456a8ee11f4a1e8c0fc8ad10046096456b823116421b0a03ac02f15d501ce2c88aea809301cc014804880e718641be80090006190c02ec3f90bb9012630c864306fa0f6c017800300923e9442f824080932b2c0048adb0006172c56a866504ca2bb2017c0090c3200bc02e805f170e2e541be916506a6335c1ed8b0d1f4a012411f8b5680bf347400180090c86015c29785dc80bb104400181d105de00da02bc61909121322017c4110006172c004805700660eb401783a3173e2dfc0528b41175209940f94033882218641be80030b9600240198b7d014a2cfc04d8b9b160a09945994057805a10dc001404983de021c2bc8b58806f1864077403587521042019cb9117260e9c56e402d800600ae0048af4800f186496584751459000e208802d00e6002410486190056000c56e878d06fa00cc57286450c863e94024802306a60d543d18adf0806001c1d292d915ce2b34006803708ea13240798179159e11f45744003806600ac57280030012186457685cd001a0aac4b18d5b06de003c553402b800600b40ef8073006601745b3826100562e4c96a83a317662e7c5db858d0aca2e4c01780090c8a17f432185ff001a015c3378d5103960b14595820b1d8603ec5d583fd0b4613a41a482de805700cc039805d16ce00b40ef86450c32190c1be878d176e16342b280351f4a012401183550f46100c003824f24a62ddc58c8d6f0d1e00aa02ec003005a077c0398619075a0e9c02e8b6316ca0df48b287df07b62bf45a68b7104ca1734332405d874e0eb4001802d03be00cc0048035164616342b2805d001a2e6c2e682ab12c6356c007897080bb191430c864306fa1e347d280490fbe008c1aa87a30806001c127884b16ea2c5c6b7868f1aa900d60168073013d000e01681df00e6) (ReplayFast.packedGroup 6 0x7e00f80c50385007e062815b03b201640a982e102550046008801e80c700340a9405d81f601bc0ad816b0132028c0538c24805f01bc584401f805e05c4729801f00da00042a781d106061042017ce53044a182c2aa830902421f5c098402b83a20d7414886cf1e9e3eda013c3b91ea6074200fc4a10061006e0ae816b027100160138005005600bc12a814d003e032c00d8067000200cc32883210a0604ec6c68178803f00140158255005e01740e8801f065a071411c85ad000202140bc821b0066018631c84a8803f263c0ad4005801a001400f826f02f20004208802b06ba0034002801f04de018c030806f01e5018e02e81d0803f1044000805d03a200cc31c8061131e34840cb8031003e01741b3859080c316d401580610c5a18ac038800500364474015809c80c30034002801b0c9d007e00f8027801a0012011c42f0821007e00f85df053204c200fc00d00e6018c02e8cb1017a007c0ee8027056600ac11c805d0612193426f8060803f018c05e805d19620c8400f864703ba008c17d8064803f018c05e805d1962181c039802b00e208e40ee801f0105019602e802b00e218ac302843708220e6c6e9806508e2040429040838612447409240738b6a33d2032c60508d601c2031c3430666018c2da80a70bb501860928a9f01860182031c02b0fda028419080a7000246e40d2820d02f9018667f804a804f015c0ee400580ba0744030802700e60c842d68001000a020c349818f00c6182430185570452104414c8df3171e2fdc57883b9083a08247ad81a5029605d4523818680c73d7411485ad1eba063c015819300c6193c4d1837500e20a646e9806480c73d742d685a3031e024432584dd00c50246015864d078e01c2041c00500e60c842d680830122180c7ae85a311760f4a041c2ef00e60c842d6802b146a382c038400580e60c8401582ed0106001451a89b500e1001601580050656027628d8652810701840398321051a10445fb841d05da00042d6805d03a200ac0af8a350c06168c1dc80831eb605ba041c073064216b4176815f146a180c2d183b90d261044000805d03a2020c7fa8174810701cc190815f08220bb4000805d03a2068c018407380560d74039805d03a20004041862b0c9a104428c803305de27540bc4083800200ac1ae807300ba07440c4841103460bbc0bc4073a1720274208800105da01cc0418021149a086a041c05d06fe00040e885b50c6e01cc015804f0106039415080b31e7d039647281950346293408684fb021502ce2da82ed0402000408c84430066447410d4083823a06640d18119030613ec0a8406588d611c40808208804f018402e8cb1010607f40fc80b304ae02f481d832100c2020c20881f903fa07fc02e81d10002151485c8cb1037e01cc0dc815302ae03fc0e686250542009c315818907360e242b78c5718da2f7c3ae81ab034e49f43a887850cde15242228064804f077402b843d004d02f602e8cb11eba155c0ee40b380c2020c0fc81fd03fe0174658802b0b5a16d42d985d5082200040bc835d039a108c1b6838f1ba631ba041c05d03a2018400090b9016616b42da85b3064205e40a9815701fe02741509107063202fc04186de8167018485c805d196207747fb819d1eba0c843d085db052e02760a9815701fe3c1c0ad40758a3200ca030c07300c207940be4073831a0bb40444061800201740e885451b06055a02ec075194601d402e862918a63dcc03085b50bb6162c00d809d0db6153c059869309ba3714039409d80ea01842da85dd0136314c00d8001064202740d2841e813b06348dc4061826a01d42c585df1ee60294050818b0426084403081910d62477a049c0fd0432041203ac299053501762d9885f05de04d2015c02b02f2048c1ed8075029a024c2d6805d01ca193c2d282ed064a018a049c075029a000409180330642151c1de87ad0392193428184cf0e661d4c5f740838ea6020a03ac00108220db475685b5137a071409180330b5a0c841de8e2907b618e485c878700ea19342818789199a1c5422181d307d101d62088ead0b6a26f40e28123006618e40008629032e074202ec5ad059e301a013c7690dbe0c8a00dc2ed0b6a009c02e801b064226d4018869d05da1a0c0e18001034a3414049401b858e006c02ec02705da16d402e840904ad017602e8027058e0bb40d28329013a0c84176814100e90276002859c80eb000401881c32092086a02ec047000210441378033004e0b1c176805d06424a440e8854501da01d426081a50ac21d5c39391cb06b901d6176821a80bb0b1c2ca805c804f009c14681e480bb09bc01982ed064218dc4da81c321721e9439183590002472c10d402783c60c0401386bf044a16d405e81e0804f0bb40188411044a00041b6802706420bf418082c703c616d40f3809500ba447404e837d00e23c14264809b00ea29aa0f3c2ed0b6a09740d28f430a8e18dc0e18bac804f089419080010a8e104410a82ed0b6a00cc0188f1b06da079c3b3806d0ea6009a0f3c547077a3c6c1b6838483cb0bb409a41e383c60794146813083cb0bb410f41e38b6a02942ee41e1864200042a382ed038618dc54a41db8896130c85341d79e420802013c02704b904a6226811f02510006000896480930004024406f800201ba0eac00105d1074e000831683a3))) (q (q (ReplayFast.packedGroup 6 0x54c01c80fe815f18e40048e0920da017c3c48737000e08e405780b9804e0ee4003805f0b4e08e2051c0270772001c02f82390146026405c81470b462bbc0698dc28173001c02f86390012382483687890e6e08e4057c227010205340888ebb1411002600381c51c120022013c007004e029625081c4810f0abc07f92210a4632d2013ce09010241b46658503004d006602f8e0920da0534003823925661e6c71581c5077202bc0408ccb0a06006412682fd010d00660038e09015e020402f82390f360714002906d0c721e2438a8e2b07724acc0a680b909fe089c2a7801922c21244025817315590206220813a8033006431c87890e6e1354088803f014a020205cc3b90082070405c40af800e017c11c80051c56382403b8071011a030c0e5404f80e2013a03fc4fd00ee03c4047807f039e021406840398c7207443128005055e09f40dc80012172151479f8ccf15360aa415d877b054a0a8c1a78039082a05a42e080ae818b40c482140bf81ba33c205ec3c9033500b6157802d02f102e61f28178816f01b406f40ab81e201b42364097811a2c3a007c00301fe06bc0078005055e027432086ef012e48840b28032812f003c04e8319012e059432882d50299027631c80b4812f0c6400282af000603fc13e809700de06bc07d86410f021a9c10a813d02220bcc0ab8cdd0615025e00780658c9a06040a6403385aa009e0a6864c801f007c07d803300060194007802701fd003e31c8637001e0c8404685af01be18242d1406581f60d7400180ff02f21b343518669000a1ec4157403386ba0cb400180ff022200cc31c863706420014157827d00ca05e40378427012301745c2809b16050196007808d012100ce00180ff01f60014157802786ba14f43bb81591969007e00282ae800703ec0038157000a18ec157802502f2000c0ad801f1afe019404b835d05f202fc013809d022200cc036908a813b000c0ad80fb000e055c31d801f1afe02e204bc63b003e35fc05e80b480cb0014157802502f203ec00381570c76000c0ad801f0e5e038c281806706ba02d428b81130d6a0622013c06501e228b2001c02502f20014157800702ae18ec07180fb000602d41ae8783243e1d8c3a1809701e201b40558321013a037c7b98026813b01b40788503198212ac502846b229e023a04bc179029a1934024c0b506ba0014157850300ea28b46604003804a05e4003815701c603ec0898049012e191c27a813b029a110404e8321203e000c0e8901f02a618940038157054205fc31d828f068e0c6493a86df0ed2151400040039c56000c698409d800e055c8c487390dca0614147834706320c9c93a8152812f001c0ab811302f202ac1908001012e00840c484431a0a02da04bc17902760a4422080b68093001c0ab80fb022600940bc863b01c61e7c39780490042027409d80ab1a65009600381570c76038c07d85b70f3e1cbc01280791c16003c09d814d022646342818f670ca2054c18c8df8804b001c0ab863b01c6009432086e501f6487c3a1835d012e056c05f800f0186062406285030142486a062c097004a001c0ab863b01c6001432086e5055e056c07d921f06ba05ac05f800f01861d0c01980f1145a06a2061c06500ea00ca05fc15b000e055c07d80bd822602e204bc00700f2025c00740b99a22018a059c3a3082102b61c48410814312cc208409d8996140204bc4cb024d00ce27280328123139c019408f89d200ca046c3cf006502161e88032810704840194077823e00ca039c459006501c6279803280db13bc019406588a600ca00fc3150f3d005630a8d22802318bc0704007800e02b40038025002a422c01980150276110400883210002443c2084015936a001e0088321000a0abc0bc90b9003e0d7421380650c5240840038033077a01b400a8189229a110c28284ab011a332c1b28cbd038501b60bc83210066036c09d400780ca18a48108005003e0d740bc82af002217140368021230a001c09d406d803e0014038806d039501c60c4801f06ba00040bc8005055e01c409d8291022d01c603286292042001400f835d217205e415780110b8a13bc226812902b603ec0e182f91cde1e9a036c17900220c841de80330772007c1ae90b9000a0abc2e28f190dba03ec04b850302b6070c033c16b2471019600282af02f2007c1ae842700220c840008547217217140e885bb011e2ff48498155052200cc1dc8f19012e070a00fc00102f200441908005055e048c01983bd003e07442dd8d051d35007e0088321000a0abc0008179024600cc1de87ad1ee6140c0ea87350e263034208400781f6070c0034011800a0abc00880330c7239cc0e8801f000242e403282c909810196019863917e205e202cc05902ae0c3c31d835d21721e2403387270e9200cc16d8065031228b409d8e2506ca2f6c30481bc80cf0abc0ab830f0c760d742088429050e062402b862b2116142a02bc05906ba104427d8233036e0abc0ab830f0c7601940198429061e18ec85c8e93050e09cc13d8189025601ac4d380d50c56112c5f480b900ae2512032c6eb050a07441b28ccf000101661578157061e18ec19080590b7607443148067203e193c0a983190542019405f406782b608cc0e68157061e18ec0328cb300c5019637280770001016611981cd0642055c1878a1f0001) (ReplayFast.packedGroup 6 0x1aa40a980510542085c18e82f6804f00440c4801d004e324c04c8d5a804f001c0e3802d0a3a18ec00282af02f203ec013806d01e242e40018789005e03fc03786a5027e033408883b9011d009e002802d02f20abc00381c7004d0076016803b00620074008851d000e0bac0c6863b000a10ec0ad81890142009c078802b0772371401987431ff605ac07d912d06ca42e43d34033884e1c3c689877117622e741b280b301de0404571402b803a00b400382eb031a00ec01880110312009c07880a10c7602dc28190b91e79009e05090b90211007600382eb031a18ec016851d20da1e243a4803b02f2009c09d803f003a00ac173843d009203ac3d3402d800a0abc019802d00720d6419080012172001c01880b5077a0bac0c6863b0f3e3df439785bb0f5a07447b9850303ad00ce01c803d06b202d400382eb01120c840bc81cd077a178c08980fb016a001c175808902ee1e1c8368081199a140c019403d817a0d7201cc35d0072001c05e801380020014009815a807342e41ae80a9000500b66b0835c800f055c01680b509420d6401e8157094200240038026805f1e243a48038800f055c0048007005e03ea01cc0c9007100b601680fb006b00240ab4027800a0abc0138178805f1474096800501fe0abc0ad806f008209f40b5805d016100b60218007037604b40ab8035007a001407f82af02b605e40c4806f04fa110c027802d005e026404d8b80805f2bfc053802e809f0014157827d025a003c3c18b3b0a0619a410a8ccb199a0ee41908f2b0002074460a83dd1969010e2508156807b055c2508639016a0024003800501fe0abc0ad806f06ba010413e8090807300e43c48715019203c403680ab08e212ac1b280411eaa0f9409b83b902c2016c06f4039884e3fec0638038807700141554007800e055a01cc0f100da446201ac0090041008e041808e804317d4008813b01f641b40ad800f0a06145c03a835d0c7240c4410401180420044225862b098602ea008c011000a38a40118040802300e4685801114a60fe41f683f714a60d9427d806b000226c401d825b006a088419080e323a500ee27d89b114a60d940358001006e474c1908be90b52067c6a44039802238a4002843a806b16dc1118be904b60fcc2d440118022008e27d806b14a60d942258001004218ac01b91d3064226c45f480551a9a025c60a81d08033001402c40118046342c00880d50c8e01b431c8021035e000430a87890e2a05e468283e523a600f41dc8e2b064100460088021006d004601a80c106ca008c00091d30642004401e803b03b500461b2800123a60c849398dd3001a004431c8ccf03a21c743cd82b68023374c2618d0b001a01b4035805f224600640088e1f093603d446790f900a600e40348340806b0d9468584c30046000422581c30042474c190803d0c5e00ec24f803500e900ee01d806b0c8e01b44f78e2a807b00142c640358c72070c000861502f201bc7aa40118986112c036883b00be0044045858c8047112c011806d0986035402f835500ea037a011c04313de130c64c8ca1004600d41aa8381007a2fe2021cc9f02f2010c0008d0519160d4c0108d0b0986328464c803517f202540378c2c8087130c02f80010086322c68281788087342c650882308d249cc1c08c35007a010c5fc8c2d006a3264027816302c201941de816500c20c82032c10709320a0a030cbb900021854626928518961334686817f0235013e0999285189500de0528088802701140bc801303a234143504013808a05e431d82eb01120abc07f80130eee18543cf875b065a04d413e80370d9e0d7201bc2eb016a00dc216404585d6013c07f8059016a38a40c484430089013e07f82eb00b202d4040804581fe0bac02c80b50c2a0224022850301ee04442bb8cfd01f50116175806500b100fe09d908b05ce3bda013c15b038603ec007850300cd007627f8031003a0054038802700570b9c062402789fa086a00ec4f906b100560c680098012191c013801500ee011200ac007231e071400e8015004e000430a863904021e2439b8749005600fc0b283590142495a01fc0d90c8e00fc0a7811100861ad42388503126d00ae0008007231e071430a801500f618e43c487490e6e08e42d6801d0402191c013802b02ca00fc0888d9b06b900ae1ac9257018e2a5c213810e803b191c0278007002a08e43238027003a01ec8c78001038a342c09d8d31005607447958c53060201160b9803e805701840bc40278056001c00a8239001216b4013854f00f601143148227009601f465b81ca8057463c00380150472002432381c5004e000430a86071ee6140c327916105fa0bfc79580190772332c7f38d0b0101009e0028007231e071400a807b0472009c0008615005601fc31c878302b60d7433482ab0f6205e2015d18f0556463c00a807b0002009c0ad817904fa00aa03dc01500f5017e225883b20490056003805f010a17dc0e280b500021e1c040817902760a44821801509561c8c23080c902f5021600385af01f101ce0a281590291013e03b80c28073164c21d817d036a317a013c00701fd0026004804e803301cc042808e8013001c02f8239004e0ee4004860b0b45002605c80a3254e001c02f80091c12020431c801920da00343c18d130cd21bb40578307063200141ae815b010e)) (q (ReplayFast.packedGroup 4 0x3a4c0b385bd04ca013200ec015000e002c27d8079045a0c8400281b502fa164c62c802901250056003800b09f601e400680110f360b5a006c00509420034003800b09f601e404480bd064218dc0e890b9055e00542dd800e802b001c00580bd00ad003e0398f12801b00342d78006801b002c70580068017007c2e5800d0016001c0a6800f2042055a007c04500010036003807920da13fc012400b800a0aac09d800b01f6056c30b800b0006003c07f8503004e004c0ab8021031210fc00a800d1016179c04e835d145a486c3a2874d0e5a1bbc24092210582018a006c00b0c2e000c00981570042062421f80ff001e140c376872b2442003400e8152804f185c005800f0a06000c18a801302ae00840c4802706ba28b46874027813a02fa00ec0dd036100560b5835d025e350c05a400b801a00d40ad815306360054836863b0f3e37e46bf81111966085400980070d7e3d440b281a0800f001c31d802d004e41b400e81c70f4a1c8c0058179005604ea00ec027005a1474003863b05d60074044800b02f204ec21f803e8057475c000400b8016009c8368003003b09ac00e400b800e0bac044818901fe36bc00e8005055e05e4013813b000e18ec016906d0f3e35fc3c4873703720cb42818075001648e46fe8115022605b41dd80fb1ada) (q (ReplayFast.packedGroup 3 0x16000800f0016001c302800d0012070c27d8321000a2914235400f8016003c078800b000e00440c08fe70c99003e00680070012070c00584fb0002003c2368d4508d620ec0678365035a458404f400f801a001c00481c3001613ec0008005001e1c1c7f680e922c20d94025809f0a9e07446678639011a008a007c5af08ce033c06b809f02860acc2244005801a002c26384ab000a00240008615064218dc00b87430eee0d6415781590a5a006c65a815a801b00343cd801d03be000485c80070016001407380bd00320fec0058011000e13ec03c8103028a02840028073036600541908637006e0cb40ae8d15001e) (ReplayFast.packedGroup 2 0x10006011c0034003800a0022000c0050012000430a8002801300340098156800b001c00584fb00f2003400380090386002c00086150022003c30d862903a200140c080150956005c31c82010f3e0d7405684430e52476200bc5af0c0602342d14015800e002c301860509f611b441d80cf0921)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31726 : (runProg 6 (evenMask 217) (s31726,get4 s31726 0) p31726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h72 h76 h90 h94 h100 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4948 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,Z5618,Z1008,Z1008⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,(R u121 Z2953 121)⟩,⟨⟨Z291,(R (R (R Z5202 u26 26) u90 90) u114 114),Z291,Z291⟩,⟨(R Z1203 u8 8),(R Z5730 u124 124),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2212,Z7798,Z2212,Z2212⟩,Z3380⟩,⟨⟨(R u76 Z587 76),(R (R Z5348 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1487,Z6058,Z1487,Z1487⟩,Z2396,Z3653⟩,⟨⟨(R u76 (R u72 Z802 72) 76),(R Z5443 u100 100),(R u76 (R u72 Z802 72) 76),(R u76 (R u72 Z802 72) 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6513,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2661 u119 119),Z3832⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4998 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R (R Z5657 u100 100) u114 114),Z1054,Z1054⟩,⟨Z2038,Z6919,Z2038,Z2038⟩,(R u57 Z3022 57)⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z5256 u100 100) u124 124),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R u57 Z1248 57),(R Z5772 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,(R Z7844 u52 52),Z2237,Z2237⟩,Z3449⟩,⟨⟨Z644,(R (R Z5366 u26 26) u90 90),Z644,Z644⟩,⟨(R Z1575 u63 63),Z6182,(R Z1575 u63 63),(R Z1575 u63 63)⟩,Z2461,Z3708⟩,⟨⟨(R u65 Z856 65),(R Z5496 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6638,Z1820,Z1820⟩,Z2764,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5079 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1093,(R Z5676 u100 100),Z1093,Z1093⟩,⟨(R u57 Z2089 57),(R Z7270 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5314 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1347 28),(R Z5850 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2269,Z3506⟩,⟨⟨Z679,(R (R (R Z5384 u26 26) u90 90) u114 114),Z679,Z679⟩,⟨(R (R Z1653 u92 92) u94 94),Z6322,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R Z2506 u128 128),Z3757⟩,⟨⟨Z922,(R Z5529 u100 100),Z922,Z922⟩,⟨Z1888,(R Z6695 u52 52),Z1888,Z1888⟩,Z2832,(R (R Z4261 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5134 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1135 7),(R (R Z5695 u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),(R Z7562 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3325⟩,⟨⟨(R Z514 u12 12),(R (R Z5331 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1399 28),Z6006,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2336,Z3594⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z6414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2585 u54 54),Z3789⟩,⟨⟨Z971,(R Z5588 u100 100),Z971,Z971⟩,⟨Z1931,(R Z6827 u52 52),Z1931,Z1931⟩,(R Z2930 u128 128),(R Z4469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4954 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1017 u92 92),Z5628,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1981 7),Z6888,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z308 7),(R Z5223 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1219,(R (R Z5741 u114 114) u124 124),Z1219,Z1219⟩,⟨Z2220,Z7808,Z2220,Z2220⟩,Z3386⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6081,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2405,Z3663⟩,⟨⟨(R u1 Z814 1),(R Z5447 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z6526 u52 52),Z1773,Z1773⟩,(R Z2665 u119 119),Z3839⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5027 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5663 u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2047,Z7012,Z2047,Z2047⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u72 Z386 72),Z5264,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u57 Z1254 57),(R Z5794 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2241,Z3469⟩,⟨⟨(R Z650 u69 69),(R (R Z5370 u26 26) u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u127 Z1592 127),Z6206,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2477 u46 46) u64 64),Z3716⟩,⟨⟨Z877,Z5510,Z877,Z877⟩,⟨Z1827,(R Z6650 u119 119),Z1827,Z1827⟩,(R Z2770 u125 125),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5083 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5681 u100 100) u114 114),Z1103,Z1103⟩,⟨(R u57 Z2102 57),(R Z7375 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z440,(R (R Z5318 u26 26) u90 90),Z440,Z440⟩,⟨Z1378,Z5939,Z1378,Z1378⟩,(R (R Z2289 u100 100) u124 124),Z3531⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5388 u26 26) u90 90) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z6342 u52 52),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u57 Z2515 57),Z3762⟩,⟨⟨Z941,Z5544,Z941,Z941⟩,⟨Z1897,(R Z6703 u52 52),Z1897,Z1897⟩,(R Z2851 u63 63),(R (R Z4269 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5151 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5700 u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R Z7628 u52 52),Z2180,Z2180⟩,Z3335⟩,⟨⟨Z519,(R (R Z5335 u26 26) u90 90),Z519,Z519⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z6018,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,(R Z2346 u125 125),Z3611⟩,⟨⟨Z768,(R (R Z5409 u26 26) u90 90),Z768,Z768⟩,⟨Z1720,Z6434,Z1720,Z1720⟩,Z2632,Z3806⟩,⟨⟨Z976,(R (R Z5592 u100 100) u114 114),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z6858,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2939 57),(R Z4935 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4980,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1021 u92 92),(R Z5639 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2965⟩,⟨⟨(R u7 Z316 7),(R Z5245 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1223,Z5754,Z1223,Z1223⟩,⟨Z2226,(R Z7815 u52 52),Z2226,Z2226⟩,Z3422⟩,⟨⟨Z599,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),Z599,Z599⟩,⟨(R u62 Z1510 62),(R Z6094 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2427 u63 63),Z3674⟩,⟨⟨(R u65 Z840 65),(R (R Z5452 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6602,Z1791,Z1791⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5057 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5667 u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2055 u8 8),Z7078,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z395 1),(R Z5290 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R (R Z5805 u114 114) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2245,Z3473⟩,⟨⟨Z654,(R (R Z5375 u26 26) u90 90),Z654,Z654⟩,⟨(R u28 Z1612 28),(R Z6226 u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2487,Z3735⟩,⟨⟨Z902,(R Z5521 u100 100),Z902,Z902⟩,⟨Z1836,Z6673,Z1836,Z1836⟩,(R u126 Z2807 126),Z4139⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5100 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5685 u100 100) u124 124),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z7486 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z473,(R (R Z5322 u26 26) u90 90),Z473,Z473⟩,⟨Z1385,Z5966,Z1385,Z1385⟩,(R Z2318 u46 46),Z3547⟩,⟨⟨(R u7 Z707 7),(R (R Z5393 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z6370,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2547 121),Z3776⟩,⟨⟨Z947,Z5562,Z947,Z947⟩,⟨Z1914,(R Z6729 u52 52),Z1914,Z1914⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4291 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5194 u26 26) u90 90),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1149 7),Z5708,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R Z7665 u52 52),Z2187,Z2187⟩,Z3352⟩,⟨⟨Z535,(R (R (R Z5340 u26 26) u90 90) u100 100),Z535,Z535⟩,⟨Z1455,Z6030,Z1455,Z1455⟩,(R u126 Z2382 126),Z3620⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R (R Z5415 u26 26) u90 90) u124 124),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1728,(R Z6446 u119 119),Z1728,Z1728⟩,Z2642,Z3823⟩,⟨⟨(R u28 Z984 28),Z5598,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,Z6865,Z1953,Z1953⟩,(R u57 Z2943 57),(R (R (R Z4940 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4994 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z5653 u100 100),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6897,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z5251 u100 100),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R u72 Z1227 72),(R Z5759 u124 124),(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨Z2233,(R Z7825 u52 52),Z2233,Z2233⟩,Z3428⟩,⟨⟨Z625,(R (R (R (R Z5361 u26 26) u90 90) u100 100) u124 124),Z625,Z625⟩,⟨Z1553,Z6150,Z1553,Z1553⟩,(R u127 Z2439 127),Z3690⟩,⟨⟨(R u65 Z849 65),(R Z5471 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6622 u52 52),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R Z2740 u54 54),Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5075 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R Z5672 u100 100),Z1081,Z1081⟩,⟨(R u72 Z2076 72),Z7207,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z421 65),(R Z5305 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5833 u124 124),Z1341,Z1341⟩,Z2253,Z3500⟩,⟨⟨Z666,(R (R Z5379 u26 26) u90 90),Z666,Z666⟩,⟨Z1620,Z6266,Z1620,Z1620⟩,(R Z2501 u128 128),Z3741⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5525 u100 100),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1871,(R Z6683 u52 52),Z1871,Z1871⟩,(R Z2821 u114 114),(R (R Z4253 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5127 u100 100),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1126 u94 94),(R Z5690 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7510 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3318⟩,⟨⟨Z484,(R (R Z5327 u26 26) u90 90),Z484,Z484⟩,⟨(R Z1389 u92 92),Z5982,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2325,Z3581⟩,⟨⟨(R u7 Z716 7),(R (R Z5399 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z6394 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2556 u114 114),Z3783⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5575 u114 114) u124 124),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6791 u52 52),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R Z2925 u119 119) u128 128),(R (R Z4303 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z5198 u26 26) u90 90),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1193,(R Z5715 u124 124),Z1193,Z1193⟩,⟨Z2196,(R Z7725 u52 52),Z2196,Z2196⟩,Z3359⟩,⟨⟨(R u76 Z577 76),(R (R Z5344 u26 26) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1470,Z6042,Z1470,Z1470⟩,(R u126 Z2390 126),Z3645⟩,⟨⟨(R u72 Z798 72),Z5427,(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1743,Z6478,Z1743,Z1743⟩,Z2649,Z3828⟩,⟨⟨Z1000,Z5608,Z1000,Z1000⟩,⟨Z1963,(R Z6876 u52 52),Z1963,Z1963⟩,(R u57 Z2948 57),(R (R Z4944 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4949 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,(R Z5619 u114 114),Z1009,Z1009⟩,⟨Z1974,Z6885,Z1974,Z1974⟩,(R u121 Z2955 121)⟩,⟨⟨Z292,(R (R Z5203 u26 26) u90 90),Z292,Z292⟩,⟨(R Z1205 u8 8),(R Z5732 u114 114),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2213,Z7799,Z2213,Z2213⟩,Z3382⟩,⟨⟨(R u76 Z590 76),(R (R Z5349 u26 26) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1490,Z6059,Z1490,Z1490⟩,Z2401,Z3656⟩,⟨⟨(R u76 Z803 76),(R Z5444 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6514,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2662 u119 119),Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4999 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z5658 u100 100),Z1056,Z1056⟩,⟨Z2041,Z6928,Z2041,Z2041⟩,(R u57 Z3032 57)⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z5258,(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R u57 Z1250 57),(R (R Z5777 u114 114) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,(R Z7846 u52 52),Z2238,Z2238⟩,Z3455⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5367 u26 26) u90 90) u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1580,Z6190,Z1580,Z1580⟩,Z2463,Z3710⟩,⟨⟨Z859,(R Z5501 u124 124),Z859,Z859⟩,⟨Z1822,Z6639,Z1822,Z1822⟩,(R (R Z2766 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5080 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1098 u54 54),(R Z5677 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2095 57),(R Z7288 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1348 28),(R (R Z5855 u114 114) u124 124),(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R u76 Z2272 76),Z3517⟩,⟨⟨Z680,(R (R Z5385 u26 26) u90 90),Z680,Z680⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6330,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2507,Z3759⟩,⟨⟨Z926,(R (R Z5530 u100 100) u124 124),Z926,Z926⟩,⟨Z1893,(R Z6698 u119 119),Z1893,Z1893⟩,Z2848,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5135 u100 100),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u7 Z1137 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u46 46),(R Z7586 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3326⟩,⟨⟨(R Z515 u12 12),(R (R Z5332 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1401 28),Z6009,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R Z2342 u125 125),Z3595⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z6418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2586 u52 52) u54 54),Z3801⟩,⟨⟨(R u28 Z972 28),(R Z5589 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,(R Z6837 u52 52),Z1937,Z1937⟩,(R u57 Z2935 57),(R (R Z4905 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4967 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1018 u92 92),(R Z5630 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1984 7),Z6889,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z309 7),(R Z5233 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u72 Z1220 72),(R Z5745 u124 124),(R u72 Z1220 72),(R u72 Z1220 72)⟩,⟨Z2222,(R Z7810 u52 52),Z2222,Z2222⟩,Z3388⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z5354 u26 26) u90 90) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1499 u125 125),Z6082,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2406,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5449 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z6527 u52 52),Z1787,Z1787⟩,Z2699,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5040 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5664 u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z2052 u8 8),(R Z7014 u52 52),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z387,(R Z5266 u124 124),Z387,Z387⟩,⟨(R Z1256 u26 26),(R Z5796 u114 114),(R Z1256 u26 26),(R Z1256 u26 26)⟩,Z2242,Z3470⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5371 u26 26) u90 90) u124 124),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1600 u79 79) u87 87),Z6214,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R (R Z2478 u46 46) u64 64),Z3718⟩,⟨⟨Z883,Z5513,Z883,Z883⟩,⟨Z1829,Z6654,Z1829,Z1829⟩,(R (R Z2771 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨Z87,(R (R Z5084 u26 26) u90 90),Z87,Z87⟩,⟨Z1105,(R Z5682 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z7390 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5319 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1379,Z5954,Z1379,Z1379⟩,Z2295,Z3534⟩,⟨⟨(R Z702 u94 94),(R (R Z5390 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,(R Z6343 u52 52),Z1659,Z1659⟩,(R u57 Z2516 57),Z3763⟩,⟨⟨Z942,(R Z5549 u124 124),Z942,Z942⟩,⟨Z1902,(R (R Z6710 u52 52) u119 119),Z1902,Z1902⟩,Z2878,(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5181 u114 114) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5702 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,(R Z7630 u52 52),Z2183,Z2183⟩,Z3337⟩,⟨⟨(R u76 Z522 76),(R (R Z5336 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1447,(R Z6022 u52 52),Z1447,Z1447⟩,(R Z2347 u125 125),Z3613⟩,⟨⟨Z774,(R (R (R Z5410 u26 26) u90 90) u124 124),Z774,Z774⟩,⟨Z1723,Z6435,Z1723,Z1723⟩,(R Z2634 u52 52),Z3808⟩,⟨⟨(R u28 Z978 28),(R Z5593 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6859,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2940 57),(R (R Z4937 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4985 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1022 u92 92),(R (R Z5641 u114 114) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z5247 u100 100),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u72 Z1224 72),(R Z5755 u114 114),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z2228,(R (R Z7817 u52 52) u119 119),Z2228,Z2228⟩,Z3424⟩,⟨⟨Z609,(R (R (R Z5358 u26 26) u90 90) u100 100),Z609,Z609⟩,⟨(R u62 Z1515 62),(R Z6098 u119 119),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2428,Z3675⟩,⟨⟨(R u65 Z843 65),(R Z5462 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z6610,Z1805,Z1805⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5071 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5668 u100 100),Z1076,Z1076⟩,⟨Z2070,Z7158,Z2070,Z2070⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z398 1),(R Z5296 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5809 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2247,Z3489⟩,⟨⟨Z657,(R (R (R Z5376 u26 26) u90 90) u114 114),Z657,Z657⟩,⟨Z1614,(R Z6227 u52 52),Z1614,Z1614⟩,Z2489,Z3737⟩,⟨⟨(R Z911 u90 90),(R Z5522 u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1839 u52 52),Z6674,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u126 Z2812 126),Z4179⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R (R Z5687 u100 100) u114 114),Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z7493,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z477 76),(R (R Z5323 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1386,Z5970,Z1386,Z1386⟩,(R Z2319 u46 46),Z3548⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z6374,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2548 121),Z3778⟩,⟨⟨Z952,(R Z5564 u124 124),Z952,Z952⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6746 u52 52),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5195 u26 26) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1182,Z5710,Z1182,Z1182⟩,⟨Z2188,(R Z7671 u52 52),Z2188,Z2188⟩,Z3353⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5341 u26 26) u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1461,Z6031,Z1461,Z1461⟩,(R u126 Z2384 126),Z3632⟩,⟨⟨(R u76 (R u72 Z795 72) 76),Z5418,(R u76 (R u72 Z795 72) 76),(R u76 (R u72 Z795 72) 76)⟩,⟨Z1729,Z6462,Z1729,Z1729⟩,Z2643,Z3824⟩,⟨⟨(R u28 Z987 28),Z5600,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,(R Z6867 u52 52),Z1957,Z1957⟩,(R u57 Z2945 57),(R (R Z4941 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4995 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5654 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6898,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z5252 u100 100) u114 114),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R u72 Z1228 72),(R Z5766 u124 124),(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z2234,(R Z7828 u52 52),Z2234,Z2234⟩,Z3430⟩,⟨⟨Z631,(R (R Z5363 u26 26) u90 90),Z631,Z631⟩,⟨Z1554,Z6155,Z1554,Z1554⟩,(R (R Z2449 u79 79) u103 103),Z3691⟩,⟨⟨(R u65 Z851 65),Z5476,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6626 u119 119),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R Z2741 u54 54),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5076 u26 26) u90 90) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5673 u100 100),Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7225 u52 52),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z422 65),(R Z5308 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1342 28),(R (R Z5841 u114 114) u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2254,Z3501⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5380 u26 26) u90 90) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1623 28),Z6279,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R Z2503 u128 128),Z3750⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5526 u100 100) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1873,(R Z6686 u119 119),Z1873,Z1873⟩,Z2826,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5128 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1127 u94 94),(R (R Z5691 u100 100) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7520 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5328 u26 26) u90 90) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1390 u92 92),Z5986,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2330,Z3589⟩,⟨⟨(R u7 Z719 7),(R (R Z5400 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z6398 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2570,Z3784⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z5579 u124 124),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1924,(R Z6804 u52 52),Z1924,Z1924⟩,(R (R Z2926 u119 119) u128 128),(R (R (R Z4305 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z5199 u26 26) u90 90),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1195,Z5718,Z1195,Z1195⟩,⟨Z2198,(R Z7728 u52 52),Z2198,Z2198⟩,Z3372⟩,⟨⟨(R u76 Z579 76),(R (R Z5345 u26 26) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1472,Z6046,Z1472,Z1472⟩,(R u126 Z2391 126),Z3647⟩,⟨⟨(R u72 Z799 72),(R Z5431 u100 100),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1756,(R Z6486 u52 52),Z1756,Z1756⟩,Z2655,Z3829⟩,⟨⟨Z1002,Z5610,Z1002,Z1002⟩,⟨Z1969,(R Z6879 u52 52),Z1969,Z1969⟩,(R u121 Z2949 121),(R (R Z4945 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1012,(R Z5623 u124 124),Z1012,Z1012⟩,⟨Z1975,Z6886,Z1975,Z1975⟩,(R u121 Z2956 121)⟩,⟨⟨Z293,(R (R Z5204 u26 26) u90 90),Z293,Z293⟩,⟨(R Z1206 u8 8),(R Z5736 u124 124),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2217,(R Z7801 u52 52),Z2217,Z2217⟩,Z3384⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5350 u26 26) u90 90) u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6070,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2402,Z3658⟩,⟨⟨(R u72 Z804 72),(R Z5445 u100 100),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6515,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2663,Z3835⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5000 u100 100) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1058,(R Z5660 u100 100),Z1058,Z1058⟩,⟨Z2042,Z6941,Z2042,Z2042⟩,(R u57 Z3033 57)⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z5259,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R u57 Z1251 57),(R Z5784 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2239,(R Z7849 u52 52),Z2239,Z2239⟩,Z3456⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5368 u26 26) u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u127 Z1583 127),Z6198,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2472,Z3712⟩,⟨⟨Z864,(R Z5506 u124 124),Z864,Z864⟩,⟨Z1823,(R Z6646 u52 52),Z1823,Z1823⟩,(R (R Z2767 u119 119) u125 125),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5081 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1100 u54 54),(R (R Z5678 u100 100) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2099 57),Z7303,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5316 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1349 28),(R (R Z5858 u114 114) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u76 Z2275 76),Z3519⟩,⟨⟨Z683,(R (R Z5386 u26 26) u90 90),Z683,Z683⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6334,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u57 Z2509 57),Z3760⟩,⟨⟨Z938,(R Z5540 u124 124),Z938,Z938⟩,⟨Z1894,(R Z6699 u119 119),Z1894,Z1894⟩,(R Z2849 u63 63),(R (R (R Z4265 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5138,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5698 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z7603 u52 52),Z2171,Z2171⟩,Z3328⟩,⟨⟨(R Z517 u12 12),(R (R Z5333 u26 26) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1403 28),Z6010,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2344 u125 125),Z3596⟩,⟨⟨Z758,(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),Z758,Z758⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,Z2613,Z3803⟩,⟨⟨Z973,(R Z5590 u100 100),Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6854 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2936 57),(R (R Z4921 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4973 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1019,(R Z5632 u114 114),Z1019,Z1019⟩,⟨(R u7 Z1986 7),Z6890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z314 7),(R Z5235 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1221,(R Z5748 u124 124),Z1221,Z1221⟩,⟨Z2223,(R Z7813 u52 52),Z2223,Z2223⟩,Z3390⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u62 Z1504 62),Z6086,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2408,Z3671⟩,⟨⟨(R u1 Z819 1),(R Z5450 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1788,(R Z6530 u119 119),Z1788,Z1788⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5045 u114 114) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5665 u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z2053 u8 8),(R Z7029 u52 52),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u1 Z389 1),(R Z5275 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z5799,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2243,Z3471⟩,⟨⟨Z652,(R (R Z5373 u26 26) u90 90),Z652,Z652⟩,⟨Z1606,Z6218,Z1606,Z1606⟩,(R (R Z2480 u46 46) u64 64),Z3719⟩,⟨⟨(R Z885 u26 26),(R Z5515 u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1831,Z6659,Z1831,Z1831⟩,(R u126 Z2800 126),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5085 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z5683 u100 100),Z1106,Z1106⟩,⟨(R u121 Z2115 121),(R Z7481 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z467 76),(R (R Z5320 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1381,Z5958,Z1381,Z1381⟩,Z2310,Z3545⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),Z6350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3764⟩,⟨⟨Z943,(R Z5557 u124 124),Z943,Z943⟩,⟨Z1903,(R (R Z6711 u52 52) u119 119),Z1903,Z1903⟩,Z2888,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5190 u124 124),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z7636,Z2185,Z2185⟩,Z3341⟩,⟨⟨(R u76 Z523 76),(R (R Z5337 u26 26) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1450,(R Z6026 u119 119),Z1450,Z1450⟩,(R u126 Z2377 126),Z3615⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5412 u26 26) u90 90),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1724,(R Z6442 u52 52),Z1724,Z1724⟩,(R Z2635 u52 52),Z3818⟩,⟨⟨(R u28 Z981 28),(R Z5594 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,(R Z6861 u52 52),Z1951,Z1951⟩,(R u57 Z2941 57),(R (R Z4938 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4991 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z5643,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R Z5248 u100 100),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u72 Z1225 72),Z5757,(R u72 Z1225 72),(R u72 Z1225 72)⟩,⟨Z2230,(R Z7821 u52 52),Z2230,Z2230⟩,Z3425⟩,⟨⟨Z615,(R (R (R Z5359 u26 26) u90 90) u100 100),Z615,Z615⟩,⟨(R u62 Z1516 62),Z6138,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u127 Z2430 127),Z3677⟩,⟨⟨(R u65 Z845 65),Z5464,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6614,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2719,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5073 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5669 u100 100),Z1077,Z1077⟩,⟨(R u72 Z2071 72),(R Z7165 u52 52),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z5298 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5814 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2248,Z3495⟩,⟨⟨Z658,(R (R Z5377 u26 26) u90 90),Z658,Z658⟩,⟨(R u28 Z1617 28),Z6234,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2491,Z3738⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R Z5523 u100 100),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R Z1842 u52 52),Z6675,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u126 Z2813 126),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5113 u124 124),Z141,Z141⟩,⟨Z1118,(R Z5688 u100 100),Z1118,Z1118⟩,⟨(R u121 Z2123 121),(R Z7499 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u76 Z479 76),(R (R Z5324 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1387,Z5974,Z1387,Z1387⟩,(R Z2320 u46 46),Z3550⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z6382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2550 121),Z3780⟩,⟨⟨Z958,(R Z5566 u114 114),Z958,Z958⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6762 u52 52),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2916,(R (R Z4297 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z5196 u26 26) u90 90) u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1186,Z5712,Z1186,Z1186⟩,⟨Z2189,Z7708,Z2189,Z2189⟩,Z3355⟩,⟨⟨(R u76 Z573 76),(R (R Z5342 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1464,Z6034,Z1464,Z1464⟩,(R u126 Z2386 126),Z3642⟩,⟨⟨(R u76 Z796 76),(R Z5419 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1732,Z6466,Z1732,Z1732⟩,Z2647,Z3826⟩,⟨⟨Z997,Z5601,Z997,Z997⟩,⟨Z1959,(R Z6872 u52 52),Z1959,Z1959⟩,(R u57 Z2946 57),(R (R Z4942 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4996 u100 100) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5655 u100 100),Z1046,Z1046⟩,⟨Z2030,(R Z6899 u52 52),Z2030,Z2030⟩,(R u57 Z3020 57)⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z5253 u100 100),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R Z1230 u87 87),(R Z5768 u114 114),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2235,(R (R Z7832 u52 52) u119 119),Z2235,Z2235⟩,Z3443⟩,⟨⟨Z632,(R (R Z5364 u26 26) u90 90),Z632,Z632⟩,⟨Z1564,(R Z6162 u52 52),Z1564,Z1564⟩,Z2454,Z3696⟩,⟨⟨(R u65 Z853 65),(R Z5479 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6633,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R Z2744 u54 54),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5077 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1087,(R (R Z5674 u100 100) u114 114),Z1087,Z1087⟩,⟨Z2083,(R Z7246 u52 52),Z2083,Z2083⟩,(R u62 Z3183 62)⟩,⟨⟨(R u65 Z424 65),(R Z5310 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1344 28),(R Z5845 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2256,Z3503⟩,⟨⟨(R Z676 u46 46),(R (R Z5382 u26 26) u90 90),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1630 u64 64),Z6305,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R Z2504 u128 128),Z3754⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5527 u100 100),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1879,Z6691,Z1879,Z1879⟩,Z2828,(R (R Z4257 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5131 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1128 u94 94),(R (R Z5693 u100 100) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2157 u46 46),(R Z7550 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3322⟩,⟨⟨Z493,(R (R Z5329 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1391 u92 92),Z5998,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2332,Z3591⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5401 u26 26) u90 90) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z6402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2581 u52 52) u54 54),Z3786⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5582 u124 124),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1925,(R Z6816 u52 52),Z1925,Z1925⟩,(R (R Z2928 u119 119) u128 128),(R (R (R Z4307 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z5200 u26 26) u90 90),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1197,(R Z5719 u114 114),Z1197,Z1197⟩,⟨Z2207,(R Z7774 u52 52),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1484,Z6050,Z1484,Z1484⟩,(R u126 Z2393 126),Z3649⟩,⟨⟨Z800,Z5434,Z800,Z800⟩,⟨(R (R Z1759 u100 100) u114 114),Z6502,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2659,Z3830⟩,⟨⟨Z1003,(R Z5611 u114 114),Z1003,Z1003⟩,⟨Z1971,(R Z6881 u52 52),Z1971,Z1971⟩,(R u121 Z2951 121),(R (R (R Z4946 u26 26) u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4953,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1015,Z5627,Z1015,Z1015⟩,⟨Z1976,Z6887,Z1976,Z1976⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5206 u26 26) u90 90) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1207 u8 8),(R Z5738 u114 114),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2219,(R Z7806 u52 52),Z2219,Z2219⟩,Z3385⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6074,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2403,Z3661⟩,⟨⟨Z811,(R Z5446 u100 100),Z811,Z811⟩,⟨Z1765,Z6518,Z1765,Z1765⟩,(R Z2664 u119 119),Z3837⟩⟩,⟨⟨⟨Z35,(R Z5010 u124 124),Z35,Z35⟩,⟨Z1067,(R (R Z5661 u100 100) u124 124),Z1067,Z1067⟩,⟨Z2044,Z6942,Z2044,Z2044⟩,(R u57 Z3034 57)⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z5262 u114 114),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u57 Z1253 57),(R Z5786 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2240,Z3458⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5369 u26 26) u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u127 Z1586 127),Z6202,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R Z2475 u46 46) u64 64),Z3713⟩,⟨⟨Z871,(R Z5509 u100 100),Z871,Z871⟩,⟨Z1825,(R Z6647 u52 52),Z1825,Z1825⟩,(R (R Z2769 u119 119) u125 125),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5082 u26 26) u90 90) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u54 54),(R Z5680 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2100 57),Z7373,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3207 126)⟩,⟨⟨Z436,(R (R Z5317 u26 26) u90 90),Z436,Z436⟩,⟨Z1358,Z5895,Z1358,Z1358⟩,(R u76 Z2281 76),Z3522⟩,⟨⟨(R Z699 u94 94),(R (R Z5387 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6335,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2512 57),Z3761⟩,⟨⟨Z940,Z5543,Z940,Z940⟩,⟨Z1896,(R Z6702 u52 52),Z1896,Z1896⟩,(R Z2850 u63 63),(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5142 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5699 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z7625 u52 52),Z2177,Z2177⟩,Z3331⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5334 u26 26) u90 90) u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1412 28),Z6014,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R Z2345 u125 125),Z3606⟩,⟨⟨Z762,(R (R Z5408 u26 26) u90 90),Z762,Z762⟩,⟨Z1715,Z6430,Z1715,Z1715⟩,Z2630,Z3805⟩,⟨⟨(R u28 Z975 28),(R Z5591 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6856,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2938 57),(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4979 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1020 u92 92),(R Z5636 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z5241 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u72 Z1222 72),(R Z5750 u124 124),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z2224,(R Z7814 u119 119),Z2224,Z2224⟩,Z3413⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u62 Z1509 62),Z6087,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2426 u63 63),Z3672⟩,⟨⟨(R u1 Z823 1),(R Z5451 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z6595 u52 52),Z1790,Z1790⟩,(R (R Z2714 u114 114) u124 124),Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5052 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u69 69),(R (R Z5666 u100 100) u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2054 u8 8),Z7064,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z392 1),(R Z5283 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5800 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2244,Z3472⟩,⟨⟨Z653,(R (R Z5374 u26 26) u90 90),Z653,Z653⟩,⟨(R u28 Z1611 28),Z6219,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2485,Z3733⟩,⟨⟨Z891,(R Z5519 u124 124),Z891,Z891⟩,⟨Z1833,(R Z6666 u52 52),Z1833,Z1833⟩,(R u126 Z2806 126),(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5086 u26 26) u90 90) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5684 u100 100),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z7484 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1384,Z5962,Z1384,Z1384⟩,(R Z2316 u46 46),Z3546⟩,⟨⟨(R Z704 u94 94),(R (R Z5392 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1666 1),Z6358,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2544 121),Z3775⟩,⟨⟨Z945,(R Z5560 u114 114),Z945,Z945⟩,⟨Z1905,Z6713,Z1905,Z1905⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5193 u26 26) u90 90),Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5705 u100 100) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,Z7662,Z2186,Z2186⟩,Z3351⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1453,Z6029,Z1453,Z1453⟩,(R u126 Z2380 126),Z3619⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R (R Z5413 u26 26) u90 90) u124 124),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1726,(R Z6443 u52 52),Z1726,Z1726⟩,(R Z2637 u52 52),Z3821⟩,⟨⟨Z982,(R (R Z5596 u100 100) u124 124),Z982,Z982⟩,⟨Z1952,Z6864,Z1952,Z1952⟩,(R u57 Z2942 57),(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4993 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z5648 u124 124),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6896,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z5250 u100 100),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1226,Z5758,Z1226,Z1226⟩,⟨Z2232,Z7823,Z2232,Z2232⟩,Z3427⟩,⟨⟨Z620,(R (R (R Z5360 u26 26) u90 90) u100 100),Z620,Z620⟩,⟨(R u62 Z1520 62),Z6142,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u127 Z2433 127),Z3689⟩,⟨⟨(R u65 Z847 65),Z5466,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6615,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2735,Z3862⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5074 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1078,(R (R Z5670 u100 100) u124 124),Z1078,Z1078⟩,⟨(R u72 Z2072 72),(R Z7168 u52 52),(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z5301 u114 114) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R Z5830 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2250,Z3498⟩,⟨⟨Z663,(R (R Z5378 u26 26) u90 90),Z663,Z663⟩,⟨(R u28 Z1618 28),Z6262,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2498,Z3739⟩,⟨⟨(R Z913 u114 114),(R Z5524 u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1844 u52 52),(R Z6682 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u126 Z2818 126),(R Z4245 u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5115 u100 100),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1124 u94 94),(R Z5689 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z7505,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3317⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5325 u26 26) u90 90) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1388 u92 92),Z5978,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2323,Z3559⟩,⟨⟨(R u7 Z714 7),(R (R Z5398 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z6386,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2551 121),Z3782⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5573 u114 114),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6777 u52 52),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z2923,(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z5197 u26 26) u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1189,Z5714,Z1189,Z1189⟩,⟨Z2194,(R Z7716 u52 52),Z2194,Z2194⟩,Z3357⟩,⟨⟨(R u76 Z574 76),(R (R Z5343 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1469,Z6038,Z1469,Z1469⟩,(R u126 Z2388 126),Z3644⟩,⟨⟨(R u76 Z797 76),Z5423,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1734,Z6474,Z1734,Z1734⟩,Z2648,Z3827⟩,⟨⟨Z999,Z5603,Z999,Z999⟩,⟨Z1962,Z6874,Z1962,Z1962⟩,(R u57 Z2947 57),(R (R Z4943 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4997 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5656 u100 100),Z1049,Z1049⟩,⟨Z2036,(R Z6900 u119 119),Z2036,Z2036⟩,(R u57 Z3021 57)⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z5254 u100 100),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1235,Z5771,Z1235,Z1235⟩,⟨Z2236,(R Z7835 u52 52),Z2236,Z2236⟩,Z3446⟩,⟨⟨Z635,(R (R Z5365 u26 26) u90 90),Z635,Z635⟩,⟨Z1574,Z6178,Z1574,Z1574⟩,Z2459,Z3707⟩,⟨⟨(R u65 Z854 65),(R Z5492 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6634,Z1819,Z1819⟩,Z2755,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5078 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5675 u100 100),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z7263 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u65 Z427 65),(R (R Z5313 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1346 28),(R Z5848 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2259,Z3505⟩,⟨⟨(R Z677 u46 46),(R (R Z5383 u26 26) u90 90),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1640,Z6318,Z1640,Z1640⟩,(R Z2505 u128 128),Z3756⟩,⟨⟨Z917,(R Z5528 u100 100),Z917,Z917⟩,⟨Z1885,(R Z6694 u52 52),Z1885,Z1885⟩,Z2829,(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5132 u100 100) u114 114),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u7 Z1132 7),(R (R Z5694 u100 100) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u46 46),(R Z7559 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3323⟩,⟨⟨Z506,(R (R Z5330 u26 26) u90 90),Z506,Z506⟩,⟨(R Z1392 u92 92),Z6002,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2334,Z3593⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z6406,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2582 u52 52) u54 54),Z3787⟩,⟨⟨Z970,(R Z5587 u100 100),Z970,Z970⟩,⟨Z1928,Z6822,Z1928,Z1928⟩,(R (R Z2929 u119 119) u128 128),Z4441⟩⟩,⟨⟨⟨Z290,(R (R Z5201 u26 26) u90 90),Z290,Z290⟩,⟨Z1200,(R Z5723 u124 124),Z1200,Z1200⟩,⟨Z2210,(R Z7792 u52 52),Z2210,Z2210⟩,Z3375⟩,⟨⟨(R u76 Z583 76),(R (R Z5347 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1485,Z6057,Z1485,Z1485⟩,(R u126 Z2394 126),Z3651⟩,⟨⟨(R u76 (R u72 Z801 72) 76),Z5435,(R u76 (R u72 Z801 72) 76),(R u76 (R u72 Z801 72) 76)⟩,⟨(R Z1760 u100 100),Z6506,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2660 u119 119),Z3831⟩,⟨⟨Z1006,(R Z5615 u124 124),Z1006,Z1006⟩,⟨Z1972,(R (R Z6883 u52 52) u119 119),Z1972,Z1972⟩,(R u121 Z2952 121),(R (R Z4947 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31726 ok31726)
