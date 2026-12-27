import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s42166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 9150620983040286703660) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132901) (lf 1103472078725873686) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8855211860285916020764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094493458444) (lf 1117004865827602486) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130307900137643) (lf 1130522264866586662) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 119858310889516) (lf 62125695672337) (lf 62125695672337)) (node (lf 9002984002601856041108) (lf 1053965471798083660) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974947) (lf 8559964864919107715080) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 1053936877918584843) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 131956025983066) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 9150666053121420951658) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056429) (lf 747682203089240090) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 954846689523843096) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489704943750) (lf 8855274923874838855732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 1130493676758532122) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 954848888547098652) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1080983764853276726) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 138000521101360) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136283283) (lf 10201653272) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1026943874570682452) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 7969660049559096819724) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 123158993141771) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 810742494550982700) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1103472077786349576) (lf 6241869901) (lf 6241869901)) (node (lf 17248952545) (lf 7453376409769309945894) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 9150539907251877609496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127557845942408) (lf 9150539922645040398388) (lf 127557845942408) (lf 127557845942408)) (node (lf 9076870068535266394278) (lf 137999849668640) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 3359079) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 1008918477186629660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271052884099088) (lf 9150503897146556252218) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192090831) (lf 134703328395332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309060) (lf 12080701492) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025196665124454420) (lf 119859250413626) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882073) (lf 9150566962934502342742) (lf 66526426882073) (lf 66526426882073)) (node (lf 991351) (lf 7231889365801174908940) (lf 991351) (lf 991351))) (node (node (lf 981871590655615122) (lf 1080983764853276683) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5570617411) (lf 1035922479140749356) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708973774) (lf 1130488178260787212) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211529) (lf 8781695125257353756746) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 119857237147676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 8634103146174271488052) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175145191) (lf 1130500274499485732) (lf 16175145191) (lf 16175145191))) (node (node (lf 11879456909) (lf 3441009) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 1080987066341130268) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 9150611983537613340730) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 1130534361910591562) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (node (lf 8120623129) (lf 15034122324) (lf 8120623129) (lf 8120623129)) (node (lf 123709622493337) (lf 8634112174264247173210) (lf 123709622493337) (lf 123709622493337)) (node (lf 8121147481) (lf 8560054943508725055508) (lf 8121147481) (lf 8121147481))) (node (node (lf 86322065875085) (lf 1117021358502264843) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 8634031084182186917932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504023779) (lf 137998641659924) (lf 15504023779) (lf 15504023779)) (lf 3162391)))) (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 954862082686631988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074085041039229092) (lf 1130500273559961622) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000833945388945089052676) (lf 3293521) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 7527082315773431414812) (lf 102816082665643) (lf 102816082665643)) (node (lf 129756131049668) (lf 1026937269984591926) (lf 129756131049668) (lf 129756131049668)) (node (lf 129207851638955) (lf 1130507971483648042) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46731190509587) (lf 3441021) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369155862660497424) (lf 128654404042796) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232775721031) (lf 8634103159368411021388) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 119307280490633) (lf 963869285364187188) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227823600260169882) (lf 15705309290) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765570287955624935450) (lf 137999850315814) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 140754267570412) (lf 1044926379994693664) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 1035911484024471576) (lf 12013838499) (lf 12013838499)) (node (lf 15638143175) (lf 8412634130898297126964) (lf 15638143175) (lf 15638143175)) (node (lf 128108608643239) (lf 1130507970409906202) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647179) (lf 3490139) (lf 647179) (lf 647179)) (node (lf 33538124898317) (lf 1053928081825644572) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893198023) (lf 131956428636214) (lf 13893198023) (lf 13893198023)) (node (lf 8855504637150434525356) (lf 1130534360165761072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190661) (lf 954846689523597323) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 13690830902) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1117015867118256212) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 6125012663782550487052) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 123159530496084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844126878) (lf 1008905284120641580) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241755165) (lf 1130512367248523272) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1071947978161913894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 1053965468308422680) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 9150548929844295155764) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 134703328296992) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837191354318982) (lf 3228009) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739076749) (lf 1008922875233206300) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 8043744288718243676218) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994831) (lf 1130534361507938372) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84022336846697872777953286) (lf 13690830859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 128655343566906) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509781) (lf 1080987070233444438) (lf 123709622509781) (lf 123709622509781)) (node (lf 974951) (lf 8781541968785162420236) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 128657893941354) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8043618180232095678508) (lf 13624713411) (lf 13624713411)) (node (lf 1004422578034032798) (lf 1130494775330652172) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326217) (lf 8781695132953935151192) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95668720124038) (lf 128653330300956) (lf 95668720124038) (lf 95668720124038)) (node (lf 1053955576194228418) (lf 9150620987438333214772) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16712016101) (lf 1103500666968145956) (lf 16712016101) (lf 16712016101))) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 8855464061865049227292) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 9150639005135377612858) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074417) (lf 138004682096720) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143619768329) (lf 16643981323) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638710399003) (lf 131955623329876) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711950553) (lf 1053967672163516516) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 909808493958610964) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86321998758028) (lf 8412417942723020161048) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 9150548925446248644652) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1103486372243030036) (lf 15772475619) (lf 15772475619)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 10625473221738958618640) (lf 8855211858086892765208) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893165251) (lf 1035926877187260468) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 137998776270870) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 1008905283046899740) (lf 129205167038635) (lf 129205167038635)) (node (lf 129756131000460) (lf 1117009263874179126) (lf 129756131000460) (lf 129756131000460)) (node (lf 9224435015574619766954) (lf 1103500667370799146) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46731190509573) (lf 3359103) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686383) (lf 102266661453876) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 9150639015030982262860) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267))) (node (node (lf 972861642219094152) (lf 15033491510) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 128658162139236) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 16845283408) (lf 122610245066907) (lf 122610245066907)) (node (lf 7449862207) (lf 1044943972181000224) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 7527109335172172431384) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 9150503893848021368884) (lf 14564237449) (lf 14564237449)) (node (lf 135805324288167) (lf 1130514567479771162) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647215) (lf 3342687) (lf 647215) (lf 647215)) (node (lf 11068316686594672508940) (lf 8043618171436002656284) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040714439) (lf 1053968763756265526) (lf 16040714439) (lf 16040714439)) (node (lf 7584211047) (lf 138001460625470) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108525670533) (lf 1080947480969019403) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 1835062) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 9150611997831264501844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958565) (lf 747674506507845644) (lf 958565) (lf 958565))) (node (node (lf 120407194837147) (lf 1117009264881107028) (lf 120407194837147) (lf 120407194837147)) (node (lf 2097342) (lf 8855247897879028072492) (lf 2097342) (lf 2097342)) (node (lf 12913148743045081579550) (lf 1130525561388253192) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3252619) (lf 972874282441506864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 9150638986443679940632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291179273090748661770) (lf 8855419039062914973748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 134704670638112) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 3457387) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 9150539909450900865052) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 8486484160886587736122) (lf 6107586579) (lf 6107586579)) (node (lf 8855513644349823500462) (lf 1103509465343000646) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546408279781031942) (lf 1835015) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 119860458373196) (lf 4228309015) (lf 4228309015)) (node (lf 15101272279) (lf 9150621006130030886998) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 8559964871516177481748) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521691) (lf 136354475335800) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161600707) (lf 1008918478260371500) (lf 14161600707) (lf 14161600707)) (node (lf 140752589668568) (lf 1130512367516958732) (lf 140752589668568) (lf 140752589668568)) (lf 3293453))) (node (node (node (lf 1188963496839159814) (lf 3195211) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1035923583015338118) (lf 774704901438930972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1026922976333217846) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 8855491083462813499420) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 8634031101774372962380) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837160) (lf 1130534363252768862) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48929945346057) (lf 837764092583575563) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 126458199326806) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187843240088) (lf 1080990369439416422) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1153058410180968664) (lf 999881586956828694) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 2214846487) (lf 98966247473176) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 1026943871886327852) (lf 15369609413) (lf 15369609413)) (node (lf 15772442787) (lf 1130514567077117972) (lf 15772442787) (lf 15772442787)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 8412526029114077249560) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 8043618184630142189620) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 1130534358420930582) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 774704907479523460) (lf 3408215) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053944579064430763) (lf 8855247889082935050268) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6376005711) (lf 1117010363385823286) (lf 6376005711) (lf 6376005711)) (node (lf 15906726093) (lf 1130534359763107882) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686353) (lf 119858847760436) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 9150548947436481200212) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 1026922976333217803) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 131956831289446) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967331803290) (lf 1130485978969063432) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 210014103650366) (lf 7231889378995314442276) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1409392645) (lf 3326257) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1008922874964770840) (lf 1351717) (lf 1351717)) (node (lf 118760544960648) (lf 8412670159695316156468) (lf 118760544960648) (lf 118760544960648)) (node (lf 135805726941383) (lf 1103509462390210586) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 3424613) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 8633913981795782049820) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 1117024657037197366) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449960495) (lf 1130534361105285182) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822122132367603810436) (lf 1053928081825431563) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074917) (lf 16107044918) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 9150639019429028773972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 7453223273088327909388) (lf 2007269) (lf 2007269))) (node (node (lf 120407194820755) (lf 1117010363385823243) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 954857684640120876) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 1103463281961631756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3449251) (lf 8781560015069509140550) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 10469425180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509478091) (lf 1053965470187470900) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404901) (lf 138004682096672) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 3309935) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1026943872825851962) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 1103500669518282826) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 15435874315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 128656551526476) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 1035951074228093018) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 747678904554356756) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 1080989262411497483) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1103509461450686476) (lf 6913040483) (lf 6913040483)) (lf 3260687))) (node (node (node (lf 106507) (lf 3440973) (lf 106507) (lf 106507)) (node (lf 58826892337187) (lf 1008900885000323100) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 123158993141814) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545428901930) (lf 1130511269750145062) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 102266124582956) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 1008926176989364300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731804336) (lf 7969660047360073564168) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1677893641) (lf 123156846141484) (lf 1677893641) (lf 1677893641)) (node (lf 11584834533905444192282) (lf 15034171482) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52233044189211) (lf 1117024664016584816) (lf 52233044189211) (lf 52233044189211)) (node (lf 958525) (lf 8560145016600784257046) (lf 958525) (lf 958525))) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 1117015864433901612) (lf 15369543813) (lf 15369543813)) (node (lf 13134604255219359170596) (lf 1130525562193559572) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3522845))))) (node (node (node (node (node (lf 155653) (lf 3293473) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 9150638997438796218412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 1130493676490096662) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42333143932933) (lf 3211601) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884532267570048622602) (lf 9150359765465805717532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249052438445024641036) (lf 963886874261880886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131407411962059) (lf 1130525563401519142) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 15033794604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098995421161226388) (lf 1080987069562355788) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974931) (lf 972852292208558088) (lf 974931) (lf 974931))) (node (node (lf 5972893705) (lf 1080958476085461003) (lf 5972893705) (lf 5972893705)) (node (lf 1126004372998078618) (lf 136354072559706) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 50033349713947) (lf 137998105485324) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105589) (lf 891797393312579610) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335431) (lf 3375405) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 963853888912801816) (lf 6644129827) (lf 6644129827)) (node (lf 14564253893) (lf 9150422829054728552500) (lf 14564253893) (lf 14564253893)) (node (lf 108203214782563847118798886) (lf 1130494776270176282) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139275) (lf 3391835) (lf 139275) (lf 139275)) (node (lf 33538393350187) (lf 981870486713974812) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 125359358771254) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 1130522265537675312) (lf 15906676941) (lf 15906676941))) (node (node (lf 86321931657349) (lf 774702701744422923) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187603) (lf 131953475846196) (lf 3557187603) (lf 3557187603)) (node (lf 122609976631495) (lf 1035951073825439828) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 8191020978444014092300) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 1026932871938015243) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 7527082324569524437036) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869853) (lf 1130493675550572552) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 8560199068592405823526) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 1008923974476415000) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1008923976355463220) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 138000118136864) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884082704) (lf 1008922877246472250) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 132507192090799) (lf 138001863278660) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 12080021515) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 15033909306) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865689) (lf 1026943874704900182) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983952629915) (lf 1117012562409111563) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5570650179) (lf 1053936877918666796) (lf 5570650179) (lf 5570650179)) (node (lf 1008928926708973726) (lf 134699569905676) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227913) (lf 1044953867785797712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 10847144912192639614982) (lf 15033663516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 9150611980239078457396) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 1130507971080994852) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 1117015863360159772) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 8634112156672061128762) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792662138960) (lf 138003608223824) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 18143619768341) (lf 16107044875) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120606745) (lf 125358553464916) (lf 8120606745) (lf 8120606745)) (node (lf 16711885013) (lf 8855473103149164445786) (lf 16711885013) (lf 16711885013)) (node (lf 8121032793) (lf 8560081965106489327636) (lf 8121032793) (lf 8121032793))) (node (node (lf 86321998758028) (lf 1117024657037197323) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758931139) (lf 9150539918246993887276) (lf 13758931139) (lf 13758931139)) (node (lf 15772459235) (lf 1103473178103300116) (lf 15772459235) (lf 15772459235)) (lf 3227927)))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 774702702415675416) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 963869282075590708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003056068993060733092) (lf 1130507970141470742) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 7822230220953321111580) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713499443340) (lf 1035944469373550646) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224444023324234498250) (lf 1130512369530224682) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660481040) (lf 131952938975276) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 52232775720983) (lf 9150611993433217990732) (lf 52232775720983) (lf 52232775720983)) (node (lf 13651122103079349665842) (lf 5682263784414951669772) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84122707067016) (lf 123157383012404) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094124085) (lf 16107962480) (lf 4094124085) (lf 4094124085)) (node (lf 12765561280206010400794) (lf 138001460928574) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7986864223) (lf 96762392346656) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 1597603) (lf 3506477) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1053925882802389016) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 8486421107193269551156) (lf 14564253833) (lf 14564253833)) (node (lf 131407277777095) (lf 1103489671180615706) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385031) (lf 3162463) (lf 385031) (lf 385031)) (node (lf 33538393350181) (lf 1116978477548355612) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972619) (lf 136354475212854) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 1130511271360757822) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 123155503054859) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 14227767350) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 8486529211176512684116) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 6272586616372495335436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897410068490) (lf 123159530078219) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542897) (lf 8412526040109193527340) (lf 17248542897) (lf 17248542897)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8781695105466144456742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1080987066072694808) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 1008926175378751540) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 138001997414432) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3359083) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 8412670146501176623132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 1008923976758116410) (lf 5704933443) (lf 5704933443)) (node (lf 131407411994799) (lf 1130514570432561222) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517438318590189256710) (lf 14228185172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134152566636692) (lf 131953878499386) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384981) (lf 1117015867252473942) (lf 14564384981) (lf 14564384981)) (node (lf 974935) (lf 8781695091172493295628) (lf 974935) (lf 974935))) (node (node (lf 18143888236565) (lf 128657893703691) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 8855274919476792344620) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490649) (lf 1130496974353940492) (lf 141302345490649) (lf 141302345490649)) (lf 3178765))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 131951865233436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398221003) (lf 8855491096656953032756) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16712081641) (lf 1103503965503078436) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812111379) (lf 3424627) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076869) (lf 1008922878454431820) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363505) (lf 1103512765085892696) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214797335) (lf 810742499986800684) (lf 2214797335) (lf 2214797335)) (node (lf 33539064487963) (lf 136353669906516) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272217) (lf 1080989269927788644) (lf 15101272217) (lf 15101272217)) (node (lf 1153058410315284712) (lf 8560199058696801173524) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537304204) (lf 8486204919017992585240) (lf 10537304204) (lf 10537304204)) (node (lf 125907840311491) (lf 1008926174841880620) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 1130507970007253012) (lf 15504007363) (lf 15504007363)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3260711) (lf 548883) (lf 548883)) (node (lf 10625473221738958618640) (lf 7822230218754297856024) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14430036163) (lf 1080962874132054068) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616135) (lf 1130522263792844822) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479093893) (lf 3473749) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 8412526031313100505116) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 981902372551442486) (lf 1695823) (lf 1695823)) (node (lf 9224444022773874507946) (lf 1130522265135022122) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 112162266251316) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 6272559594774731063308) (lf 2007251) (lf 2007251))) (node (node (lf 118757524684936) (lf 125353386082358) (lf 118757524684936) (lf 118757524684936)) (node (lf 4094074909) (lf 131956697071716) (lf 4094074909) (lf 4094074909)) (node (lf 122610245001371) (lf 138003608412254) (lf 122610245001371) (lf 122610245001371)) (node (lf 210014640652382) (lf 127550328799264) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 7822338305145354944536) (lf 12013887651) (lf 12013887651)) (node (lf 15637979273) (lf 7896161325630509187124) (lf 15637979273) (lf 15637979273)) (node (lf 128108608413863) (lf 137999044706330) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068316684945203691532) (lf 1008908581581832220) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040845519) (lf 1117019159478976566) (lf 16040845519) (lf 16040845519)) (node (lf 7584210991) (lf 1130522266477199422) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136348821) (lf 774704900767711243) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 15301640246) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 8634112170965712289876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958549) (lf 891789696731185164) (lf 958549) (lf 958549))) (node (node (lf 102814874558611) (lf 1117009263874179083) (lf 102814874558611) (lf 102814874558611)) (node (lf 17181425840) (lf 9150395803058917769260) (lf 17181425840) (lf 17181425840)) (node (lf 123710025195735) (lf 1130531058946473992) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 8560262124484747264048) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682631049378) (lf 9150666008041444212760) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99740291233317385855918090) (lf 9150566944242804670516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642341) (lf 138003205521440) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731785) (lf 3506539) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 1008923974744850460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 8634058113476532584506) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913600174) (lf 1130534361642156102) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118207768879251) (lf 1835143) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691307031) (lf 15034056780) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930391) (lf 9150639020528540401750) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 6125012668180596998164) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 136354475212811) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 8412634126500250615852) (lf 14161633475) (lf 14161633475)) (node (lf 17181712606) (lf 1130514566540247052) (lf 17181712606) (lf 17181712606)) (lf 3162383))) (node (node (node (lf 10268778629) (lf 3244363) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1053944574500094006) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 9150539935839179931724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 5460866824533992112136) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972893719) (lf 918828887084204043) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455804051498) (lf 128657222615126) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 1117019166458445926) (lf 1794139) (lf 1794139)) (node (lf 2056427) (lf 1044917583901622294) (lf 2056427) (lf 2056427))) (node (node (lf 4228128799) (lf 10200989720) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 1035951071141085228) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 134700107169812) (lf 1876069) (lf 1876069)) (lf 3293467)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 8486313005409049673752) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 1008908583192444980) (lf 15503909063) (lf 15503909063)) (node (lf 65428391780423) (lf 134700509429786) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 918820095555379332) (lf 3424599) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944578930204834) (lf 9150395794262824747036) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449747535) (lf 123159932780598) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 1130507971886301232) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080961229026328720) (lf 15033860148) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653084887) (lf 1008926177526235220) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397651) (lf 1035930177937129530) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341807) (lf 136354877866086) (lf 4228341807) (lf 4228341807)) (node (lf 1126020317460381850) (lf 1130488177992351752) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249018097) (lf 765702101975515172) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 8412670144302153367576) (lf 55528894275619) (lf 55528894275619)) (node (lf 127556637982856) (lf 8486457135990288580660) (lf 127556637982856) (lf 127556637982856)) (node (lf 135805726941351) (lf 1130531060154433562) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 3457381) (lf 1695889) (lf 1695889)) (node (lf 130304007577771) (lf 8855274910680699322396) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513254010252525584) (lf 1008918479199895610) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7449927759) (lf 1103490773510832196) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230220957885309074) (lf 1080949679992307723) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074901) (lf 16643981366) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 9150666041026793046100) (lf 1777753) (lf 1777753)) (node (lf 2007253) (lf 7969732107153134878732) (lf 2007253) (lf 2007253))) (node (node (lf 120409073901723) (lf 123159933149274) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 981879282806997036) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 1130484879725854732) (lf 123710025162911) (lf 123710025162911)) (node (lf 3482023) (lf 1044943972181082182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 1026919682631049348) (lf 102265050841116) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410282221763) (lf 1080987067951743028) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 1130494776941264932) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 3342703) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1026943870812586012) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1053965470590124090) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913489) (lf 1130522267282505802) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963853893275631750) (lf 15704342535) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65425170161703) (lf 136353133035596) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043033) (lf 1053965472737607770) (lf 136903762043033) (lf 136903762043033)) (node (lf 136356019618006) (lf 891794094777696276) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 85837127663781805736280076) (lf 1117018059967332363) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412128323) (lf 1008922876306948140) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181475939) (lf 1130534357749841932) (lf 7181475939) (lf 7181475939)) (lf 3293455))) (node (node (node (lf 221195) (lf 3457357) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 8412490002516081475612) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132727140421) (lf 1026932871938015286) (lf 51132727140421) (lf 51132727140421)) (node (lf 1630361895557480490) (lf 1130512369261789222) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 112161729380396) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 9150566957436944203852) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011597586608) (lf 675614713043927048) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5972893717) (lf 123156845395979) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276715) (lf 125358956118106) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 9150639028225121796196) (lf 51133398212635) (lf 51133398212635)) (node (lf 761917) (lf 8781532967083465801750) (lf 761917) (lf 761917))) (node (node (lf 6375596059) (lf 117657945423896) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 8486529189186280128556) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604253569890156580) (lf 1130534358286712852) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3178785))))) (node (node (node (node (node (lf 286725) (lf 3326241) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 1130494776001740822) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 3244369) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 810733698457960476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 981901273039798326) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 1130534359494672422) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 125355869110316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070629994644) (lf 1117015866581385292) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 811091) (lf 999873890375434248) (lf 811091) (lf 811091))) (node (node (lf 84122774184073) (lf 1116987273641295883) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998013082) (lf 15302656100) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12765570287955625001034) (lf 137998776573974) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105581) (lf 7231889373497756303386) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597575) (lf 3391789) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 123155503300632) (lf 11208532131) (lf 11208532131)) (node (lf 15637995717) (lf 7822338320538517733428) (lf 15637995717) (lf 15637995717)) (node (lf 108203214782563847118569510) (lf 1130496975293464602) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647185) (lf 3440987) (lf 647185) (lf 647185)) (node (lf 33538124898341) (lf 123155771736092) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 126458870415414) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 1130525564072607792) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 810731504870522904) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1053965472334954580) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 8559955859918876213260) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1053954470104891403) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325103) (lf 7822230229749414133804) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1130494775062216712) (lf 6241820749) (lf 6241820749)) (node (lf 2105569) (lf 8781559997477323096102) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13221568645) (lf 3178809) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 1008926173499703320) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 8412679166894570913844) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076843046387410583718) (lf 138000520839200) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (node (lf 130304007577765) (lf 8633995046589074866204) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 8634031091878768312378) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 1130525565414785092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 30238650343447) (lf 1105974) (lf 30238650343447) (lf 30238650343447)) (node (lf 134152566751396) (lf 125356808634426) (lf 134152566751396) (lf 134152566751396)) (node (lf 1549287205854937112) (lf 1035951073959657558) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 8121147479) (lf 765688907835981836) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983818403986) (lf 125359358771211) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6644392003) (lf 1080958476085542956) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926708908190) (lf 137998104789004) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260681) (lf 1071975465952673872) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 125354795368476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 8634112153373526245428) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803301) (lf 1130512369127571492) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96766755176584) (lf 3482023) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228243495) (lf 8486529180390187106332) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 8855473085556978401338) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657386792662138928) (lf 134705744511056) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13745439023113) (lf 16643981319) (lf 13745439023113) (lf 13745439023113)) (node (lf 171527438237720) (lf 126458065109076) (lf 171527438237720) (lf 171527438237720)) (node (lf 14564368537) (lf 8855491117547673960538) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164312) (lf 7453367392674450538516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537353364) (lf 85772107743256) (lf 10537353364) (lf 10537353364)) (node (lf 14295802051) (lf 1008923975818592300) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 1130494775867523092) (lf 15369789635) (lf 15369789635)) (lf 3277079)))) (node (node (node (node (lf 286731) (lf 3162407) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 7822194189957278826520) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511622) (lf 123157382348852) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074083391570215076) (lf 1130512368188047382) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95118293082253) (lf 3375445) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 7896017197248293535772) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756131049612) (lf 1053958868151468086) (lf 129756131049612) (lf 129756131049612)) (node (lf 9224444023324234498218) (lf 1130514568553513002) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 136350985551916) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 8634112166567665778764) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 666609712812425228) (lf 2023669) (lf 2023669))) (node (node (lf 972861642219094152) (lf 1026919677798285319) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124077) (lf 16644833400) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287405265141786) (lf 138001997799494) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986864191) (lf 1044931877552914464) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 873787397950718084) (lf 3522861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 1080947480969265176) (lf 11476983971) (lf 11476983971)) (node (lf 15637995657) (lf 8633995059783214399540) (lf 15637995657) (lf 15637995657)) (node (lf 131407277777063) (lf 1130511268944838682) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 3277151) (lf 385055) (lf 385055)) (node (lf 33538124849165) (lf 7822257242551085383708) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714443) (lf 1053967664244621366) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929895) (lf 1130512370872401982) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136316053) (lf 1026904284635267083) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 14362001462) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 8634103163766457532500) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 7305604284502109274124) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 1053958868151468043) (lf 87421711769747) (lf 87421711769747)) (node (lf 1556656) (lf 8486313016404165951532) (lf 1556656) (lf 1556656)) (node (lf 6376087639) (lf 137997836746760) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 7453277332776530870314) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 1117015863091724312) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 8412697181293080428596) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454243941) (lf 138002265882656) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 3391851) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 8486457122796149047324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933395) (lf 9150548933142830039098) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317913796814) (lf 138001997496390) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84023517546404981246148614) (lf 14227767307) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309043) (lf 136351925076026) (lf 4228309043) (lf 4228309043)) (node (lf 136903762043093) (lf 8634103164865969160278) (lf 136903762043093) (lf 136903762043093)) (node (lf 974903) (lf 675621310113693716) (lf 974903) (lf 974903))) (node (node (lf 18143888236557) (lf 131956428824688) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 9150422824656682041388) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668568) (lf 1130507969470382092) (lf 140752589668568) (lf 140752589668568)) (lf 3195149))) (node (node (node (lf 1188959098322862084) (lf 3342663) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 126455045701766) (lf 136349911810076) (lf 126455045701766) (lf 126455045701766)) (node (lf 1053962173263995074) (lf 9150639001836842729524) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1117024664621465828) (lf 1130525563267301412) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8634112140179386712092) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076821) (lf 8412670172889455689804) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057856689) (lf 1130534362850115672) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 48930482233367) (lf 810742494416699403) (lf 48930482233367) (lf 48930482233367)) (node (lf 33539064422427) (lf 15034138710) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930329) (lf 1117018066946818148) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315284696) (lf 8781695095570539806740) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1302559) (lf 9150287705672744402968) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 8855419034664868462636) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1103490770289606676) (lf 15504007331) (lf 15504007331)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 1297054836638023696) (lf 7896017195049270280216) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15503777987) (lf 1116991671687888948) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 1130525562327777302) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 8486313007608072929308) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 123159664312374) (lf 5436465227) (lf 5436465227)) (node (lf 16175177963) (lf 1130525563669954602) (lf 16175177963) (lf 16175177963))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686381) (lf 116560312827956) (lf 16174686381) (lf 16174686381)) (node (lf 103367511405016791359471638) (lf 1008923978502946900) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007219) (lf 6493920523659648335884) (lf 2007219) (lf 2007219))) (node (node (lf 118757524668552) (lf 128651921014838) (lf 118757524668552) (lf 118757524668552)) (node (lf 4094009373) (lf 136354743648356) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967331868874) (lf 1130480481410842632) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 210014640652350) (lf 130849266335776) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3260721) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1008918476918194200) (lf 15235113123) (lf 15235113123)) (node (lf 15638143113) (lf 8043735278220454035508) (lf 15638143113) (lf 15638143113)) (node (lf 131407143526599) (lf 1103500666297057306) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 11068316686594672459788) (lf 8412553052910864777244) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1071978770998051014) (lf 1080992560946430006) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960551) (lf 1130525565012131902) (lf 7449960551) (lf 7449960551))) (node (node (lf 117110136283269) (lf 123155772399644) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074931) (lf 15435874358) (lf 4094074931) (lf 4094074931)) (node (lf 9076770979996205891734) (lf 8855473099850629562452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958517) (lf 6272631652368769122316) (lf 958517) (lf 958517))) (node (node (lf 120407060603027) (lf 123159664713814) (lf 120407060603027) (lf 120407060603027)) (node (lf 2097328) (lf 837764092583657516) (lf 2097328) (lf 2097328)) (node (lf 123710025195727) (lf 1130534357481406472) (lf 123710025195727) (lf 123710025195727)) (node (lf 3318163) (lf 8781623053369664536624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3277119) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 94568469331996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1026943872423198772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621357445551800420) (lf 138003608223776) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3288473609) (lf 3539307) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 8634040082585348653084) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 8855419042361449857082) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317645164718) (lf 134703731048522) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118208171548823) (lf 1835019) (lf 118208171548823) (lf 118208171548823)) (node (lf 7986405399) (lf 125358016593996) (lf 7986405399) (lf 7986405399)) (node (lf 123709622509721) (lf 9150666042126304673878) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130791) (lf 7305604288900155785236) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025429) (lf 1053967664244621323) (lf 33537051025429) (lf 33537051025429)) (node (lf 15235375299) (lf 8486421102795223040044) (lf 15235375299) (lf 15235375299)) (node (lf 17181712600) (lf 137998105182220) (lf 17181712600) (lf 17181712600)) (lf 3211535))) (node (node (node (lf 10268844169) (lf 3342667) (lf 10268844169) (lf 10268844169)) (node (lf 32438747504683) (lf 7822194192156302082076) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132727140427) (lf 954875276826345526) (lf 51132727140427) (lf 51132727140427)) (node (lf 1630363545429098570) (lf 1130500274633703462) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 98967589650476) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 1008923977966075980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587504) (lf 5534689829625983565832) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143619751945) (lf 954857684640038923) (lf 18143619751945) (lf 18143619751945)) (node (lf 11584834534455804051482) (lf 131955757547606) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52233044189267) (lf 1080992568462671978) (lf 52233044189267) (lf 52233044189267)) (node (lf 2056411) (lf 8191093041535610290198) (lf 2056411) (lf 2056411))) (node (node (lf 6375612447) (lf 102264782405656) (lf 6375612447) (lf 6375612447)) (node (lf 15369674949) (lf 1053965469650599980) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 137998642053140) (lf 57731139018789) (lf 57731139018789)) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 8855247886883911794712) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 8412553066105004310580) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 137999044313114) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828891648401540) (lf 3490135) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064422562) (lf 837755296490635292) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 1035947767908483126) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 1130512369932877872) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 8855419056655101018196) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 1080966172666970123) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341791) (lf 136355146301546) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 134699301470216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 8781442903887011250214) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 8486457120597125791768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874094915720) (lf 8634031088580233429044) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407143297191) (lf 1130534358689366042) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 3506533) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 9150422815860589019164) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 8486421110491804434490) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110620845065368920025317422) (lf 1130512371275055172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 11543085067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 116560715481146) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 1008926177660452950) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007221) (lf 8560036924712169029644) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 123159932780555) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570601027) (lf 123156845477932) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099727) (lf 1130485979237498892) (lf 122610245099727) (lf 122610245099727)) (node (lf 3383707) (lf 1071965570347958342) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 1117015864970772532) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257893) (lf 1103475378200330276) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436219409) (lf 3375473) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1035951070067343388) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1117015865373425722) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913457) (lf 1130525565817438282) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963857191877664902) (lf 15704580202) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3691421721) (lf 117661971955796) (lf 3691421721) (lf 3691421721)) (node (lf 15101272277) (lf 1080987070501879898) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 1044916484389994516) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 1080992560946429963) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 8412670155297269645356) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (lf 3326223))) (node (node (node (lf 352267) (lf 3490125) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 8486276978811053899804) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 1035940071326974006) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245323) (lf 1130514568285077542) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109380) (lf 1026943874033811532) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 958563) (lf 7969669054559328321544) (lf 958563) (lf 958563))) (node (node (lf 2214797321) (lf 1026915279751708683) (lf 2214797321) (lf 2214797321)) (node (lf 105015911276699) (lf 126458467762266) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905995) (lf 9150639029324633423974) (lf 52232909905995) (lf 52232909905995)) (node (lf 208914994659388) (lf 8191264178321450680342) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 8634103141776224976940) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604255219358924836) (lf 1130488178931875862) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3211553))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 131951596797976) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 837768490630168628) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074085041039229124) (lf 1130496975025029142) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 80999653353768227677749252) (lf 3260753) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218878664867) (lf 6862999529118679597084) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886871693) (lf 123159530078262) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411765419) (lf 1130500274902138922) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 126455380754476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 8486529206778466173004) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 1044909887320227848) (lf 811059) (lf 811059))) (node (node (lf 119307280507017) (lf 98959670804491) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126002723126591642) (lf 15436873830) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765570287955625000986) (lf 137999716098084) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2007277) (lf 765696604417376282) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 1026904284635512856) (lf 11476967587) (lf 11476967587)) (node (lf 13356277897) (lf 1008918478797242420) (lf 13356277897) (lf 13356277897)) (node (lf 128108608643271) (lf 1130500273828397082) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385035) (lf 3473755) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 1026906483658768412) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 128657893703734) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 1130531061630828592) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525703317) (lf 83571943850008) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840787) (lf 12482723894) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068487) (lf 1080987070099226708) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 1080976068271767563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 8043591158634331406380) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1130496974085505032) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 1044926379995037734) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 8855419023669752184856) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829040083011) (lf 8855401024664405458996) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076870068535266164902) (lf 138001460477984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 3211625) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 9150503880653881835548) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 9150539925943575281722) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1103509465208782916) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447000599) (lf 442379) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152566751380) (lf 126456320278586) (lf 134152566751380) (lf 134152566751380)) (node (lf 1549304248486510616) (lf 1053965472469172310) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8121147447) (lf 8560181039900245147660) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983952621714) (lf 126458870685798) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13356277955) (lf 1116987273641377836) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 1130493675819008012) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293449) (lf 1071984262045827152) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 126454307012636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 8855473082258443518004) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175145189) (lf 1130514568150859812) (lf 16175145189) (lf 16175145189))) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 8634103132980131954716) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8855491099955487916090) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 138004279394384) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910037) (lf 16644104312) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 128657088397396) (lf 1531963) (lf 1531963)) (node (lf 136903762026649) (lf 9150639022727563657306) (lf 136903762026649) (lf 136903762026649)) (node (lf 141303956185305) (lf 882786896194338836) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537353356) (lf 702645108377616408) (lf 10537353356) (lf 10537353356)) (node (lf 15369543875) (lf 8634040091381441675308) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 1130496974890811412) (lf 15369789603) (lf 15369789603)) (lf 3293463)))) (node (node (node (node (lf 548875) (lf 3211559) (lf 548875) (lf 548875)) (node (lf 999903581552459926) (lf 8043555118842196099096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1026919677798301748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 1130514567211335702) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479126669) (lf 3391829) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 8043591149838238384156) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062962225558880396) (lf 1080980466318344246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 138000118448170) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 12080037940) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 9150621000632472748108) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 6051198665889813790732) (lf 2056437) (lf 2056437))) (node (node (lf 118757524684948) (lf 1080962874132037643) (lf 118757524684948) (lf 118757524684948)) (node (lf 4094124061) (lf 126459138850916) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 138002266234954) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986733119) (lf 1071953475719790624) (lf 7986733119) (lf 7986733119)))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 1116976278525100056) (lf 12013854883) (lf 12013854883)) (node (lf 15638143173) (lf 8855355988668131672116) (lf 15638143173) (lf 15638143173)) (node (lf 135805324288199) (lf 1130512368456482842) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 11068316686594672508964) (lf 7896044218846057807900) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966972615) (lf 1117018059967332406) (lf 14966972615) (lf 14966972615)) (node (lf 7584211051) (lf 1130514569895690302) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516339626117) (lf 1053925882802143243) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 14630469686) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 8855464092651374805076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991349) (lf 8781343810401557757964) (lf 991349) (lf 991349))) (node (node (lf 102815008792731) (lf 1080980466318344203) (lf 102815008792731) (lf 102815008792731)) (node (lf 17181425840) (lf 8633886968994110799916) (lf 17181425840) (lf 17181425840)) (node (lf 6376087583) (lf 1130522262853320712) (lf 6376087583) (lf 6376087583)) (node (lf 3227907) (lf 8781541988576371720240) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 9150611964845915668504) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 8634058110177997701172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 16844980256) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 3441003) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 8634031075386093895708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1008926175781404730) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317913796782) (lf 1130525565549002822) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546408279848181766) (lf 14362001419) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309031) (lf 116561923440716) (lf 4228309031) (lf 4228309031)) (node (lf 119311441764505) (lf 8634112172065223917654) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798679) (lf 6124994653782087483412) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477275) (lf 131956428636171) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 7822338316140471222316) (lf 13624729795) (lf 13624729795)) (node (lf 15101313240) (lf 1103489670241091596) (lf 15101313240) (lf 15101313240)) (lf 3260685))) (node (node (node (lf 1188963496369373188) (lf 3162443) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 126455515504774) (lf 6641602571436743295004) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053962173398212802) (lf 9150666023434607001652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 1130531060825522212) (lf 1925227) (lf 1925227))) (node (node (lf 3422773267) (lf 3506547) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 8855473069064303984668) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 8486457149184428113996) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314353) (lf 1130531064717836382) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1677910025) (lf 94561624227851) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 125358687682646) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 1053968771675144294) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 972859988789952534) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846491) (lf 94568200896536) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 9150566939844758159404) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 1130512368053829652) (lf 15772442819) (lf 15772442819)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297054836503805968) (lf 1008905282778464280) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14430101703) (lf 7822257255745224917044) (lf 14430101703) (lf 14430101703)) (node (lf 57731273252903) (lf 1130531059885998102) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053937981860438178) (lf 8633886960198017777692) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465223) (lf 1035945568885194806) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 1130531061228175402) (lf 15906726117) (lf 15906726117))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833297) (lf 117659824472116) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 8855401042256591503444) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 7010429357724455305228) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 131948911968267) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 128658296356966) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 1103463281693196296) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 210014640521278) (lf 1071984262045827104) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 9150503878454858579992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127557845958852) (lf 1008922876843819060) (lf 127557845958852) (lf 127557845958852)) (node (lf 131407143526567) (lf 1130525562596212762) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3391845) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 8486340029205837201436) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 1117021358502264886) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960527) (lf 1130531062570352702) (lf 7449960527) (lf 7449960527))) (node (node (lf 6641530511650192507012) (lf 1026906483658555403) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187605) (lf 15704342582) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 9150621005030519259220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2040053) (lf 7231862344203410636812) (lf 2040053) (lf 2040053))) (node (node (lf 120409073885339) (lf 123159664312331) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 918828887084285996) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 666609718516678668) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 8560199086184591867974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3309887) (lf 73735) (lf 73735)) (node (lf 1026919682161262724) (lf 98966515908636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416455883) (lf 1035951071677956148) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098150) (lf 134705744511008) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 5435957257) (lf 3285391) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 1008926173768138780) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 9150566947541339553850) (lf 14295916739) (lf 14295916739)) (node (lf 1076488969238724782) (lf 138002265931850) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 711652314142883974) (lf 15301640203) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307680295) (lf 126457528238156) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885015) (lf 1026943874973335642) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 8559982885914686996500) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 1080989263955099748) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 8633995055385167888428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1130525561656688652) (lf 1859683) (lf 1859683)) (lf 3244303))) (node (node (node (lf 684626317392527492) (lf 3375437) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827026571307) (lf 8043555121041219354652) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 981896874993221686) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098538) (lf 1130507971215212582) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 11543167020) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 9150548943038434689100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837104) (lf 666607513789169672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214797333) (lf 981879282806915083) (lf 2214797333) (lf 2214797333)) (node (lf 11584825526706189451290) (lf 136353804124246) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52233044189259) (lf 1117021365481701482) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056379) (lf 8560036930209727168534) (lf 2056379) (lf 2056379))) (node (node (lf 2080595991) (lf 112160387203096) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 1080987067414872108) (lf 14295801989) (lf 14295801989)) (node (lf 13134604255219359170628) (lf 1103503964429336596) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490077)))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 9150395792063801491480) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 8633913994989921583156) (lf 127008023109831) (lf 127008023109831)) (node (lf 65427854647335) (lf 1103472078994309146) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 918828892453732493) (lf 3342681) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 918820090991263772) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1053962166686400566) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 1130514568956166192) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525670547) (lf 1105931) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 9150566961834990714964) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 666609716033650700) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 123158993625164) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 136355548954736) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 137997836353544) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 8560145025396877279270) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 8855392002071987912728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127557845958792) (lf 8855392017465150701620) (lf 127557845958792) (lf 127557845958792)) (node (lf 9076870068535266394310) (lf 134701180551200) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 3539301) (lf 1433735) (lf 1433735)) (node (lf 130303739125925) (lf 7822338307344378200092) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716465226540220432) (lf 8633995063081749282874) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090855) (lf 1130514570298343492) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822230220957683957892) (lf 12080021511) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 117660227125306) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106603545) (lf 8634058128869695373398) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 8781397853597086302220) (lf 2023543) (lf 2023543))) (node (node (lf 837756402579759250) (lf 1053962166686400523) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5033746499) (lf 1026915279751790636) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 1103466580496564236) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178761) (lf 8781695123058330501190) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 116558702215196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 8486529193584326639668) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 1130496975964553252) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940489) (lf 3408241) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1053965468576858140) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8855464078357723643962) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 1130531063375659082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963857191810515078) (lf 15704342539) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120623157) (lf 119860995244116) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930389) (lf 1117015867520909402) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147497) (lf 8560036929110215540756) (lf 8121147497) (lf 8121147497))) (node (node (lf 85837127663781805736230924) (lf 1117021359509012586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953868503918561476612) (lf 8486457131592242069548) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024067) (lf 1130488178797658132) (lf 6913024067) (lf 6913024067)) (lf 3178773))) (node (node (node (lf 614411) (lf 3539277) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8633850931400998748188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 1053954470104891446) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307900334251) (lf 137999850012710) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 1035951073288568908) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 958547) (lf 8191029983444245594120) (lf 958547) (lf 958547))) (node (node (lf 48930482233353) (lf 1035922479140667399) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911211163) (lf 128657491050586) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 9150666050922397696102) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105595) (lf 8781695096670051434518) (lf 2105595) (lf 2105595))) (node (node (lf 6375596055) (lf 15033630744) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 9150611975841031946284) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 137998775877654) (lf 125909316706469) (lf 125909316706469)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p42166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ca874c9011061437e86f80b2a1cf23c43f150e58fc6438e47887d6a1bf1f6486cd02102910c1e3ed8307106f1ed441b50cb800e102a860c6711c1d424e03d807d1c49211635a8bac86cb0d940a48845212323fc3f0508580b243023f8c059006a034c0b4835580d202cc84287be868b235c3f842758f021ddc3b982752122058c17c8345059a08b414e434582c60be4031909104ea1dfc3bb87750ee61c8c38b870f072e0bfc1a283a9062a03141068209040a09a47788e191c7a00ac2378ee10b022cbc58c8b8106aa0d7c3ca8b8312221dac3de864b11ba1b920b1d0931d0a1ddc86c8ea905de432c1d4827502c60ae474c82df00fa016c10682091de2386483f80b30fae1ec44088353211d432e8658e58a1b342447428275053e1e043bb877305fe0b3417a829d004e42ec71e807b21b2437c06c8e58a1b31ddc17a8773053a008c86c849320fe03241068ef0a1bf0b6402d908aa15f42bc40650cf83ee052285fc8ff101942460b182750586435a3d6c05f00ed058e6ed827521ba396406782ef00f21e043d68e9905a2433c87180bd041a08241028ef11c3238f40e6909102c205a40b190dea123016483f9091217e02cc16f82691d09438e13a909b21b943863bb83a8a1bf37ec6da804d2059433e3c082750f5a0b4474c8ddb21ba3964067909105de01e486c801d0046009c11290bb1d0a38f402d82df039a433c863816100ee05f46da50cf9bb609d472c8027217638f40e687ad1d321e0416882251d0a0b7c02d802b019e424403c87750ee60314106820908de3bc470c8ee120fe03b42c090ce8ffb24043f647ad84ea437417787770ee60adc14e801d004e42ec7388275053e1c8c38783451bb600ec72c80cf212201e471e81e7039a021c52b87cd067a1eb46fd87fd026e058410850dd8f021ddc3b982cf05a60bd486dc2270539436613a831321af1dfc1da500188e21dd43b9902b090a3b4c7648ee900ba125c1dc90d31de212ac2e485072001435647f8862a1a7125c02e81fb21a302cc3e987a9110212ea867c1a7219b02cc3f68aff92021f5213acaff21563a6472c9091214202dc1068209040a3bc470c8e3d20fe05ac84182752197036c774427581da016403e90bf016609d4864c1a5217b42f43f55073808241cc03b50a7a14e1f6a839c77f20e5431e06484932181431605990850ff5430e3bb87750385430605990bf8fa642f63d487fb042542ee102906ca1731ec43e18070a16f1f9485ac8d7102542ce0a4806921631f84857c8ff0f7d42b648988e6a1571ddc3b9825aa1531f9c10f90a784be42763da881495ff1dd43b987210e2e2c0484e90a1041a08147788e3d0b5a160457f8ee1205614e2852c67521472454466c907119942863bb877f213f42641da509d8efe0ed4104909b8eee426617783a8a12f205405987b50fb542563bb87752119096e17a829884a7094c00e825aa1273964848c1ed0eee1dd40f781f11c7a423470c508f843e097a846c0fb038d422e18190898166421e417908591fe1f4a841c1c9039607346fd8ddb2103011c04c507f8eea1dcc251849f20fb3b4c8158ee0a0f71ddc05e80bf075141e63bb9077816e02e41d4507580c60be4471c22504d11eee3dd88e2a0e7038c1da50718e821e547eacfd50ec941be390870f07ea13f2836c7770eea071a835c73b07de13f2834c73b0a9a1db2833c22f04621caa832c08f0921418e3a08796907b241c41e504b8e6e1e6c8255061845600b282fc04904a941763a68796a0b7049439b8329068d416633586f0a02f1cec269854f024e13fa41fc77d202e20fa82bc7570aae41563cf90538e6e1db2475c8eb0e15224647c8890a0a31cdc32f87550ed5413e45488b3109d413644688a192262282825c65f0ed1412639b866b0ed1411e44688979226225a822c77707060e141978296a08723e441f504186320c44064503f811e079a81ec1470a251ee638f87110f11134617a8294877b1df448189090f7a1ee445088c1117216142fb85f90e060ef401e86230436134281dc2f3052d217635183fb0911134626484d107be005c42e88ff0f4d40e63c986e31222244c46e50378e7213f281ac229044e0e1a819c383070e089c818c2f5052d40be2948523020940b602f80e300ed0d0e1a180f7026d14de1e78536a05712a41e7846ea0531cf41a2502781e604da3b8c79d0ee140961829023901a23fc41743878eee0e1a810c8d70fc9189e313862f0e55407e1948344a03b0304016501b8e6217f480cc77d1172405e47c8908845708a4115872aa02b12ac23750138de21bec178901189660322807c7190e4a14ca806c79f0ee1402e3aa876ea013125425f48ab91fe22aa803c0f3027140162b48770a0071cdc3b85001881212ec7ffc8631ffb23fc4404ffb8232090c0164ff985e21b5229bc4a908cd14c629b871b0a613fde3bf85d48b8736ac2c08db08b83170c06285c09feb137426f87290e260d147f9c24f048e00b27f8c7211fdf1c4c3c44fed8b4211247f5c5851fd31df44508fe79226240a7f2c2f705313f8e11682949fc3112433c4fdf91ea22de48388b69fbb1df441488e512153f6e39087131fb31a9c3c44fd78b4211242c54fd591e63f4e48989109fa3040c0e04fcf8e4a1c6c322863f05f609a27e6c4d709b200b27e5c22d05e609c23b2c72f0ec9) (q (ReplayFast.packedGroup 6 0x1ec86447a7a3ba38a4076807b0286083c0b480d303da031402b87750efe1dcc03587bf11fe1e9c3f0801702960edc283846f0b823abc2ea83bb077e3aac2118eaca30f030c3b987770432087c8c351e786a239da87bc03500d143ae01890f684c705a406991dd03da031406180570ee6086c85990eb05ce22bc71e881504c547960b480d305b242ca131c26323c7184436b50f7839a021a754ce99234639c2730c1ed018a030c3b98e61043e0b7c059826721ee184436b8ea8a3c305a406981ed018a030c02b8773216601a416c82df05ce001401a8e6104c646d430886d71d31477e02b806aa3bb08148c551db818a030c3b9849d09423b3c77891d98c7a1b5a8ebc6711db9475602b803700d5454e3ba877322a5474e1748e98a3a346643bf87810db21bcc31e8e8b1d3a3ab417080d50611473e06280570eea1dcc733902b08de39941db8511081147361a88e88a3970d4475c51c98c2209aa8e3c0c501861dcc31686d6a20f030c3b98777211e097c8838e42a167015c87588af102a097c0088005216547168838e94a1d7015c3e387e721d5470e253907ea1c7438c13251c19c9a40ac725485591ae21528dfc7750ee6127c2518e0f205638328dece9b06b2382286dc77705de460a57fc01701662bfc3d54e618ee61ddc73090db1d0d46ee17886d6a36f46dc71e51a3844e468a8dcc061041614740ac51b786de3a628d8c1f900f646c2430c8f110c121b642c886ca36b1dcc3bb82b9053146ce37486d2a3630e8c0d288570fe722bc3f951afa25202ca8d6c049057a46ae1138250a3531f540594ffd816613047fe87d2a34f0bc437851a587ce3fca8d1c7730eee0adc14d4e13a2be08426f0ce131bc146861b781a4a33f03b40a448e380c6238a8cec07d04fd466e175829ca3331dcc3bb88209093241c424519780ae034c0f882110292465687387fea3271f9446b886908194646478918f90ce102a898c0e1058644c23dbc7b71115208611682f305391ece4108017115e1eca85dce150f223862839c2ed04d1394e3be88f5120e24120e2c01b007e07ac0e24e139c2637fc0bf8d989c2705c40b68d9e9bc3384c72981691b5d377e1df840896e71aac32448e385da238a4aec9151147241c45148f791f223da3b6c7db01651c3e71490951c150c9e3bf832706cb0e5c1d843278ee61ddc5a4870f0eea1c8c8c583271c3a42548b882052176070c6ff8de1003607ac1b2876d068e2454590890707160c84424837486cb1dcc4ae8a0522d205946cf4327a3161dcc1938a0506ca4282193c32723161dcc4ae816102ee05f45b990951bbe41cc6cd4b739bfa45c46ee495b913a22cc48d488f920e223a1b2c7750ee62dfc3bf8205041a2dcc71b432783e21dcc3bb8b490e1e1c8c0b58a050eda24544838849064e0e3c1c58a69164204941a343278ee61ddc5a4895b22f60dd4193832106c91db63ba877316fe1dfc3b68b9d20c616ac5b9c5ad17122dcc8c6c5550ba11db63b9870f0e2e1dfc3b6856d1711462e3bf83b0a31311bc7575187853a3a228c2ceaf09423ae28c1c2050751460601b806ca2ff1dfc1d75095840642528bec7750eee00c40198dcd1bd603d40f081c4a2f70c941cc83749223244c4889062a2f338943388e308b87170c6cd45af834216bc71b517785fe0ed28bac3bf002d454e251849f22a545ce06f9124a2e303d485d516f816e42028b6c6610df543660f68e4303de07c471290951c0d1aee86c805b0fb2204c05986bb04cd45ae0598aff103545a606f80768f631dd43b98e8d20563a2a3d4c05b05ba02cc3eb87b110221f4c3d4882f220a1ac41845167843e1874133516591e220428b1ce071bce369c8b0c1650291457e3ff915d91e21f0a8adc7750ee636ac8158da8a1fb1ddc3b9807b00fa388c739820521f945663388e7ca2af05a410851558eea1dcc25084a522a739f48158e7aa2a3016405990e502a1211e4898846a29f03141d4514d8eea1dcc8158ecca297206c8748304996b1dcc65a86b11961452673e861d1d95451e48087cca28b20bc18451438eea1dcc7118e310c3a40ac7174fe78e161df47f388e6a2831f4c40c80b303420a1289fd13b0f2d44f6397906322771df47f38910a27322d43dec7bd12221e5a89bcfd3116944d676690f91dc544ce2fc90ad8e1642b445a513180920262897c07d00b6087c8828281101e44b6480881aa1c7438c408512b80b6441287cc4af21f144a63e988ff0f95449e025809ca24b00fc04c51238eee1dcc3578ce295df1ddc3ba8d6319ca067c5775121807e01040f4511f8062432c03682610f7e00543d488630815447625084a51d951ed688e9105102a432c3da8dab10d6440a88ec7770eea1dcc7118e7d0ce20efc6718d610816068488dc86d0f6f02cc3db87dca197203440a87a90f6a1efc43590caa2331ec488bc7d70165445605987d30fae1ea43d887bf10ce432e865806ca2270ee4888c0b308161f5c887c8f110cd443615e8298a2172054457886aa21312ac2e4510784320a72882c21f04c1440e1df840aa2030efc288840ea1f31dd487c50ff8c3a102a87ed06d05ea43ee013829ca1f314a42e450f78eea1dcc25084a51d3e40ac74e50f58ce20efc2c08454a1e705bc1aa50f1a0563b3a877c0e701da42ec71250ed9c5e40ac71850eb80d2000c0a44307860e) (ReplayFast.packedGroup 6 0x34c03d91eb018a030c3b981d10dae18440f680570f6e086c6c284991c4e1f4477347b781a601ec13191eb018a1dcc06181d10da61b643e781ed00ae39bc71387b71d2f02cc84383089c4f031406187730dae1ddc24f84a31c4e42d410c821f053a1ec2713cea70c563a723dbd1dd03a2389c03d91eb03da015c3db8e969c4f389c3e88e3a9d2f03143b980c303a21b4c36c87cf1cde13047504e6f818a1dcc06186d70eea1c7c38b877f0eee1f443228e6f0ba640ac8d18edf1d2e16043edc36f199d098e8f580c501861dcc0e886d70c221f6c10487cf04c607b402b870f1c8e461c75a807b01a636143ba8773093e128c757902b1d5947ae06187db04121f3c13191dd0efe47cc17282d905be1c3c7238e891d3646d40f391eb1b9947ce06187db04121f3c8ee877f1c46390473b82e105b639cc73a91b503ce37248f5c5d32323073453141d18fb608240e8907fa0fe0b9c1748e76a0ff3a141728eb883a3425c3ed82090f9e47740f680c300ae1dcc3bb81d11d0a38f472c8eb91de241fc03d80b30fa623fc3df91911d320a741138e7102fa47828c8d1dd1c7a01ec0f6805720fe02cc3ea890110361fb406280b70eea1dcc1b7821f04fe0a7c84181a90b023b84815846b1da611c48698ee883a3425c3ed82090f9e47743ba877303a23a0c75a8e3723223a541b791eb09421294878d0f11db947ae8c88e95043e477471b807b03da031402b87750ee602cc3ea87d7120223c440d8867050a19c476e902b08de3b3c1db90fea323477471b807b03da031406180570eea1dcc3bb829d0056089c2378e6d1dba00d425090ea83a31f6c104877f0766129c84b91dd03da031402b87750ee6074419391eb212638948bc80b30ce240ac23787d72286464471751eba3ba07b40618057236a370403c803121d702cc722c7d311fe1efc03641d18fb608240e887911c8d0746253909703da015c03d80b303a21f4c47f87cb0fb608243c8807b01861dcc3bb8e89053246d414f90eb1b99074684b87db0ee61dd40628209094e07b402b807b01661f5448087ed10e2074423584710fa623fc440879109763ac20e8c07b094e07b43ba87730eee39143c88d8b1d5e16043388cd308aa0db41b8878b03a10d6e1ad83571fcd39163ba87730eee391472351bf8ce2334a84bc0d31c9d3916726836f0ce2160466947db84c647746fe87cf1c2a03143ba87730eee030c3ed8e07053a00ac2378e0f0b021dfc2e98b789b0b425c13047db84c61f3c70a91bf1c0a39148ee8dfd00f607b406280c300ae1dcc16f8d851c321b5c3088261102a22bc3ed80b301ae38426c2c2631c0a0b7c3e78e15237e47746fe807b1b0a07b402b87750ee61ddc8f58e0f0b0219c4669878b06da0dc46ff80d301661f5448087ed10e211540e8c01307860f147f381d1034d47ae72280c500ae1dd43b9902b08de38341db861d081621ac8d9c8af102a09828c8c3b723211f4606280c30ee646ca3e7c2630416381472291dd1bfa01ec1068e0b05ca37fc06981ed018a030c02b87750ee61f44130861123d61b5c7048e190c3a38348158e0f094202cc3e987d511fe24043e5881b0f9e381c1b78671050947ae3bf910785fe0eca722c0c30ee61ddc10c821f053a381a3e8c20d0efe0ecc10582631bfe034c8ee8dfd00f638141068e0b05ca07b402b8815115e1f6c059881111e220743e880c501861dd438f87170ee61f3c703821f06de0a1435b8e190dae1b4c37486451c2240ac24a8e0e8f9f47741058dfd00f637fc06980c30ee61ddc14c91b5053e43ac6de426383da030c02b82630f9e3914172835923d647cc06691ed220e371440891b511e2390c42991e8a3e70d6417281ed23e305bc85951ef8eea1dcc25084a5238147b61cb917ea3d7477470e4e459c8a098c72350b585b2031406187730dae1b4c30886d904c2408c1844e458186098c87e8e550f9e03143b990b505b20b7c1738e451c86396485583150da542d68ee8e1d06a642d28f3c29d1c8543f61068e4691d3241c474870aa16b015c07690b51c9a127c03d81ed220e205445787db0166393e06b8e4ea16b07b406280c30eea1dcc3bb902b08de392c0158511053a054472187e505be42d484750c9843e0dbc6f2c29f04fd1f3e7208263a3ba07b406280c300ae1dd43b9877701a605a43e7820d04c6388c741915321ae379474290c91ce60a748da802b1b92079c23781cd1cfa160453050c9a1fa0b8c05987d311fe39863fd82149bcb0314061877f0ee61ddc36983150532174c7398b03168609ec5c4426386a605a406991dd03da479473082631c4e38848d18de51c4939860f691e502d2034c02b807b01da467c8cb87e10fca073447f88d70f7e1f6440991e1219239828f0c05721ed43260b480d303da47846e391a31b96379616f90b28f9f05a406991dd03da015c8f387cf23ca37947148e9b01da467c8cb87e10392073447f8dcd0f7e01ac89880351cc537960f691e70f9e05a406982e521651f3e8f391dd02d2034c0f680c300ae388c73b80ed233e1f3c8cb87e31b9207240e588f11bca214c8b790c91ce60b848f4c36f0745479e1a991e6a1930a7c02b91b5057a39d472d82db006a0c0c034915d10651f3e8ee8e2300f605a406981ed01861dcc3bb81cd04223aac400836f11ae39cc3e78299053e00c40434eab81da))) (q (ReplayFast.packedGroup 6 0x7448cc909303da015c107827521da02cc17191fd01da381a876cd3f230e03b487a4d3f828647dc3d3819d21da08348fe91b68337066c0a191fb23ee1e9c8ee81d12332424c0f68057244e48a40599225080a1dd438b87730e4214e41078d3f04e948a60a191dd03a2466484981ed00ae1f4c3ea88ff12021efc3f681a7000603b46ff817d00d5489e0cd814323f647dc3d391dd03a2466484981ed00ae068c8c380b323fa489610692239d120b8c75c51fd83a246648ee81ed018a015c3ba8773041e09d41718e431c0e3a54288858124023a343f2846f11ae0edc4348408a30f47ec0f687d311fe1fec8c385ab041a3a9e87e91571d4d461e3eb88f10fc61f4c47f87fb028647ec0f6918722ae43d60a191f703a2031406180bd0eea1dcc70a858123f2383a0a1d1fb23ee1e9c8ee81d12332424c0f68057028608247538e891d720b8c05987d5120221c48fa90f51d5d47d68ee81d12332424c8fb81ed00ae47ec3d38eb91d120b8c05980c5018602f43ba877323f1066e0cf819b21da08343d390ed04ea082420281d123321dd438b87730e4214e48db8d3f85c6381c74a85110d7234fa8dbd0ed0412435c0e881c923f647dc8ee9199212607b402b80b30fa61f5c47f88f10f7e1f8c8c381cd21ee48042888dd722621fc473650f780ae36f40be913121ee380a8c3c1ed00ae461c6ff851123e943b60e491fb23ee1e9c86b91dd03a2466484981ed00ae3a2475c8e4705c6072c0e680b31bd637343ea913122de2404731829f0f56206c87650bba12646dc0d580ed217546de8db836f23f9473e8ee81d12332424c13f8283043a39c47368671239d48868fe8e98a43f47dc3d381d1018a030c05e87750ee6482c8fcd1f908dd4876238846aa437390c0e58de6a43305940a552039c0e36f4701916f1bcb08746f2520180ae05a40a551fba3ba07448cc909323ee07b402b87a723a602cc3e988ff0ff647ec74c8e432402480c3e988ff0f7e435c0e8919900ae07248988e5f242f00d403651fb8f4e47ec90591dd03a2466484991f703da015c8e980b30faa240440d87ed06de486413f829f242e004c1df81a51c9a07240e581cd1be245bc6e9521983a2030c05e821904d1485e8ee81d12332424c8fb81ed00ae1e9c8e980b30fae23c443380c3017a484a90ac05701661f5c47888670772484e20592118c2209ba907c01d04d5483611182211fcd482e0e8919923ba482619391791c79481e3388454a40b1e447705203a3fa47fe0e8919903da47fa900c1d12332390c8ee8e2503da372c0e687911d2a47fe10591571c0d47f63c88e94a3a70b848e951fba3ee1e9c8ee81d12332424c0f680c5018602f402b87750ee611bc8fe8e9905d247ea8fed1f723ba07448cc909303da030c05e805705c247ee05991f98fae23c443383b70056015c8e4840aa3ef1e9c8e3c4a5092e3ba2755c1691d551e9e20281d1018a019c3ba8773238e1e9c24e84971dae47ce23783c908751e9e02b80c503da07448cc91dd2126030c3b986d70c221e9c8f986d30db2130474782e1222947ce3ba8773110a222c478885910ce1f7420580b3076e0efc1708ccb88de3a323d3c0c50ee6030c36b861103a210148ee9199212607b438b877f0eee1c843d383271c523894104820d0ba614e46fe8e370a22445413e8cca8f4f1e9c8c391f31c8d47d60b7814aa3e707b402b82091bfe05bc076851100e242c40a55187a1fa39523d3c0c50ee6030c36986d90dae184402b91870b5608347538eb10f4e102c8c9c863231323fc44084c08f4f001c00a87a6a30f031406187730dae184402b918902fa01c43df88ff10c6102c1df9186a31303143b980c30da61b6436b861103da015c8c4820923e603b48c95189818a1dd43b98eb109822214478886708160edc1df9188a3e703143b980c30da61b6402b8e1102fa130403891eba2ba22128c9c05702d214448c9814aa3cf0e547f351d98ee647628e2c2e106de004c00a81ab089a0a1288ac0572229470628884a3232f446c2065187818a015c3ba87731dba40ac2378ecf076e102a8a9d02b1db944762889150a1db07448cc8e8923ba424c06280570eea1dcc01a821d002e0a041db8671231142d60b49196a10f4474769849d1dc13a9e75a820b1c151f3e02b80350f9e01a23e8c7d301651f3e3e188f110660c22131c05700e107461318e4101a64774711807b23d607b402b87cf1d06454c05987d311fe220406287730186074436986d9098239fa131d1eb018a030c3b981d10dae18443e791dd00ae1ddc1318e371caa01ec06990870fa23a9485a8219043e3a9a3e8c0c50ee6030c36b87750e3e1c5c3e886451dc640ac24a8edca10f07b405987d711e2204406187730eee361488291c49d4f0a7474a4263a3d60314061877303a21b5c30891dd03da015c3ba877704c6387406987b71cde0a74015821908de361403f8e309cdf424c7128e4f843e36123dbc7750ee6127c25190ec84c747ac06280c30ee6074436b861103da015c3ba807b04c61edc7278d85093e128c8e047b781861dcc3bb8219043e479a131c07b04c647ac06280c30ee6074436b861103da015c3ba871f0e2e1ddc06987b70c961914202902b1cde0864008821f053a1ec424f858101661f543eb890111e21fb440881ab07320992737cd850932389e24f8ed68f6f) (q (ReplayFast.packedGroup 6 0x37966ff8df9018603140e8814310de0834860820b041e435c8ee9199212607b405b80570eea1dcc05987d30faa23fc48087bf0fda206c43890831bca40ac72f80ed03560dbc7238eaf02d247dc9034e5f9c16383c8e292069bcb3ab41b78de49bff37e406180c503a2050c437820d2182082c8cc90b922ad37e606180c503a2050c437820d2182082c8cc91d91d1645bc756836f210921be107814323ba07448cc909303da031406190f51bf24304104827505c6390c70390ef02d221bc85e81a690df07448cc8df921ea030c0628143218209d41718e430412381c0b490d70f62476c10791dd212602dc02b81c9243607346e59131008e397c04d803508e201a43df88ff10de1ae42294df9a1ea074486b814323b6083c8ee9199212607b402b87750ee602cc3ea89010fda21c48f7820904ea37e40d3801301da3834703902b240e383a6fcc7730eea37e481590d723ea47740e89199212607b402b80b30faa240443887d311fe1efc10790f71bfe39340b791fb240d43de3b98775205607248ee81d12332424c0f6805701661f5448088710fa623fc3df820f21ae073487b816923f6481c6e991310fe2399a8fdc05723ef001c0354df98392050c86b91dd03a2466484981ed1c9638340e68df8a3eb07248ee81d12332424c0f68e431c0e07346e591310fe2397a8f7c7d5120221c440d87ed212607b43ba877323de06a40d38013239a0dbc7568eb92056481c75751ef83da02dc3ba87730392473484191ef1d5a391c81581cb039a3abc6f58dcd0ce2011c2298471013547be3ba87730eee0dbc6f28cd32056475e3c891d6a107396475c908306de0a7c0d5801104fd47369108e88a36f1e4474c50f583a2050c8ed91dd2332424c0f680c50186015c87a91b71116082442c90c10fbb1f7405951878b460dbc33885810b060a0c1428d930f1a0e549064ea79c2a16047074dbd9da61e44767420f828607440f680c501861dd43b9820f041a082c6de90c11d4e47348b7902b23b246141b791cf1d56461a8e7ce190942383a8b7c20b041a050c8ee81d12332424c0f68e4b1c1a45bc0b490bca39b466474591d92171430686082e105c63ab48ec8eb8a18346647448e8b23b2474a753cdbd041e082c106814323ba07448cc909303da031406180570eea1dcc05987d512021fb440d916f205647648d08ea7034a0044076828521823862753c20f1b7a46843e988ff0ff608342d581ed06de3a9a8d0c7d311fe1fec0e8919923fe390a8b7ce0d1d163ab407691a09b7b083c105819f1b7a02c4842916f230f47bc72c516f83a246640a190b90162067c0e490d723ba424c02b81cb039a461c24d84a1229a383c6f88dd302d244c48b78e67053e00d410e827f103a23c43e1806aa30f41f424a8ee8a1731ec42508e98a10b050c86b91dd03a2466484980c50186015c8ec8e4b1c1a3a2c0b48de5217220726dec20f041608340e89199210a36f487ed1d3244536f6107820d041642140cf81c90286435c8ee81d12332424c0f680b700ae1dd43b980b30fa61f5447f89010ff61fb440d887122ae37948158dbd1cb243f472691c50ce211441418471010a0a7c04f8dc49b7b067c0e4820b21ae47740e89199212607b40e581cd1b7a37760b482149b7b37746de9131240537960e48e4b039607346f78dd1226245bc6f28e64a2af47740e89199212607b402b80b30fae23c43f18e431c0e05a48e6919ea10b07240a190d723ba07448cc909303da031406191d91c9638347458ead039a0b846fccdd122621fc4732420f828647740e89199212607b402b819b23b6461c10791b704ea0b8c05987d311fe1fec6fc90851c2a455c72a50859bf207448cc8143033647748c3820f236e09d417191db212607b43ba87730b02473c8158e4d210a383a8e7c14323ba07448cc909303da392c706908582d242126fcd1dd03a24664849814323b607b402b819b230e083c8db827505c602cc3ea890110361dd43b981c9033e473c6fc8ecea39f067c0e491dd03a2466484990d70286476c0f680570336461c10791b704ea0b8c05987d711e21f8c43387d51202206c3ba87730b0247d48158e4d1c1e072c0e68df11ba644c48b7829f239d47d60ce81ed1c9638342d69200a36f07440a191db018a030c02b91d921ea392c706888502d242e28c3c1d10286476c8cc819b23ba424c0f680570eea1dcc10487a706de0b8405991b70fa61f5447f890111021fb440d90f5034a004414291871d9e3bc481591d6a30f050c8c351db818a030c3ba877323ea470c76791db22a547d68ec8ecf09323b328dbc1c903a246640a1819b04121e9c170836f23ba424c0f680570eea1dcc05987d30faa23fc4808881103643d48db8ecf1de237e672a902b0396073476e8df91bae19c48b7829f050546de3d391878b021e4483ec7750ee641f287ac14303a203140618d3f8ee61b4c8ec86d909823b323d3c7750ee63ab475a902b0b023aba0cdc7b10b023a520a1d1dd03a2466484981ed00ae1e9c8fb81431c7a389490f82e30165050e8fd87a703a246643ba87730eee066c69f8cd3028608347448eb923ea19c475741438eea066c3b987771a7e334c0a187a7080a477438f8717041e09d435a86af19a23354876c6610c7d34fe0cd814323f607b469f90ed041a43f47558e0aa1db050c8fb87a723ba) (ReplayFast.packedGroup 6 0x33406b8e8f1d4246d46ea457983320e5c83f81a3238607ec03d805701661f4c47f87cb0f2215e274fc0310115364e6e48dd11997187488a457980f6050c3ba87730eee3a6414c829d053e00ac113846d1ce211c480080350116376a0d1c5810332470c0fd807b1dc2332c0d18e8d1d3e3abc17c82ef1b2615e274fc581033248120d1cccb033216040d14d9381a63932665c1990b02050c3bb9205210515e673e87a91d3d068e77082f50f223aba0ccc7750ee615e40cc902b095a11ac2378ecf08e20edc1e48ec5006e068c771435ba2ba20720d1c07b00ae035c24b81a305aa0bf475a81f921d5068e24b80d70ee61b4c36b86d90c2212f47ff8de4833315e476e857b0b06364c0d1807b00ae1dcc77180d7092a066406382d505e20bec17e82f71d4a3a0c75a8e95043e07e46c280b30c221f543eb86cd120223c436c881b10220c1c142908f054619cc1ad41998af23b7477184951996066474a8dd321a543861849023211d434e2bc8edd02861ddc72290f69cdb125402b91029c8b1dcc36b8611092a035c03d805705c202cc3ea87d7120223c43f6881b10ce20448e28de51d9e47648828e829bcb015c20541998ee61b4c36c85791dc6035c0d1807b0286015c3c0877723320a6414e8e83053e008c11380c9062e3a9416982d9060e02340cc8a5a999715e476e8ee3199637fc75a4dd383de3952665c57909623b3c1df80bb092a035c0d1807b00ae1dcc0fc87cf1d2a0b8405987d30faa1f5c47f890111e2220440d88670816184436786d9097a11c4224847308ee0a0c7628dd7053e449a3e7c0570ee61ddc8cc829d1d06089c1728de51cd915fe02b84a32232015c8c745798f9e0bf416a80c70b021dd43b985790f4e3abc758846b08e23a1a2bcc7cf05f60bc416a80c70af215fc2c081fb034601ec02b87750ee6332c6e9902b08d611bc23883c91c8a184436686d921a63a847668ec301aa128c01b90eaa1a707ec03d805701ae126405987d311fe42e644084bc9c8b07ec03d90b91d423b3406a8e44a17307ec03d805701ae12647438e4f1cf5374e02b87731b1e3b5c74f8e7d01ae126410f80b31b0a1f4c3ea87d70c2223fc48088f10d9a20bc40d88110db20c14142825f054617741ad47cf82861dd43bf87810ee6374c36986d70f9e11ac23780250792032486984908f9f1f3c8774dff828643826e9c7cf0b0212b485c47cfa2da050c3ba877f0f021dcc66582e11ba640ac256846b08de1b4c36b84710056009400f83c90db2032424880cb0122038437d865904aa46847328e0d1c963a740b487ce9ba7332c170916d0b0207ec0d1807b00ae1dcc7538ed701da035c24c80b30fa61f543eb88ff120223c444087ed1036219c0d291851dae126406b80c1017612c476591311ba609fa665c58103f601ec3ba8773199637fc256802508dd45b603081fb034601ec0a180570eea1e043b98dff05c245b481584ad08d611bc06486d308e20f2406586d9092203848d08ecd1d3a126474b51a183f601ec02b84a31d0e3a5c750516d8b0207ec03d80570ee63b5c06b849901661f4c47f888122da461636986d922eb12648b7c0d7098145b603d85811dae035c0fd8057093202cc3eb88f110ce1f54480881b0fda1f4c47f88810f7e01840a180bb09623b2c898827f1ba6069407380130006102403591578a0e05840ac513180ae086400a821f0816472473e4dd383921e0414f8dd30132027c02584889ba73b5c24c8dd3010a12ea87ac1c90176072c0e68df12102374a6ffc58103f601ec66590bd1bfe1ec2665ced7093237e20d1c1a10346332c89882fd21ea3ad2898c1430eee43d487bc3a91d6943be2c081430eee420e1d48eae9c8b128c88a4ccb999601ec3ba8773210612b4235847121de0b5417e8eb11c8a1e9a877c7810ee6420c3ba84ad08d611bc1e48491004a43ba841cccb0b0242e2665c5810eea1dcc3bb836f2106008c01280bf01820a7466550f580f61dcc3bb836f1d2a466417b90bd053a3a0c76e8219044e0b9473680351dc6015c3b980d7092a361405986110faa1b5c48084b10f5645d476750ef82861dfc36980c90dae434e070916ca173050c3bb8eaf05fa0ea2853d0a70165420e2c081a100f61dcc3bb836f2106066c8cc82f7053a086485c90bd8eee1dcc17b829d00561dd4256846ea173015c3b98ecb1dae39f425880d709320b94849c6d7210b18446c2508386de06846ffc4a30b0201ec0a187750f021dcc3bb8df9095a11ac237847100560f242488dff1d0e3a3c755c2f705393a1e03d8e4581ae434a6ffc7730eee0b5416d80c9053a03847434df980ae1dcc3bb8e4d1d1a034c8cc82f7053a39f411382e51cce379605980351c89083e8ec8ecc83a33bc42888e188287425c0e891dd018a030c3ba87730286083c717902b23b2482a437c36f0355083e107814323ba07448cc909303da031406180570eea1dcc3bb886f041a082c8608df91bca45bc8158dff21061fb448087d50166473c8c2836f19a63aac35b8e58a107069c0d480ed06de382a6ffc0c3018a07440a1820d218247748cc909303da015c85c91a1016537966fc886f04160834107814323ba07448cc909303da015c3ba87730eee37fc6f290832056473c8c280ed06de334c0d586b70fde396447881690fc6472c8cf50839da6421c72fc49b2299)))) (q (q (ReplayFast.packedGroup 6 0x540028359053a103c0348e0f017e141c57741a380f6015c05987d711e2219c0a18775077e068c72d8e97818e39d62e485070811396e3e988ff0f7e015c3b98777053a089c90b8e5a83470efc02b80b30fae23c443381430eea1dcc3bb861d081e141c2e480c7053a08646c2419d80f6015c059819902861dcc3bb82eb234616bc14c829d053e08640ce8e6703463b2a733c7750efe371e25785c9088a17120d1c7d512021eac3e988ff0f9601ec02b8e651ba200d40d1419d80f6015c05987d512021eac3e988ff0f96371c01a8d931cfa37241df819c9b27015c6c94dc78faa24043d587d311fe1f2c03d80571cce371c1df8031033b06740434e4185d201ec0fc805701661f5c478886702861dd47468e731ce23a2c87c84af1c82381a738c61d1cda3a3a6efc1990f52050c3b987771d323b848cc8e851bbe421c22590f91c3203b41ac8e5918e6067c85a4ddf9d324664742839720fe07e403d814300ae1dd405987d30fae23fc47887bf10ce377c76990f9095e3864720c5c901da0d6428391509bbf0efc0a180570eea1dcc3bb840900da141c01880350b92376c73880c72219374e3eb88f110221f4c47f87bf1d324664742839720fe050c02b87730eee3aa4175821b23c20a7412f81610046009c1ac81571c311ea60fc807b0ee612cc6e9919905f647643698e8b1cea1b643d4886311fe22042608e8e9ba71dd40a184b30b9207e42bf8e411ba639d487c85191bbe39cc7498e0702e239e61ac90b29ceb392c76584951d99392e24e84971dad390616d82e51ce9374e0a1857f096607e403d80570ee602cc3eb88f110ce20443d48e411d16374c17b91e29c831dd425985c90a0e07e403d90f91bbe39cc0cd8e069bbf1dfc3c0877305ee1b4c36b862b0df5374e02b87730eee39ec74582f7053a086413047a98eea050c25985c90a0e015c6ef8df88aff1dd425984bf8b92171438f87170efe1dcc17886d30dae1ba432284458a3217520cdc0ed06b245420ccc7750ee606640cd844520563b3c2bf87a913363ad46e98ef102861ddc25f82e3094a01ec02b821f1b2718746c2499b8f5201ec0fc836f1de20b8c3b9877520563b3c252899b1d4a4454771877f0f021dcc3bb86df0dee1ad4673499b8ee61dd48158ef11d9e1294171805701661f4c47f87bf0fae23c443388111336018c3ea8901103622041768ee31b263794308826b04321ad41424d9385c61dd43b983b7002a11b414284710d5e12f24cdcef105c63b3c252814300ae1c7c38b87771d06192410f861d04ce266c205840d06b2001c2838e1500d62bbe0b0815c8aff06640cd8ef10ee61dd4222902b1d9e129403d8e9523323a0c173861d1b2615fc75a81f915dd364e0cd8e9501aa3b141758ea495df1dcc3ba902b222a3b3a222c19b088a1ea60698e548b5f0bac8da44458332066c7788edd0942050c3bb84451d6a15fc74a86710b5e12fe25f8e828b5f06640cd8ef10afe3a5403d81970ee61ddc3d38ea50f5216bc5a447a78286426a2bfc1430eee0bd41d444458332066c77884a100f6015c0fc82e901661f5448087ed103611148cc8e950ce20dbc8c3828500220692222c19903363bc4250807b03f2015c17480b30faa240440d8e83088a3a54338836f043e0a12222c19b03323bc4250807b03f2015c17480b3088a3a942bf86df1dc515fe1748e96888b1f5448087ab0fa623fc3e5819b00f6015c3b9877705d646d414c829d1bae0a7c10c803103473a7c0438445033b067400b419ba12e435c0cc91c300f607ec0cd81a30afe364c6ff82e300ae02cc3eb88f110ce1f4c47f88810ff6050c3bb82ed15de43da2bfc1a303323904877857f01aa035c75882ef1d4115fe0cc81a3033639048778dff0eea1dcc063846f07920edc16a902b238607ec03d805701661f4c3eb88ff11e21efc43387a705de392c2bf861d230239e23d3c1991bfe015c3d390ff1ced43be3ba8773018e11bc1db82d52056470c0fd807b00ae43bc05980d722071e4477450ef8f221f5c47888672386015c76985ad0811390684b8e409c9737fc73d87a91d3939060cc91c300f607ec0cd90ef1bfe0b8c02b80b30fae23c443387d311fe22043fd81a322062bbe3b9877520562bbc725817d04290846720817d0421440e0a1877721ef0ea475850ef8332068c0cd8d9383f601ec3c88d92a0030f2475cc0e10921364e6c98e9b81ae3ba26c9c2e12386015c05987d30fae23fc478888110ce1dcc3ba902b1da6470c7748aef80ae1dd43b985ad0af3102425d83b708e211b20cdc1430eee15e40cd91991d1212fe17c83a8833706642bc8dff238607ec03d819b097e0b5417a82eb0f4e39dc74d861d01aa445225fc19b033215e46ff81a3032e1dfc76284bf05ba0b9c73a91b51b92174c0f391911c8112fe3ba87730eee0a74015846d08e20a6414f871720561c7c32491c303f601ec02b877f0f0202cc3e988ff0f96220474f8d93236a025c37b8e8715de12fc73f861d1d993a1e3b986af0d62448c0cf8aec9bff09d475c419b8af23a246ff81991d3239cc173819b03461dd43b980c708d611c47438e8e8af315e406382d520020bac87780d501ae3a82877c1990ee61dd40d1846f0792470c0fd807b00ae02cc3e988ff0f7e1e44869c05723023b22800c199236d15e60cc8ec50af246648db4ec581aa) (q (ReplayFast.packedGroup 6 0x15c0d0819f0f9a1f0c0ce85af1ce60b9c721817d218d06760d18199096637fc25584931b9606746e447cd834606642598dff0956124c7468e7d033b0b9c0ce47c3806211dc04487cd1202220c25d47c1895e3b320d1d097034515ee03182ed01910f7e72185af1b890ef66ea85af1d1d069638f87170ee63a020d1c1990286068c170836f034a12ac2bd8d8f077a36248f643bd8eea1dcc0cc84ab08de0f248158ebd1b1a050c1db846b08e2110c2d5807b1cf6371c35582211d3a453410f803700ae01b43df87c10f8623fc48088f1101a206442f888504c20a1413f83df07c2130c2ee82a30b3e19341de4dc78886397a6c7c57b0332050c0d284ab03461dfc3c08773094a125c7748d8f05f6362474b4d8f8eea1dcc255846f07920b8402b8e7f1d8600dc03687bf11fe20347514d898eea1dcc23783c9004a11ac3c082ed1d7203222bdc1a50eea1dcc0cc84ab08de050c2358471076e172428381a305c201ec0fc805701661f4c47f88810fae23c44338ddf097645320d2c1f90332050c02b8775034a124c2e485071c9615ec76590f90a32383c76d80ed02e2052c3f088ff0ff60854726458385f647622bdc1990346069472587750286124c2e4836f03f2019c2508495089615ec2c190871b0643e428c8c738fc223fc72c8de11cc1160e17d820e8af71dcc3bb8143092647b4110857b1d0a0d6463942218e3e1c5c3b982f10da61b5c7338e7480e301c48af8214834b068c17081f9033201ec0a180570eea02cc3ea87d7120223c43f6881b10e21f8c0d2858304423b2c87c84af1c1e172407685070a32052c0b88eda8b0706940d182e100f607e402b80b30fae23c43f187d311fe220441783970332050c3ba82230b92141c6c18d871c06160c0cd8ecb21f2383a6c3c77305f61b4c36b8d3f0c5a47426c1c7750286088c2e4850700ae3b4c2bd851901da052c0b88eec9a7f0bb469f478d8db213022c1c7750332050c11185c90a0e068c170807b03f2015c05987d711e21f8c3ea890110361f4c47f888106de16ac3b98e03043e0a14224819b0af6160c36686d92012186e89a8e108b07015c842457b9da643e470c419b83f201ec0cd43c180ae1dcc8494223895e12cc76941a583460b8403d81f900ae02cc3eb88f110ce1f54480887110361fb41b781990b56050c3ba8dc70442363c11185c90a0e102440d87ed00f6004c00a83c1034a09fc2d183951fd5088e0d182e100f607e402b80b30faa24043f6881b10e2371c110861b00c61f5c478886706de031c898827f053e031c031807b03f2015c05987d711e2219c3ea89010fda088c9088de4844701ec00981a521ea3932110c36f05c207e403d85830af647143388451050a0a0c2388011043a088c110829f0f1a06940e48395010a3f9c6c18d870092028230dcdc7080a068c170807b03f2015c05987d51202206c3f6861b1cfa4524727461b8d561c5c202871f0c920dbc17081f900f61dcc3bb85830af619c41428ce30506004410f82230442186c0d28d8923cd371e0cc877f0f021dcc74f8e651b8e3b8425982fb1d2f1b4c36b862d0df5371e0d182e100f607e402b80b30fae23c443387d51202206c3f6819902861dd48e28e971b8d39960d182e100f607e402b80b30fae23c44088e651cfa3a8e1a7908e9d3f068c170807b03f2015c05987d311fe22040cc87731d3e0bb46e38ee109661b4c36c84c11dad371e03181a305c201ec0fc805701661f5c47888670faa240440d87ed0fa623fc440836f0332050c3ba91c51b8e39b425d84090c2211c422484770a0e483c14185c9053e02ec259809d1bb53a7e20281990e3e1c5c3b98e651dc212cc740c2f10da61b5c73ac6e90c8939960d182e100f607e402b80b30fae23c443387d51202206c3f687d311fe22041b78199238a371c0a180570eea12ec20484490a0e0a142e4821f09663a126e3c14300ae1dd473a87a989663ba20d1c1f9033201ec0d184430f52371c85e91c71cbf397c83e4dc788861ec424b8e8e8f531dd40a184ab0b92141c3b9846f07920edc012802b20560e5c02b87770f52466485e829d20fe0bac05987d30fae23fc47887bf10ce434c6ef8dc71cf5377e02b84088f531dd4255877308de0edc235847108861ec472d886311fe220425d8e8e834706640a187a90346399c84341a39bbe0ba40fc819900f6050c02b877501661f4c3eb88ff11e2220443387e3034646647468e091d1643e42578e070b9203b42838519029605c47494e5b8286015c3ba8e749c1346647478aef9cda1ac426041a39bbe0ba40fc81991c8206740d1819903f20ba403d805701661f5c47887e315de380e0a180570eea39ec87c84af1c0a172407685070a32052c0b88e8095df0ba402b80b30fae23c43f187d311fe20bc1cb81430eea1dcc3bb8aef017e031c2e485071b8e43e428c8e091c060a6c14f83029c071f5c47888110fa623fc3df80570432089c12f8359242e380a704c057237a3a8c7048171029d371e3eb88f110221f4c47f882f0f7e0ba40a180570ee61ddc74e8dc7053e0a6c0138219044e097c732835923c238340b081569b8f0ba41814aef82861dd43bf87730eee0a6414f8dc70fa623fc41782e906063a720d1c2e900f607e402b80b30fae23c440888670fa623fc3df81430ee61ddc20281a31cfa452413082650432) (ReplayFast.packedGroup 6 0x206602b8d8e8f9f07e4203819900f6015c25784b3095641fc05987d30faa23fc480888110e21f3c73d8e7d1d0a0efc6e484ba8f9f01ec0fc805701661f54480887110361f4c47f87bf0e2e12cc38f84af0c9212ac06081990f9e3b2c40c8579089d1f3e03d81f900ae02cc3eb88f110ce1f5448087ed0fa623fc3df819902861dd43bb87cf06de06ac66880e70026000c076861d081201ac8ab8e188f9f01ec0fc80570166332c6e94407833201ec02b87750ee6101c3e78e0b1baa3ad473b8ead03f601948158eaf1c2e41fc6ff80b30fa61f5447f89010f7e21c42bc8dc69c2f050c3b982f10da61b5c6e686111d120b7c6fc4e0b8eea1dcc24c849521e137563e784071c1641fc6de807b03f2015c6ea80b29bc30d3c1334dd58faa24043f687d311fe1efc0fc819900f6015c6ea8de106de06ac001806c9bc31dcc3ba902b0faa2404438819900f6374c3c88de09c1707e403d814300ae1dcc0d282f10da61b5c03286d90c2237347058e7305c23ff2705c1f900f60b946fcc05701661f4c47f87bf00da00146c24dcd8ee61ddc14c8317862e03223e7c407033201ec02b87750ee6031c24987cf1d6a362c75681fb205612c4757907f1bfe02cc3e987d511fe24043e587ed10e2371c003801307860f140d581a7071e373474483710ce2114c23ac78b08ea3f9a6e6c7730eee16bc14c8dcd053e11dc0454dc7a40e113c74484770b5e37323e7c493080e066403d805703f2371c83f80b30f9e36f26f0cedd1d2a113c2d784771bad376e3ea890110361fb40fc807b20fa374c8e28dda8f9f1dcc3ba902b0faa24044388dd51bb61e440fc8493018e066403d87ce9bb71f5448088710fda07e424980bb033201ec83e8dd3089e0dbc238847308ee06a47648ddb0392377e025809a8f9f1f3c76e92071d2937563e988ff0f7e15e26e3c1f90926031c03d87730eee12b42588ecb1cf60b9405987d30faa23fc48087cb0fda206c4388819089e001c8e28e8b0b5e0a646e8829f0115206617280bb00f611c423984771d7a37442d7804b1d16432404e457980ae2062203c19900f6015c3ba871f0e2e1dcc20284970af2069483f8649080e3ad473b8dff03f6371a203c4050af2069483f849700f6015c0fc84070165372690384771ce616bc6e4440780ae125c20281a50fae23c44338d8f0faa240443887d311fe220438b871f0c921dd43b987db080e11ac2378471076e12f43588de4880f1dfc2e98497080a066403d84071bca452422a86ad09811f6e3bf85d303321dd43bb87db1ba5101e0cc8775080e35626c7c405081210341db83bf0f8645247704579892e10140cc807b00ae1dd438f87170ee615e475a8e7703f6363c6ff907f0c92371e30e80b31ac21f4c6c9c6af2311363e0638497033201ec02b8773095a3abc1df8d8f1cda184430b86cf0dd23ada6c7c86510ce240447888710fae113c059847705be37342d78e888af3125c202807b00ae07e46e3907f096a02cc3ea89010fda15e42838d93018206640a18d8e9b2701ec0fc805701661f5448087ed018e06640cb87730eee42ec0e887cf053a144410c8d931c0915e63eb88f110ce1f4c47f8881092e015c3ba87730af1371e25681f9092e066403d80570eea1dfc3c085d31b8e02cc17082e51bf239cc2d7848d1b9211dc67c4dc7895a031c06084970332050c02b87730faa1f5c48088f10fda219c67384091bca141c30886cf0dd2363c6e2cdc50c2e3a0c2888e049b8b3bbc2888e169b1f057c0fc80c700f61dcc3bb802701ce03cc14e81ab034e0dbc90d4ce783f2066403d8013077e06ac1b78df88333425c0cc4ce58aa214d2671cead21f214647058eb301da07dc0b88cbf816643940a544bf8eea050c25f4cbd81661f4c3eb88ff11e21efc433806b000e1022577c3b7077e1f0c76b485f81661f4c3eb88ff11e21efc43384091033001c03641a385f6068a0cec77703de0ea47234199833a06643ba81430b9217143bf880d8aa217520d1c4970ee61b4c36b86d90c22068a3dac4a5080a1dd40a185c90a0e015c3da83b7077e1f0c8a4840c8f871dd43b9846e8f6b129472d41a3a32610320cec143018e1ddc0d18199095e06741d48eac833b050c0638777034643dc0ce90d684231f0c3588ce6833b068c0cc84ab018e050c3bb90830f6a08440d18199096637fc0ce82e3095e124c05d80c7018201ec02b87730eee19c44068ce30d6209ac10c91892281203638f87170c2218fc736866110ca0c6c480829f10360a0a3dac1990956031c0d181430eee420c249807b034606642598dff033a0b8c02b81a101661f5c47888670fa623fc4408aee8423068c0cc84b31bfe067417184ab095e124c03d819700ae019c38f87170c92084440691490f6920360cc84b3034637fc3b987770ce22d22108c1a3033212cc6ff819d05c612ac24980c700f6050c02b87770342067c05987d30fae23fc47887fb10ce084430e8e6d210506760ce90d68f871ddc8918ce4833b031c0d181430eee06748cc83a91d1106760d18199096637fc25584af0926031c03d80570e3e1c5c32487c3101a20640ce85af1ce60b9c73890d9223506760ce81ef1b8920663c0808108ee12343e6480d8ee61ddc74691490532448c18a8ce48f9b1dcc3bb8cbf0d6a32f23e1c1a3033212cc6ff84930176031c060807b0286))) (q (ReplayFast.packedGroup 6 0x435a107c7750ee6359435a8d62833b0dbc5a040eb82860f048cc82ed01d6124c077827d041e09fc6ff84a1033909fe8e1819902861f6c7338ecc84fb03bc249849d033b362476b40ef8926125c24d849520fa160c6c48eca81d70f041768143033a0f0417681430eee0ea407780eb07820bb48cc819900f6015c13e820f218202cc3eb88f10fc63ac4881881884fb1f0413e827f1d621e443ed427f9dd209f62588ecc81df0f0417681430eee0ea407583c105da466403d805701de09f487e80b31d6209fc03d83c123320bb407580ef220609f602b87730dae3a3c3088eb115de0b8488840ef81d60f048cc807b00ae03bc0d490fd01663ac43ea890110e203ac0d483c12332066403d86b710c612ac3d484751dad06a62598ee281df03ac1e091990332015c0778eb101d6440a077c07b0eea1dcc3bb84ad1dae3ac46c88e8f077e0b841b780b319a61f54339878f12021fb440d8871035603bc0d440eb87820bb40a1819d07820bb40a18777075203ac1e082ed00f6050c02b827d218202cc3e987d711fe23c441788810fc60f0c6c388191d6a399c7564819a33206640a187750ee61ddc3ed85c91b06362440c836f19a619c47338eca9033141c02b8e8b0a5214647038e9301da05c40a547db8eea1dcc3bb8ecf1d2a3bc4815836f237e3b721e1c07b00ae03ac1e082ed04fa430405987d5120221c43e988ff110246640cc87750ee61ddc40c87db1b163a246ff8ead20560f0c757481981d634fc1e0427d81d60f048cc819900f6050c02b827d103243f405987d5120221c413f8e891bfe11d46c48eae84ff1f5c47888670faa240443887ed078246640cc807b0286015c3ba88630b92141c6c4840904fe004c4374863833201ec7788e95133611d476e4819880a0f0417691990ee61b4c37481a310323ad20d1c14300ae1dd42e485070345206603387750ee63a5472291f31db909f607583c105da4664031819900f6015c3ba877304fa43f405987d5120221c43ed8e891bfe11d48fc8eae8fb716ac3c887da84fb03ac1e082ed2332066403d80570ee61b4c36c85ab04fa3ff2075c3c105da050c3bb83a901d51ed68ca821488eb0efc90343c58eea1ddc66740f1862a0272075c0eb01e207e43da84af1d5903c607583c1233203c487e819900f6015c3ba87730eee02cc3ea890110e220646c58e891d5a37fc81584af1d5e3ad41e1c6711b8e334c22983c3078a0dc41b6847490330f048cc80f121fa01ec02b80b301d606643ba877f0f021dcc3bb8ddb0f2220641b78cd30ce21abc35a8cd519a21bc43198ecf09563b2a40cce95095e3a2a075c3c105da050c075819d83f20672075c3c1233203c487e819900f6015c05980eb0faa240443888191d6a37fc2558eaf077e371a40cc3c1233203c487e807b00ae02cc3eb88f110ce1f5448087ed01d60bb403181990d6e0dbc0d5801324251ade8cc8e95095609fe3eb88f110ce1f4c47f88812332374c7048e8c81d703c41e082ed00c601ec02b80b30fa623fc3df80eb222a18441358225242e398a075c07b00ae02cc3ea89010fda1f4c47f87bf080a16ac25a83c105da018c0cc87750ee609fc1b79215035206ac3c88ec90392039c00180eb079201ac6fd846d02c2013c1f7813884ff1e446e940f1878246640cc807b00ae1dd43b98777096612b425887b50d6e3ab46c68e8b1d9e3b2c1b782e119a602cc339878f0faa24043f6881b10e206a40d591c501df113c2d4801101e203bc8f3827e8f6b07e40fd8eb48d6f01ec02b86b7016612cc1e09199033209f63bf85d304f91ade25683c105da1dcc3e986b711fe1844440878d0d9d09f63ba87730eee333c6ad827d07363a2235bc7d711e2219c3ea89010fda39b46f28ce71d5d0f060a1877721320f0230dc1cd14c115fe87180b2880f0b7c84743c1880e0f0475844bf8b523f9a1e0c4070332050c3ba877303f20f0424984bf0b9215fc30d8ecd205643e428c91cf0f6a45541ac86b7193d1ed60338c731b05186e2528ee8897f1dd43b984bf23863bc425284a122a636f225fc4930eea1dcc0d2902b1c4e3b8a1e0c1f9080e01ec0a18057078212fc2bf907f01661f5c47888670fc620643da8e030782101c25f81f900f6015c0a1857f20fe02cc3eb88f110ce1f8c40c87b50eea172428385ab0336186a40cc7750286172428380571b1e360a25fc1990eea1c7c38b87730eee031c25784b309561ea43e08e7f1dae192430e8d610ce21abc7208d63062a0a621e0c1f900f6101c25f87cf02861dcc0d282f10da601946e68e7f1d1e0b9410f83c0897f101c25f87cfa2063b8a25fc0c703f2101c03d8057095a12c476b8e7f1d9a0efc17280b30fae23c4433840b088b1dcc30886170d9e1ba47734407880e111424984970936125425f907c888b111473b8407033201ec0a180570eea1f3c2e484bf0a0e41fc6ff8ce30eea1c7c38b8773080a206430e864910c6364c6b047cf833201ec25784b309563ab46ff8eaf0c3a0efc7368dc710ca15e64808870888b101c0a18445092e126c24a857f20f9111620381430eea1dfc3e785c90b8a15fc83f84450af1332e17580c88af31dd40a185c90a0e15fc03d81f900ae02cc3eb88f110ce20643ea890110e21f4c47f88810f7e1dcc76984bb08e215e42358eca8af3066403d857908ee481c6e885af1d15) (q (ReplayFast.packedGroup 6 0x3a141ac8e9b22a108863ba87770441088e0759208835301f48a8419d833a06a406380eb064e050c3ba87730eee1ea42558e331dae071c3388027053a3a3a0d4c06b0f9e0676060806b01d6050c3ba8777033a088c1de82712332474c3c781a884e303ac0ce8223077a01ac83f82708447031c07583270286088c73384ab0f8219c4765427181ae124c063814300ae1dd43b98777035242540e3802701ce03d414e8271088640ac3d88e7b1c1a37bc03e835902ca437a138c49301d60c9c02b827100fa02cc3eb88f10fc60e6c3388e7d1c1e0f7c6f8439b80ae38646fd83df1d0909c624980c700ae019c35b8e731c0e01fc1ac80b321ca458a0d4c0d70926031c075832700ae1dd43b987771c5e38f481591791c62468c2d7829900fe38846e0829f016600d423b912901150676035819d035203043ba877702861e3a0d4c777018e1dcc3ba8143038e009c14e80f501ce4254075832704e212ac0d481fd1c32383c13fc6711c0d06a68e980d7092603ac1938057073606a403e80b30fae23c43f1827f00ae187470c8dfb07bf0d648b0439b81ae124c063805703323b8473e86b71c1e0e6c6f84271880a1ddc06387730eea050c0e38027053a474c01480d7092603ac02b83bd096a11b4238827123990e6e03e821f06b2059435d427180fa43420d4ce990c3a39ca0cec0eb064e38f40ce9199035106760758e3d05d2035c24983271c4618740ce81a9a2f212ac066419d81d6015c2d7911f1b8103c607580ef9c7a03363c88e3680d703ac0a187750eee0bc484b80cd1c52430c0e3802101ea068c075870f1c521dd43bb8143038e03d46f5816522fa015c24984ad096612c47578eb51d5a0efc03540cd819a03c43b982f101de1b4a078c77305e203343698143034a019482040ef80c6050c82040cd819a425c07581430eea1c5c3bb8721092612b425984b1077a06740778e3303523b5c84a81c700fe384429c80e70a2233241cd80f0833b03ac25983bd0962124c060909705e2050c02b87750eee1f04717807d05c242540e380b31c1a039c07a87d71bde23c40b287e302921f541ac8e7a81df03ac25983bd096212b424980cd212e0bc40a187750e2e1ddc39080ef0d6e38c476e807d05c242540e38e0f0a72039c2888cc901e30e648a840ef81de466407584b3077a124c060909705e2050c02b87750eee03c484a81c7004e039c07a82710c2239b40cc886905c2235c74a8e071bce1f94288921881e303bc8cc80eb09660ef424980bb212e0bc43b98e2505c206740cc847108e611dc3088e2d1b821b3c02580f081df03ac25983bd095a124c84b82f102861dd43bb83df1cfa1adc7188edd05ca01f407743df81d612cc1de849305e2050c3ba87730eee0f7c84a81c7004e0a7422282e105ca39ca222c3bf00fe425c17880570ee6066405986110fae1b3c47886e910ce371420443df81d612cc1de8493212e0bc43b98e2305ca066430886170d9e1ba471d40cda12e0bc407581430eea1ddc0668e292186071c01080f5034603ac3878e290eea1ddc0a181c701ea37ac0b2917d064e015c24984ad096612c47578eb50fda3ab2066d09705e203ac0a187750eee11140668e330443430c0e3802101ea068e43180c8819b425c22280eb02861dd43bb81a3019a160c71790c3038e15ec07a8862819b1dcc3ba9097088a069481581a305e21b4c36b8611019a0b8403e80eb0286015c11083bd1c1602cc3e988ff11020f7c6fc8e7c87bf1b6484b80eb064e112425e41a38ee60bc484b84450da61b6406682e100fa03ac02b8775080a125c0d281a3077a02cc1ef87d311fe22048ba84bd243a3b72222c0eb09660ef425884ad0926030406682e100fa0bc40a180570eea1ddc05987d711e21f8c22287d5089a38cc0d49095038e384407380f50a2248646fa47d581d6050c3ba87771c5e1e3e0e3802720e51136075814300ae1dd43bb83df1c623b7484a81c71c1e039c07a8511243237c2222c0cd00fa0b8407584b3077a124c02b80b30faa24043d584b1095a0bc4226878f1cfe111476b444d80fa03ac193814300ae1dd43bb8e2f1cf63b2c0e3821f089a039c07a8017006637ba3c7c0eb09660ef4256849302861dd43bb83df1c623b7473e80efa12a071c70780e706b24472066c2f101d6050c3ba8777019a1e3c8cc8e8f1c4a03bc86181c701ea20642bd886381c207aa40cc0eb1c4a425470387750eee050c0e380f51bce0594019832700ae12b425984b10d6e3a543e087ed889a01ae288806b08121f6e86a87be8ce703ac0a187750ee61ddc71486731d111e3e06682f101d6050c3b9878f034a1b5c3698065080a18446e687b11d1e39cc03f849505ca399c1de8df88f1f033417880eb095a12cc258878f0f821adc1de82e5088b01fc24982f101d6015c05987d711e2219c1ef8e330352111484a91011c211f0607581430eea1dcc3bb8e2f0ce63a2a3c7c0eb02861dd43b987771c4619cc73946b781d6050c3ba87730eee38c47468673a1f6071a1efc0eb064e11240ce43bd83fa080470a90951c6d067603f80570ee6066405986110fa61b3c47f86d92171066602b807f223639b2075d0d70f4e03aa066c0cd01a60f7a075c0eb01ae033406a81990eea1ddc7508eb1033a0ef21e1c05721c10f063ba877321e109fe8ac8e8484fb1b7c18440eb81d6) (ReplayFast.packedGroup 6 0x5a034c0d300ae01a23ecc36f03f20b841d1440780b6101a3ebc0ed00b2433a3eac06320e51f4e3ab90688f9f1e6c82447718e6e1dc23e6c73720150d0e02683428f971cdc80646098e7218221a4c73d069109a603182688d1b1dcc346426d80c609b2135c06304d509be031826e87071ddc1c147698e6e1da227fc73b09fd165e3ba85968d231dcc34845998eea16622cdc7750b3516563ba859482af01840ab415d80c205720afc06102bd056e030815a82b301840ac46078e72181a307c7390c1d182e39c860a8c1b1ce430645058e761412280c73b0a0113f639d84fc8a071cec281468f8ee61a3a349c7730d251a2e3b9868a868f1cf41a3434b8e7a0d2a3b5c7370ed51dbe39b876e87131ddc1c443858eee0e121c0c777070116763ba859c8077110c01d47c180d6456a3dbc75520951ec639e901e8f53018c7e547a780d636c23c7c06b1b5d1c860358daa8e1f01ac6d346bb80d6368a339c06b1b6516be351878880d3384c03445838bde00b2225c8e5105111163d287888843155c3ab8768878b1e941d7427fa1d2206a108c03f00be45a2107c06508410676873885282c717142e384db0b3503c6457885681df03548f8408785ca016c0fc91e9010e423a075c7f3102902ce1a990b2810f204447888528077462c86d918b05de01fc3b98777075203140f68209041a021c8d185af2156079c14f83150da609d401d80eb0166083c19340b3a3160bbc3bb83a9018a1dcc04390ab062a1b4c03f81ed041208348d185af053e00ec0758275016619ca01dc06b00763662059d18b05de1ddc1d480c50ee6021c85583150da609d42d781e7041a082403585c30892160c07587cd01e202cc71183531bf902ce0cf8210810f021c05987750ee62dfa075c71f0e2e19042168648819b01ac6cc83531b4902ce043832723160bbc3bb83a9041203ac10681ed1d4e160472a8e831d2a05ac16f83532152467a043d18b05de1ddc1d4820d041207b40598087019a03bc13f9208819b462c1778777075207b410480b3010e00fc106907b0eea1c5c390916902c607940c4853304fe09d4066819d0ce239cc74983530a16324a13fc03f23160bbc3bb83a9018a41e43c08773034a1b4c21383150889058e1778777075207b410480b3018a41e43ba8773224a0c543698275019a19c47398353165d03be07581ed018a01fc3b9844b0b0239547418e95033a0b7c10f86d71dc618440774087a3160bbc3bb83a9041203ac10681ed018a1dcc0438e231c3a38dc71292091b820b7c3db86d7019e09fa043d18b03ce1aec177877707520834062877f0ee6021c33881630da6174c18a83c4810f021c72143c58eea0f1413d8bea8d77462c177877707520834104878108923a9c2c08e551d06375c1a981cd091a2a7a059c06b1b3236941a980b28423112452e420f8eea1dcc10782110ee6067c7438af084231dcc3bb8210841f083c3588d608d6f216443a46738d5e083a30dc043205901de0208076810f1dd430d8dca807701ac6cd8d9f0b86368c6ca80ed007607340678087034e1f2c47f87ea816701ac6d28da705be19c40598db48b071e04246419d833a3a52226c0290805071602087750eee0712222c489013903ae02c805b1c0902ce03f805b00d61dcc3bb82f11b5a03ac24a80b30fae23c4408844504ce086410f829d1b4d1116178806b0ee6184436786d70dd212c46d986171b510f7e259857a8783089412a43bd883614d21cdd16b050909fe3088e6e84e3060410a42238e9a3f9a110c2f70dad07462578648833b19c4778416580b637820a1c7d9016504562b585d481e303c435a8cb481e31dd43b98c9d1962112463e408ba35e022a077c0db1b0903ae0358d9f01b636b203bc18500ed01ae86b87a700d5033613f8e1880d745fc07583270286015c3ba87730eee01ac0668e290e1e37fc0e3917d005203d46f5816501de01f417186711d5e11bc24984ab212e3ad40ff835481df033433982eb1d11033603581430eea1e043b9819d019a46641768221044611ac23790010af503360ce80eb02861dd43b9877701de0334815846f1c5e00a40e340cd81de01ac83f819d01d60c9c0a180570eea1ddc06690952186071c11081c901ce03d417580f10b92141c13881d10ce239f47658e0f1be2087c28c83590066059476d814d0fc21f9447f88d70fbe204c08a826709de185475f84251dbd074684a8e8d1c0e07f40e8427180ae386474c8e8503fa0d64854839a81e30bac07583bd01e207443c883c083a31dd43bb8143038e03d4073909501d60c9c02b807f094219c47398de71c0e05941ac81490fca235c3ec80b301a6390a078c0eb077a1dd43bb8143038e03d4073909500ae3a64778839b00fa470c3f288d70fb23a6c05940cd81d6050c7178e3d1cce0332077c06b20fe0674075814300ae1dd43b9877701de172428380f1088611bc0158029076e41b471e8e2322861294207886b115e20548cd80eb00ae441471240f1833a1dd40a180ef0b92141c2e2840500d641fc38b872101e2425467240f1880a421c07580571c7a388c71882230c3a0efc8d1840f1c4221ac10d91b281df01ac0ce80eb02861dd43b980f108de00a483680ee81e301ac202907f033a03ac1938143210e03c411082eb244201f48eb87750eee050c0e380e7212a03ac1de8e1903a2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c679081711e1125764ae85869baf125c6eb840c9b4b19c46d24eed809a04f2774c63d04d53b9e17a80c89dc71a643464ee181d203b47854cbf80b232fa76fc21d054e467276ec0bb01721b4a181c3130d4e0244167427f85ae0c0c13f919c9db7080c07d815e9daf0dfc2684ed385da0c6a767c6771d9b0e5c1398380923721ec48d88a710ce1abc33a87010f253b2e1638ec981c20272762cb23164a194c58e4ec38ade1f2a75fc79f06c93af62ec85f89d73188c42988b49d6f1de42ec91329d6b15b42e84eb3824a0d1a758c3e500593abe09683469d5b1e6c3b54ea989b6165a0a0c0f5037d04ee0a0801b02753a9e35787949d4b0fbc2824ea38e4a181a750c4d520d53a7e4338e4a9d3b135427e4e9b8f3e1e2274cc6950f113a5e43e88ce9d2b1e6c3c44e938d3a1bea71dce3b09053a3e393860c9d1b21c43f64e8b8eae414a744c86309053a1e26a84fe9d0b1e942ea4e8387de140a740c1b706520e1a73fc88f116e17dc38284f29cfb13542814e7b8cce181a73bc329069139d604b81ea9ce70ca41a34e718fca215c33c4e6f87ea1412733c7a50b9939963d085d49cc71f8c433867a9cc3134c27f4e5f90ae208a72dc55d09f939661fd860c9cab092c3d84e538f4a393e39e87889c9b0a441c34e4b8d5e19e2723c7a10f1139162f1868a9c871e941d84e4188be165271ec7f70fd938ee42b88769c6f06dc2cb4e3387ea40da718c5e7005938be44884f49c5b1e8c3c44e298262140a713c5e70bca00b2712c8570fc90c5e26a8594861f0c3c18b4e238e1a1e226fac59f1be9388608981dc9c3b20b41594e198aba173270bc3150769385639c87889c270a443464e118fca0c8442383769c1f394c3b24e0d85220e02705c2911c130ca41c04e0786420dda702c227052d380e03f807d1bf537f647b88ce9bf7176c33d4379864a0e641bc4df58992162a6f8c2f506fe460a6f7c05b10d6443c84e9117001a09826f5c07f09421f426f3c01b04a13796235846f079212426f0d14710c9376e2058dd78fb601b26eac2db0745374e01b8dd181aa01b26e6c5e90d15372e3b680f10745372601b840b1b8f1f6c8ef4dc5807e026a6e0c5bd09b616526dec6a7091d36d6028825504a600ac09984029b670d440a44db18ad6173a672c2ef19ca0c6a6d7c72b045600b42f282589b5b07f41ac81489b57136c2d985949b53055c0af851d0329369e129825506560d1a32bc7630cad2bc634b8af0838706fc0e181030b293696150821d11dd368e03d805b05ca07e48534d9f806a01b22c1c5f10b0518d631a86390e55366e4368408873701f4170836f0735366685782609b2b22942c24d93863636463d183b09b1f12bc1074d8d907e0d026c5c061041203226c4c7bf217e34fa6c3c7c91b0b20542604d838416055a6b2c6990d21358e2f186069ac30bc4374831a9a7f0d3c2034ce7874e0322672c3ab0d3e1e22639c20d18e5338e1d5878899ab04e40a080f72051334e2a584d320d533461dc8408999f1b040644cc981e6057a65ac261196300542054c9d8966242a649c2d90c2a1b7435e4c7385fa4042578c5e30d211f5e1a987d695df0c841b9499b9ed610cc7b2491390f61612164c2c90f11084e2858213232a052a487c2d90c2a1b748128260921b14440a8490b85fa1b52484c7850769241e81a8250920b141c308820e9207185c480c3b9081523fe10480f302ad23e617e88f189620322477c2d722960a02476c6990f1123ae80c85fa91cf101c85b87d680d307bc0e5803300d1201e0bc91de879b0c0c46b883286b70d6c03643cb879a0f2c395423f847e201c40e48e590de1fb246dc1690fad2366885840a91af4574036407180ae01c2045c0790115234602d8d848aff016c2bf4199893a06621e1c2d90785232e02e90ca8fe307c43f848c982523fea462c0d70975230624c84c091770b6c18448b980fe481a23ac07f08e9066e172819a916701748b348b18f464142457c777206522b60f89200915307c48f2489f892e37922e1c2df225d01ae03585c2913b1cdc802406d80ae01b2037c05700dd17ee39885fa84bf016c12f428180fa0a020d3c07b034d06ae03d81aa88170174205445180fe1142204c05d0811103e02e840e881b0174206426780b6099a130c05b04c1099602d826482a301640a8414b80b2052a0a6c0590299053e02c814e829301640a4444f80fe113a229c07f08a5022603c808886831cd41a044f98e6613e227bc73309ed13d639984f4850b01f4142445580fe1152279c73309e50a0e03e82828bfb1cc42fe45f78e6217da2fcc7310bf1108639b842080ef018403b489b91f223aa44ac8f91189222e47c889a90fb23e445c47eb920e1faa412c9071049005e478801690b723c4464480791e2201a3e8c8ff0fa1214642d88509087216c421482d90b620b23fcc85b0ff121ee45988a890eb22cc44e487191662252437c8b310f91fde45987f690cf2394468486391ca21ea42cc8e511751ebe48987ae90af244c465485392262302414c85911b5206e42c88b09033216444f481590b2222a408c8af11b1202e457880a9003235c45647f391ae20023d5c9010f551df6487877c8fdb24343be47eb920a1df23f2c9030ef91f8e485877c8fc324243be470b91de1c2a3efc8ed0e151ebe473870a802f1ebc00b47ab8f56) (q (ReplayFast.packedGroup 6 0x21ec24183d9137248ec1ee923f1356270c27e89bd898a13542c589bc938714ec4d289c313a548fe3c285d29387194c87049b9a44e16ac4a48973247a1a9403d807f00f2234c433886f10f6246424185890d5e25542d587850f26471c3a589b9134a17524dcc9b90b66270a91ec78500fe01f43578e4b10ce24644bd85d50ba615a42d591c7130948ee2e989c4a47306dc90352378e6a38924d2c569138a0f742b189aa92e71cd403f807d072239c403f807900fa3f7415886df0fc6218c24049498e6a01fc03e89490d2e1a9434e86a3134a269c4b98391246b3894725494992921cd44d186a70d3e1a644be89d913aa0e4471292269c3b387446a5231a46201e403e89a712e61a5411e8391134a48ce1598e5f1c0548c635086a7134d2526918893d0d4e2522918c73500f201f411e8391245f3f74159522d821e430a915c74b0f2548a62a584fca44f01fc03e8e4aa44b1564298522385da09ba910c0270036095a65eccbd0002003c6e3521f844a09b290ec5e30d2e182290dc1691f05486685891dea42f0ca41c14cc982ba33240ca5215895a0bdc34386d0a31f376c8c75167843e459a909c04d027d3be61ee8ffa9deb0e4c1ca8bb282cf3d3477e81671df105ce7a6817302f63bd2908c387056e22ba907c5fd11c21b928bcc10322f1371606f8dc4a41b29cc53d83dd14e9482e15b86032413089c12a520789aa165a902c2070281480e2f6802c9fab1d047ea8792a4031e8c37b51ff877611cc22751fd870e0ea28fdc687206540ee116903aa3f30b941a7857ea3ef05f406991de87c300f42fa83e0a3eb12ac2c985c4a3e71a642f7845d0d15474652a8a65047a295a367c7a123a11b3636680c70d9d47c614882cc9d73176475e86b11d7147be38c87110e3e1c9483382ed04d547b60258098a23701ec02e850903f6446c66849b5935214f44da51878c3a461a8f4c59f099213ca8f3c21b232147962c981c0a3c714440a551dd8e4a140a8edc06500c61d6432248a986b222a28ecc6b10c41475e03280610e4a1c6429c51d3843e2342895c2df225547463508788a39f05b40f882148e4300ec39050c78b3e431a8e6c869221e408488b800b0295472e2f08608a3931c9438c85349f070b9473c46478f46455a321c6470e32190a799d1c91f06074c79951c983ae072c79651c78e821e4a8e2c45f0d15470e3538097092146fe0608025236d03b60fb80eca37b08f42fe51b78d3e1a542344ddb802a00146ed51b588e2100a8d0c69d0c0d3786030805f234102266f08088a3671d5c04551af898e13ca6e4c3b91b913bee0b98efaa3433d348d08177234705ac77a51a180c23d3402f8ef79df6059c77b4f4d82fa05e40b78f4ca16f099c85b81509d1f1a941258e8f2051467e4a2892106ba25028cdc6a50c1d46662f08644a32b1eb400e8268a3271f1443491fb081137560f98dd4a3230b6446840b382de02ca8c7c8cb04c1462610d918785ce09828c2c4bb11af235c44251818c66412215dc2f3045a0aec81d8695063545fe05d80b90dad45f61e48466a2f316440e35175a0ce09a28b6c581035545ae1ea872aa2d3164c29b516785be099a37cc04f080613ec21f46f58dea1e1437c516381fe14940af516188ae37022e1c07f0ce2087c46882610b86205c18088290d79457e256868307aa11a28adc7e310ce19d2453c867114d28ee221867493d3456c51d89e9021e2b2a51dc10b022628ea8adca191526043461c515980c603228abc7770f1145563a18764a2a7158c835514d8bb617da8a5c7850765452633a90a30f2509d63b9827505fa1b3a274c70509d217ea8a3c1e703ca011c04e448f88be123a88ac5e12229450e43788bca2830cb40908348a2771abc7fd85db116a215c33a51358d5a177433a51338d4e025c167513187ce0fe4016444d80361132897c04b014144a63528788a24b0ebc891c2ff0dc9238643e88e0a23f1d54045c79f0ed500c6018808aa23b1e7c2b390529b33366403651198b4e043486151158cba181a888c7510bba3f9a886c10709e9442e3aa876aa20b051c7b8817d1dfd440e2b49052a2030c941cc907ea1ff1e9487ec53b0ba943ee1d483b0a1f33f4c3ca50f78696041c27b50f58e1643c643884f2a1df1a743c44eaf9d5e43a609687290aca13fa872c6ab0f29438e3f588f521c31d043b250d98e4e40a286bc8591081434e3ac83bca1a3152473050cf8efa1fe40ee50cb8bb617e2864c3a92315431e26484f4a187131c29f84f4a08f169c3a981470a7e0434289904709e943062d58586a17b1f8c3dd86e2a17709ec1bb86772173219c42650b58ab63a2a859c7e310b217da857c8670ced42ae2ee90a984f6429e7128676a13744ec3ca507f871a41fa84bc6530bf142567f48586a127136c2cd508f9136245a717ce2f0fc1421e74684f29c1f1cbc70750558eae156c82a508585da4122841c6b50fd62454805507f84f641f63f2884706e541ee3c1877f20e708cc11a872aa0db1e0c3bf832f20d31cac11a8386a09701f416b876ca093089413550378c3a1032076c0ed197d40ce754846ea04b0b941009116a03f011c808c0e105720272806c20506fe06fa805c7490f29401617582b7044e0a52488c91111e5400626d8e369ff7176c2fd4fcb88ee11cc78c4ef18dca1eec47d4eef9122233a6e3cdc70811) (ReplayFast.packedGroup 6 0x2a4a712cc1f071e2a5a70eca9b071e308a701c8f721c1375e06b91849b53082c6d4421383ea084a1cdc1f9073501c606b80709b6712b48fd49e38c9a3ae24eec4a32235276e3a491d893b3035c8c949d5871a42ea13ec0dd04f9272e02d9024938b035c6eb40ef85b203ba0ccc0d703310f0e06a83c2900f00cc40349c38d3647c24dfc2ed232926f60fd916c9373129481b49ab898e411a4d1c1fd1b6526863d086fa82eb1a7c37d406982ea01a2460c0db118122ee06c88ba88eb127423a48b385c622ca4c2c0512415260624a91fe92f7081c8fa4977840e47924b9c7a31c2d25c60718ed29293193475e493d85f63ba244ec79d113924e63bb80bf017a432249bc38b130924ce34b8e449247081c8bc46298c5247ba472c2f31fc511ee051877b12861e1403d807900fa1a8434a869f0d3a248c2d48933126e2394795847b08da094c2c9897b1e6911ee47286a10d2a1a7c4a180a30ef61a7449185a9126624dc03c807d07923d0423d8f4491cb1a8434a869f1286028c3bd869d124616a4499893700f601f447284ab08d611a42c983c91f0a11ec7c3493793660cfc4b884ab08d611a42c9802b07aa0f3c4b9493380f201f449c8933127a24da491c69d0d3e1b6491889a291cb1a8434a869f01461e1447280bb224e02744c085d3129123963c2894301461a8434a869f0d3a25dc19f807d08d200ac1e488e51f32248c7cd4949934216944d549238ba611ec4d048238d421a5434f833f104602ec04f809d134a007c23648238d421a5434f833f08d611a44d2801f01410cfe49189b30139028e0518695067e1a5c4ec89430d36260c11e882291cb012412c482380f201f44c18391056620b439a877c81470cfc4b180a3104601e403f86a10d3a250c47282531e71239634e86a112ed208e19f882312c520ae235846909aa0f2428148238d3a250c19f882311ca028c4a484710f0a01e403e882b12e226e44bdc5d312f608f44e2497180f601e481d89bd018e12b42548297053200ac11a846d036e165c7948f2f1e5a1c6c4b849bd88d611a401583d31c6e0a6a415c943067e208c47289c31056028c03c807d12860cfc41188e50d3a094c4bb8f349373094c79a49b3803a007c4d6c297018e11a2415c943067e208c472903b1056252423889b3018e0bdc23483cf135926ce81d894908e20a5c0158469095a12a44d6c9b300fe01f43768643135926ce03f807d0dea19844d6c959246e24c62ee867a90ef18748c740a392860cfc411887712c61e142e9882b014624c249ece03047a3872498c93d072225ea160c7050b1502a60db85988147252405180a9014e01fc03c807d053e1a9435082c7058227647d68e0311a60c1443788391b0a120243bc943067e208c415894908e226b405d846b08d2007c1e483d30b2e24c449180a103c2140c4b18943129211c405089a5137a21da498c7350d42023449d8393126126b64a4847111ca449c04f809d003a007c4c0846d08d2031c14b89a5137a21dc4b149a5836e26662cb892b8e520e1a43bc9490f0a1a7443b85d3138a0f744d5487780f601fc03c807d09063e1443b887f036e211c416898513312396415894900fe01e435286a113b2380c469886f09060f744d7892f139d20ae4a4807f00f201f44ee88e50d3a0e444ea823d056620ac437848307ba26b4497892a930b01ec03e8e069303007c0238e7d08d924be3c28e18924702e405d8297005611a2411c33f1286252403d807f00f201f42d5892313022774472869d13aa08f41598823105622844378589090626fc1ec83dd135a135427e85650ac624ba4c0c9430e6a0cfc2d58923126224f44b1497d89660bdc064493d8d3a01e403e8957127a48cc4bbc957047a24f24bac5dd1cc525ce03d807920760a6c14b80b905ea0bdc04e83831e5e3cb4794871d12e31874324895892631a9435089d91c4a380a491c39307222394491893b0d4224ca491c94900f601fc03c893113061a744be8e0311a621bc43d84830b120f641ee897712ea1354281812709fa248c2b18363130924c64a4807b00fe01e435286a113b2380c469886f10f6120c2c483d907ba27044d784d50a06049c27e89310ac60d8c4f148e593ba1a844c0433f92860cfc4b98785125626e42ea433f93b6250c19f88e492530dfc1d9433f8d3616ac4b9807b00fe0e2c1c889cb12e224a443b8fd3114216244bb81b7067e25d426a859b0d020e144b7839720b90cfe4b989a5067e24ac3c285d4925325cc4d2869b129201fc03c848324760f744ba48e592861cd44728928925b194c7ea49298f0a250c4a4869700f201fc2418973125648ec08a85d5125a15a44948363136548ee4b9892b244f1e144f0c55d0ba926e64b989b8925b0f7449649db928625cc91f892a937b0e2c1c88970933301e403e8999137a25c24e5c393072224e434d893293870e4c1c88932937b08f415949b98ad215ac497492d8ad215ac4ed8363125926964d2897d0d2e260219fc53b12921cd403f807907ba120c43c886310fa224427c84f309d20cfc3f1492f93c20d8c49749a58d4a1a6c4ea492b929201fc03c807d13961a6c34b897b138a0e4411e82b3104620ac450886f09060f641ee89ab137213f44d2856513a60d8c49549b980f601fc4de497392921e1403d807f00f225cc91e86a5244e233c46988f710de))) (q (ReplayFast.packedGroup 6 0xa74063846f07aa0f243034c218e6648d46338c211262067c469887b1be947d691a8c50983b08d4113860886ef09cc2218f350e661f9445091f51e560ddc60e8c4d033e2a4a8facc1f189e2a5c0cf8df49c2b0a74015846e866b00c413984430eee0cd439c926123ea111470a8c36a3eb1ce43bb91f524ce11141c9877915ae47ec9328adca4cf0e4c2228adea3eb1ddc39c91f5088a1de49328c4b23f6315a8fac73923e9498614483350eee09cc22192610e6a499c935923516cd49ae39c84451a4d499e9308735051200c4929833504e6110c933926b246a1ce43bb84451e7149ae39c8777088649ac222873524ca2e048fd8d70a4d71ddc2228d74a4cf1cd43bb82730886499c91a8739088a35da934c7250e3214ba933c7390eee11146bc51fb8e921ad4498926710ce0e5c8fd5267899217743a48931119e234c44d887b063a49346fa4a99953248d454b5261888609cc1449253066a3a7c39c877724c211146f9526587e24452931c3d90c0d498639c877723e9497e358865120e1496e10180fb0381075626488cf11a6224443d81d4866b494c144803104e6110c19a87a524b5497632986e4a4b709cc2e98334a4b3192c31f49cd895a1b4a1a6c53b0a5d0cd61a687351f0e0cd44e68e1587262b2219ac7351c2a0e4c5718adb15c22b5c72587410bb6132446783351135495e19d84f4a4ab3e6469c434d9d3e316461b8c5518ba316c62585db1c961abc3a084c9119e219c44d89190f2a0d3460641d59bea075427a4eef9dde13d2929c79f249549461ec84f6a49f0e5c926c1970705492e3bb87370f11492646f86e2a48f196c88f52458e921ac43c952438eaa18fa919d233086d490635786b51ae13cb63578f2ca47f0e9c1d7428980620a2291ec02d066248ee26f872aa09b13246fa904d09e524962ed89250bed48ce21d856f0f593a5639b8e94a20b16b488249298f42174a144c2890f460c54143846f004a0f24494923309213e6e3d18f9aa4670c5414387770122032471683a70e2a0e0a143c4ad240100c61438030999333240c94287a416115c22d8ea9012e39d414381e69d53008c05f829c850f06d40d8923b050e0bac7549232a4770a74064822706260b4a74dc7371d35482e04b91f1836e079a754c04d05a53a363d183ae924b3a5c33d43ab8eea06dc2cb87131c5900c63ba80310b2e1c4c39284e3075624947548e8d0e6a2ab48f85195a32a24c28f8c77504e6110c222923d139a3492746c445186d249601883ab0b2e138c392871308b61dd42218e8d24163aa44928273088a2acc8f8492d8d5e24b2905c77504e6110c222923d1e5d3aa63d192369d1b00c41d585970e261314754920b24761dd42228e8c91fb21c447e90e09d1b45e43cf8e8ca47b116c492d1ef124a48ca746cd471d1a044c56f4e8d8e663a3427a853d1aed48ee38992378eea1e22919c29d017e00b283ecab9064241f2918c42f0921482e389877523eb111462c4d978cc61902492c22723090eae2cb84e30e521c94389877507061e244928445075524d6357907087570a34144827307560e4c49a845b005a02546cb49cd9e5648d469743ab8f461cd422b845b08860eac8f891ef139a00b28f8c7351c290eae4e4802d012a0e9c1d591f1019124963ba85970e261e243948383051a0a242718ea908b6115c1d383ab02be249400c91f4a3ff219c8fdc9190f29249609f802d00be378449251f5819202548f8c2d3008603928f7c3ff049a18328f2c66707e210ea018c03123b31e942e94e118e6a384466251959136233a74fc72f0e6631020dcc6b12015015618a9200806309cc22181b90062015474f8ab30f461e7c7c3909723271cd491a50979af23d061af8ca89d3f110c1398c1b152230dc62c838f0e661e8c6f9d23518b5015622d8273088601546f989c9131624d439a83930f46273691a89cc9be70a340de802d13af0ffc248405588ae015414681bd08b609cc22187a31712275c6f94e159e561f8c74f8d6a93af1cd449a839313ad015613984431316315462c8f410bb619ec467887d06261e8c3cf82d318b6317411c909680631dd40188e1500a946161f8860c80ab110c13981971e5e2acc02a87351c22336a559c38b07262aca7f1c35f19453e1e6bb8f3986be329a02ac7351e56384466c40318eea09cc22187890e5a1ce40188c371a422b247f18d2480630a341bf81bd0372116c238829f092200c41f9802c8063065c00c805500be018c4c589351e723e1c0898030a2f30e2c1c98ab8a2db2a641c78c2086ef1df43f1885110ce0dda492c18b124937f66fe9154a2373a5c2fc49d79e561f8c74f89d6a19f23d43b250c99d1a13e285dc35f208f0d8c4f949df831e10c40c5499593be0d7c4ca5037987230f4812c7311e553f8e1c98f2a9f5b0d7c5534f9b862a0eba7ccc35f19193e1e07a813e9f0b0d7c5544f4595a20d7c5504df3805a365e1f98490806337dc6f98de91bc6365c24c80d104020b9401841b988ae02440dc4f2f983631545488f2f18b13d0614481bb01913ce64c589351d7226a2556c38b07262ab279acc391516305c61e8f2f8e62176c1c78e629e5b1ad46334f2b8bb6398a75cc7330726044c86742b985ee1b4a0dcc2b91d7200840dc8ee707593b4e7258a9886ef19ec38385db06ee307275cc2b9201a0eb2722cc1d071e) (q (ReplayFast.packedGroup 6 0xe4c81289751ce234ac3558f3483b32e941ca9036819f25cc4d68235207609cc68b84430e661e8c067892503b229bc5798a9714fe2b145738391047a0f743f687e3203621c442c864b0ef237a629d87ca94df1e8c4928a6f1bd21ccc6f68dfb204a233c1c8887d14e637de8e88ef89bdb29ec1c88e631ce225d42eb86ab1c3a2b926f4cac715d63a5c5414de390fa3be2537c733151229bc54983dd1bf6233c469887d10de3be424182ad24d507663d18925019e1ccc4b989ad046a40ec1398d1703b22a5c53f8ac515ce0e4411e83dd0efa406c416864b055e0bfc37d4925836e455c389859683b309cc221892503b12dce1af8a70924b1ccc8ab87130e1a1c442cb81b7124a40946fd8391119e483443e914d0c96193c3228a7c924b29ec1c889751ce22dcc57241d984e6455c389870d0e22165c0db8a93124a192c32786451529033e4b989ad046a26cc19f82730eee072409f80cf03b2378c1c987330eee3a6c9334c7f97ae31fc11e8d8d863e36326f1c2730886044c1c987a30e663cac3bb8e9b22ae2ffc68580851b710766221926d0e66345c22181d91d363bd20ecce711cc63cac35585d71c4a387463140cf8f4640ec1398d170886438c0898733067e40ec68b839306ce455c3898ded1bc637dc6dc85970efa01742518079032e0dfc3fc81d91bd20d7c0fa80cf05ca372a871d0e324db2ebc1ca8c60a1c72bd41ca87331ce2398c79586ab0bae389460b8643188a192c29e90e2a4d739c47318f2b0d56175c5498e25036e192438d85969d2f176c1ee8dfb047a3a5c2fd5267980634446bd9261847a02149174c618e6631824d6c027005226b2630cbaf18c230b41ee925f810a49663f6886f090508d64d982350056490e1ea83c923f70944306423588d2407411a822723eb199c3045195a2f22b248c9c5a919d545e62d285a7158145b6024809aa2b72b442d48cf2a2ab33c42d48acea1af435c1a051438c9e455283ec1971d7141c632586f0a09f17dc7ef90e0a03321c427c4fdb9df2450c2414f358cc2190a615cc2918563cbe35a8c649e5b178432c86089da712b437b4e83a262181a574c4e3037a165a56ac53b0a7a2ba456a4e45958e38b61af8a9e95d3136c5744e298d6a402c1cb83ae9c4b31844ba8c5e9c3b197c9214e158f36384633590029c0f1e842e64d359a6a192c871492595122a4c1ee89249bff1ccc7958e711cc61fac62286ab0d6a1c0447a853d18be49643b24df38ab214ba69ace711cc63cac35585d70bba317c697c7590c7d345e1e784a908d131ae21b8045087d0b2625686d6850f00c463587770f460c5416682cf050e0b24237871500520e1c662c381040a0702635c03118d6116c22b8999037a06ec662805f00ca4792662c30f198a09141664c6b806231aa66fc5db19b740642fc4cc5861e00b404a82ce98d7115c3bb8e2d062a0c0c3898715059a0b3c2cb8381012a06ec1d280c90046095a632c5db22b5313e1e98103203a11ba610c6670de130763aa8648983302ec2374c178eb2192255ccfcd09fa13fc1e4811f00592ade7969070956b31ac636925f18c92ace1af8a58955f0d7c59c4aad86be2cda54cc5ad0b092a3e3a585ad227d2a1e2d68fd4909f0ff47144327919e21f48a642c18e5e1cc46314289851203d4741428987de41ac2818565026d00c601882c1012e0a24193884f038e079a427c02700520a74063846e864f030c0628e1485130b040188289109e09cc8ec8b6123b2110c5bc83271c962e2a427d1d917110cd6012833490431cdc3ce87888fbf1374016477989f213cc19e84e88dff1bfc02a4327812e110c469887b064d1bfe256846f0792470a1b5c77706d31ce47164335818211ba193cdf5032e079a160c031205609cc221833510420c9c16086ff06d22ab41c9838b15620dac2eb85dd0bb62adc55a86490e721c5c2228ab286d713241c583930ef219ec46788d310f616142d68ab3155e1e947ed8cc5157a1d0444d831f15390da637f832704e6110c4278a9922da0dac39c87df15162a1c76986af11a62a4443d84451bea0da46ff47df84e6110c1c78c171c96075460d853b1ccd0dae42786ff0ef20c9c13984431e6a391426485db0cf6234c433887b1bea2a3c543836906d61f7c35787411bfe3a6c70e4a8f8886213c13986ff1c8a176c33d81d50a76399c797484f98320e3c54746ffa2f23892160c031066a40ac139844305821cd454c8ab918421bfc60e884f246a29aa427c735246a192c3348b4b033e381c425884d109e23dc433887b1bea162c69d84c5099e43844988d170a7634d4574c7590a5d1bfe39a8f2b246a34bc57486ff19bd3086139844323262e0255cc335058209cc6108c4f15721cd483e83991551313e1398443189d33162a98c678eae14ba627cc4f033e381c427887b1bea3842627c735198a132408987e1112213d429d8e6719b530860188b7e983f17743a4919495330c9c02a46ff833e37d48278e068dfb13dc1bbc87111790c9e25682f71c290b0619a803104e6110c1938c17186a2a2c61e819f05821bf437f867b114e162a160c7e51cc62284160432780620cd41bb8c670e722084815827308861ccc54c832723ea37cc61083f10bc21834113829d05ee192438b8444864f1ccc54c8739183e313c62c819f064e11127f4cfe91be9319e3338c1d983a) (ReplayFast.packedGroup 6 0x2ff4600499392e6033c4b581130726169c399845708861e8c4c98c650fc21f8c35590431122219c1af898d07b62f065fe8bc09327191c389859703760d7c4c98c3da0820ed24b5cb210f46317c2d387330eee110c4b58279175b30f4632496b8bb6169c22b8777088631a41ca878912d61c4c2cb81bb2082211433a8867123238a45d6866102e921163558bfd108931a6399844318c731943f086ab11ee2ff4631853b0b9a1f3a631d143163d317e22185a70e662eac60783950e9a191c38a87eb0fc6245443383db18be2ff4355867918c33b343ca4c3d8d562ff435590590d6a31a2615c759083614ba5fec6610de11f3e35a8c568cbf02145fe41d98ad21f3a067c0cf134a30ac0ec865f15161ddc74d8f4498570764067865f23261e842d48c2515da492c679465f934a16942d38a89134a45e43d085a70b4a197c9258ac68cbf169c2d28e2c83b3033c4d281d914be07644b9865f187a30ac23f8469095a2b2c92a4c2b92e6076432f8be119e2021461e8d2d047a1cd41c8877d105a0ad417f8f991a721e6c33586fa94eb14ec32584368cbf076468b89730886197c23f8469095a21fc5658a750e6a0e4c3f1886707b6322c1af8d3694eb2e9461d8e9f072a2bfa32fc1d912e6197a421c87d0bf2192c045465f8886210c53a873507261f8c43383db0cbe1e8c6158c39847a319466f86ab20e130ae3d18d3115ab4144695465f88862f745f18bdf18ca1e6c32f86ab0de129d65d28c3918820e543988c650f361aac35a8a751875210e397884307261df44168ac315da021456a8c2986be3222576c35f18e92b5611e8c6519be26b615a86ab13592b0e1af8bb8935b192c17f86f490871cbc5d28c39072a319435586b518761984111c7a30de1076606789a51a2e25cc0ec8a5704462b1453f884315ce11fc23484ad15963e145794843872208f43dbc3dd10862bcc39987ed0fc221c443e85fb0e0a17642798aed0a761eda421c7330fda1f8480d887110fa193c2fd8aed0e0a2b54279422386d625cc06789a503b2295c22189ad14ae1ccc2218c2107221f8c43387a304460a9c57583db11622b92111c73307221f8443e8ac310862a7c2ed823d09d20c7c1114c218eee3a5454149ad934a26b41c88e2d054e3eb24d6c9a516e50a9e1ee87330fda1f84795886f10fa120c1538ef883b325cc0ec847f08d20d3625687a3184107664b981d9069a110c614811307261ccc68b844317ae26b40428bfd1af61e6c3f6886f10e2120c1ec866b084210dc6a6853b098e13d25fec73307ba49625f3c3d322d52f5e3998bd717fa300c1ee87ed10e213e427b853b098a131c6338be69853044c1c9873310f226b404287ed10de0d7c24183dd195926b663f8d0890f30d7c5e1434d88862ebc1ca836b18c107660678d1712e607641a6847f08d212b4565887f07261ccc221887918521f8c43389ad18030f6c6004c299a1e2bfe3f1886707b52b2e3cd86650de121e6256887f07261ccc43c87e310ce0d7c4d6844307b631f243fc6591e5a190c47186f490f312b41c9873308861f8c433835f07b61e8c378865917810d360ec80cf12e60d323bcc1130726120c43c887f11221fe427b8e21098a065c2cb434d8ef20d341c981130f4626b4421c7330fc6219c3f688710efa210c22183db157e08f466f83410c961c2418f84f50a76400c6404abf9a164144683434d87261e8c39987e310ce110c55f834d17fe0f6c8288bfa869b1ccc1a64abf8fc6219c2218bd317b231941ed86ab17aa29d632f86f08ef31ccc1c9877d1086044c1af87ed10e2110c3bc898d18f626b64cc808520f92636399823d19be0d04384876309e91de6399839306be1e8c5df8bb7069b0f741a641d986d6076223fc02b003e490a1edc5dd0d6a19d213bc73307b6176c11f83dd069a0e5477a8ba10e9a09dc35586b51c3a2eb21edcc631756303c1ca90830e9a1fac62f891521ca38721a6c5db0fc2319443e86ab20e217da0ecc1d912e61ddc13c873308861fb44378e9518c630c45d983dd010a120a13cce951de9076e62a823f04f2076a11ac64b21ca1bc20edc733046a3caa0ecc0cf1a2e25cc1b3844303b21e8c8ab89990e2a065c1c0839703b61c44386823f046a09e61ca8af484ef42943ca423f8e662e8c1ca8c2b18ca1aac87641db80fa1ccc6148bab131a1d041ca827704f2021489f877d0fda1fac3fc886f122a076c0ee848309021e540fa80db022204241ed849b15fd08d61ee87330fda1f84632886f10fa0b8c2418ef9010a020c10e823f1dbd07663d1915715ea1c4c3868711072a1ccc6ff834d1a69033e4b9844304e626b411a80cf03b237b43bc833f08fe2b3a19fc33f23e111fe3bd8a75157e2b2c11e8dfb119e235443e882d1ff611fc1594ded8ef607242d4919322aa2f3c6128ced0bb637ec11e88cf11aa21f441685f9055e192c17f89a083b3033c71285a50b4e07646f64e258e6e1e6c8ab4ded8eee2b1c68281b70f4229be7f7859683b325cc19f80cf0b4a169c0ec875d0f46249472241d9a3e22a22067c973135a08d419f80cf03b21de453791f1159d29be13984430f46249453a8acb072240923bcc973067e47c454541d9819e25cc4d6823504e6076439a839314de1cd481d82731a2e110c3bc41d9888625cc13989ad046a033c0ec4a6f97c233c49308d2c8ef3)))) (q (q (ReplayFast.packedGroup 6 0x33e00481d5019e11fc1a6846e819f075406785a70e6609e40898393125235a45fa823d0fc2410c1a0831f194d09e64948c5883ab00240e485a7050e07520edc2730561033e06785a70392076c143892904f20dac3d183930b4e1ccc22182c918721ddc74d8d6c85930e4c2d3873308862fc463286ab08860e4c2d387330fca215c3d18c0084f324a41b583930226169c399844304f21f84821889106be263465142798f460e4c2d3873317e2319435586b506be2f0213bc23d19bd076e0e4800908d611b406380c5005600a40e081db052e0e1c38a864683b700240eac46b095a0152067c5a7039200243bb81d503b60a1c06782790f461ccc2218bac819f1ddc00481d503b6169c0e4828704f2033a11fcc210591076e2d381c92056110c235846d018e0314256802b00520f540e087a300aa411423f8297072e47f438e827683ab169c0e4800908861e8c0ed8287047e176c240839503aa211433a41d5872a2e9c2d381d50a7617345d444818e66318a158c197063a0e1a11fc5a7039200240ed8287019e0e541b58baa819f00242d3873308861f843f2889111420dac06741db8f46169c0e4902b06ce110c235846d018e0314256802b00520f543788055052e0704325847f070e1c740ed85cf163a14ec2ed823f07ba413a067c5a703923134264858518aa16b43d08c450b9a14ec2aa89e909e9002600480cf0d3e1a743508785195a12041588cf122aa2b3c5f080851a5a08f41c887350fc6112c8bb82b48563033c350869f195a00241588a5e8757112c43382b50cea0bfc35586f48563133424083930e6a033c34f80090d3a1e142218779075608f432f823d07261a7c6798c750f66464c158835d14651ece2ed87350fc2319442186b50eaa33ba1d5c3930e6a1a7c34e86a10f0a110c5e78be30b5241441d5477987261cd46768d310b521f9442b83db15a913362408009019e0e4c39a869f0d3a110c61484cd047a2bb432fc5a9010a1f8c6328cdf089626b232bc8cf10fa3af2266c6a1158512060048b1488f7038c4df41df84e637ea041c31f19010026067869f1a2e1a743508443195a00240418ae7152e29fc562823d072216943db40838d3e1a7435087850b4e1ccc04181df02260e4c23d823d09021f8c3f687e110b221c482183410e0e1c242fc84f50c9614ec3b190031a2112061c985a70cbd11ee1c981130b4e21e45eb41df8b4e49b2041c9291ad100262218c8900120e4404185a5054e077a158c7851d69077e067869d0d421a7c65681df01061694644800907221ccc3c284430fc6219c1ed8ae51f5a414457541df8106322400480cf0d421a7c656882308f6021408985a507221ccc57484430fc61fb475c844b10c61fdc0cb848103be165c4cc81ef01b60f4c139903b136611a44ba82b1056604fc24991e71e21020e06786a10d3e32b4041869f14b9020e6448009019e1a7c34e8785010608f408985a707221ccc3f687e119be21c4821864b131a0d0438484f50a76400c2e88d048107169c1c8873308861f8c43383db157e0d7c63d40099912033c350869f195a133400480cf0d421e140419051150508ee80c88bc8107033c3508b7280131ecc4bf83dd0b4a033c350869f195a3224266861108f61b641b3844302260e4c3bc808307ba16942ed873318ca1f8c79587ed04761ae442c8871001246742fb84f9103a216c32b423b87ba16943998c650fc63cac3f682e310b221c411d497f819e1a8434f8cad191213343c28bb706be41445ec47b3819e1a8434f8cad1912133434e8785177e0d7c8288bfe899b1a7423d86a108862f4c53984cd14fa0f6c467887d1bed13361ee85a50d420d9c221811307261de404183dd0b4a1ccc63287e31e561fb435c86b510b221c44bf823b9df213dc11d8edf099613343d94a738e661a7c3508bd514e61ad42d3839318c92f4e399869f0d3a1a845e98a7b17f616941c98afe9913033c34e84431a0e2c7464485a507ba0a9c1568dfb05520a947ed42ad87ba169446788d310fa21bc77c82ad0905341e5ef80ce995b0cfc4d24c898d3e2c4a63fc5a50fc531f62d282a697bf1a8457a4bdd8c1e18241ff8e30819f24a471280ce87572f747978bde819f033c1d58d29124b0d7c64343ab986e033e4b980cf07562ba44924c21a34e1bea4cad1bb0df5264e0db85970e4a1ca4457860d090a079a492c77707e2199c49286070c1e06dc4b5c727115d24961f886670922181c8b9872723ca019439c83f10cce1244303860f0e4a1c640248dae875725ac06789730eee26541d587a10b9a249463e8c7f18420e4411e8c890f42110c2ed8993116a22fc42b882d0cea1aac37886f705fe0ad4040923099171ccc8434c5f8e66317c3f643ab932a25ac1d54c899d2a2bca1d5c3ab1c4a2b8a63fc7771d2a2a6a63ec3ab1c4a2baa634c53b0ed12656494899512d60eac537c35f154926564b589290eee1e8c54881b714dd264e2ed8ffb0bf20f6432584910de21bec04086ab05fe19d472f82b492d7033c22b897312d6264c08983930b4e1ccc4ca8c6918fa1e8c11e924b1b1a32da63ec7771d2a300a634c7771d2a35ea4cac7a30c8e1c4c2cb81bb0eba265461e4c5f90e248b24c9c973019e25ac1c985a70e66110c4c98c6918ca1f8c35588670f46317a634c7a324962e5262fcc01047a41c466f4c01a0b2) (q (ReplayFast.packedGroup 6 0xe4456486571a8e2b3c1d585a315bd2b3e5648503024e1fda564caad1aee1c6c88e87f6952f0f24236491389a6195a445c88b11491ede2d086571a8e0eae26787ed0b5a244a1b5c3fb0a061a8c19a87270bce0f54513846f01ea031456481c0851324a4144808316410a260048acf08da0f2400f846b017640ac041828906d635da144c0831e710026004873b0756002404182890f6e31643fbcca706ba29223dbc5671c290a2600484d50b2e065c91c80830e76110c14486470d421a7457f8a97185a1edc5d782c1072a1fda57fc73b0c8e1a8491c8aff14ff0e4c1c88a7e95ff1cd426a85970e76191c35081972472110c497cd0115be24bc5fa4a75872208f453a40838012020c3cd85631c212bb626a91528caf153463340839252195c0418c5c957f357c2d08d048107020c567846b095a22f455f4aeb8e0e0d0255fc083159e195c0048abf08da11ac05d83d30792140c093801f2056110c6c8839715ce19843d6843a957f020c567865715d611b4014846b018a070456a802b07aa12b481584430f662afa575c39315d30e445414abf8e6a2afa573c9b31ae52b962d68d4a95ab357c2d18ae2908b309c2d08c4a8caf020c567846d07920f4c00f802b08d612b432b833520560024221805512522b5455c85030a76049c5728845163e198437a87d50c852b961548c0e95ab11ac063846d005612b445e83d5005203148158443038241143d983971366315a567cac500111ece513871d0c921ecc81d82f907092b2e04983fd09212b26427802d079212440f08502944f0e1c81883828caf020c0048929158a11b41e483d30cae140c09390ba94330d8c5134657958a015423584ad117a11b401580c7052e0f5401480c52056110c0e083870e3a1ecc50c865694f70e4c1c88a7a8caf110c527865714f30d7c59a4a4f86be2cca50cca19149e29e2562c73b15571a7c3234a918e3a0e0a537cfdf0ec9293e2d1834c90c716b46a1408380121cec22184d52472165c0cb86470d421a7434f886301060b0454d8c3117663bd4497c5a90fed020e431800909aa1cec323869f0d3a1a8491c873501062a0c5758391047a176c4978a730fc217ec18f8aaa925f1cec1d5c92f0c8d020e43180090e76191c3508b0d0012218c39d86470d3e293c53783930e6a110c11e83ab0bb61cd426a87e1010617ea53ac7e10bf7410c43e834114ea17ea527ca6f07261cd426a873b0c8e1a7c34e86a108862ffc6858085195e0d74527856509fa1f8c1ec8e8894df1cec323869f247224bc5394863801248e45628a57158a218c004873b17be191a431c443001213542cb81970e76191c34f8a6f0e5e0e543f1877d10c61fe4589839515212b160048ac524722aca32bc72f0d6a195c19c8c64958b29bc00483930e5e1cec323869f0d3a1a8426a8597032e110c3f1877d10c61fe41af8ac516520eac57b4ac5977e2a4463d43ab87261f8c2ed8277010a08f432583aa94df002439d86470d3e48e4537892f0f6d29be004873b0c8e24bc53749e786c6279a537cac5001248e45374a7994f22b7411e8656958b002439d86470d3e24bc2d48ac386be31e232bc64f0cae0f6a55fcaff1ae50a2600484d524720a242cb46598d3a178432c860694fb1d6439547f78fda02143fb886f14f90a2634f83ef0512140c02384909523021453ec48303ba29d61ec81070a0529ce57185a91a0928ce1ed8d72943333f42d48ada93d30d3c4dfc8cf112a188a3dbcc270b522a4223fd24f20c500c634e847e8013002434f9253006100260188009205611ac3db846c93671ad41ed90a3201526b634e8aca92eb19ac75649318e721a7432340558d3a11ac23684ad00aa11fa018c031126224a44ba8d2893330a5c4bfc3a7070125d64948031124924c60188929186d22f6350805490f3346c2d18ac8908b0f6c3278dfc90470f6c85186fe903b43c445e42b18b4e0ac2018c92900610aa61b08a1880630024018869f08da11ac81582a90f6f007c1e480bb06d719ac91942a9801200c434f81d508da0f2434e86a120560aa46ad84c918b22fd46808d69072208f41ee901b14ea322a154c443001200c435088230d3a1a7c23683c9003e00ac12c82a903aa0dac3db8bf907220a9c68247b78bb6075439987410f6e13242408391054e3f9c18f8c788f6f0b241c88c7d06be31da3d9c2690c910dae7f18d6c85532c740ea8ba9184e0f7415382ad1bf60a941548f3680633894494836b001200c43bc902b08861e8c6ad8b211aee1324399836317ea29248ab83910e261c343f6887b0b0a16b46f98d468f170f7480d47798b3e356a158c59f15ad076e26487330bba1ad43a483db03b6233c48a889b05621e521b5ce2506d513363d0915686d724a41b541db8bba132439988a3119a23a46fa81db12610cde3f68fe710e20cdc27a436b86d6133237fc6b50e921e4a32fc4c9191513363998009088600c458d84cd1ada176c6af859f0992197c2c28bf9072231943f28cab0f160c7c3d7465f8bb621ec3f68391178e0c7c3a6870a899b1ccc3a08fe30bb60d342cf84c909020e447f3831f166112061af8bbc869b0d7c64d42c986be2eea143c3dd1cfd09de1c88276819f0e4463e4031819e00243d183151da611ac018859f0dfe2b5a018c287006244ca158c397063a0e0213cc59f189507562cf85a519f1) (ReplayFast.packedGroup 6 0xe940d787390d46191c272860d04a241d40118491011e032457f83d3083e305a1e9c37f036e1a8c1a68489088625ec5ff8443072e26941e94bff986e315c62581db18b12f8639385e7144d264e2cf8d5e82e7357c2648d2882cf05cc0b344e589ca06dc4c98a7f0d46171c1f88bbf88ae12224c9c6a3132602a2004c009159312ac2e344e587e2139255cc59f209926465ea8380931730045ec44e58d462ae42c68991069a1d6c4c584e493231a8c1a6858d15721d6c27289d106be264255cc02b003e17948fd44e58d4612442728093177e2f62272c7250e52139430681b3115d0d361fa834c956f262c5ec47678bba1ab433b436b8e8e1d14605434d869a135491c81b709fa166c53f84ab0a96171a1a6c34d065204cc1a3434d869a0dac55c877715921edc35183ab0ece2adc8a9436b975e0daa422c5c523ad0dae1a68be106d62ffc09987b79896310c6138c59108a316c22487b6980302fc14b4bff8a061ca40f28197068e0d345f08503098a0dac6258c43184e316462d8bff089216b448d4bff9896309c7eb8c5897f70bfc1d64ab581c20c6a1b5cbe107562ad455b858d026604c4351848909220dac0f0875b1cb241b41284ab78d461c943948e59115e07842484ab58d460d3428285030a761c9439484d709b2163472c8607115e1244325809309120cd46278ff3044e0e041cb8ab5156e31725f8cedb03152f861a6869d0cce181c39285e70bca140c08f81310266262c0164bdf97aa0e0a5eccbd5005a2f5e0d98a2697ab0cbc198802c97a707ac06f818c979f0bac14b4bc1993615d463c87e511423f5a1a6c34d09aa48e40db859b095629fc2e38bc1245128461b08a10978f0d8c5154bc187f60f242344a2586be28925dfc7390eee0cbc2f3872a975f134c9144bad8bba1ad4767900a96e7049c2b2850495931a7474a434d869a2de2524c3650f291c261ae8a44869b0fd45648acf12620d3442e87090ef60e445fb8bf917a22ae42248a488e131cd438486af16e61f8c3f288671fa622842ad8d05157233d42d6922a8ab71abc2248fe10ab619d413983970e0a0e140cb8fd696e71abc39a85a1157e2ae467a85ad0e96133c3c9891718f20c7c44d85dd248e33fa384cd031af211242d08ab90fca3524450870892d7181c4b5860e95ff163436647678a0a140c3b38ea295cf0e442404adf8f0a0ec22bbc6af11ea23cc4668fd31c9615dc8e34acf86be2cc2564c9311aea356c79c8d7707ea2fd41c887351572351c2d6874b099e1e7c65383ab063e34042d087e5227e3f9c7e988a1072e175c92287930b0e35bc35581970cb61d54320903b07092ae6269854d09f92a661fa8658869b0d34255897b0b8a29fe061820d20890d36199834c8b1b1a8c93243ab8e721a8c8ab434da47240ac1d5828908860d345de8beb17ee16341af8bf9122629265f287b7899e16b448d85848b1b2fac3bb85a117a21a8c1af8e9b17f10d361449239075640ac39a844307220d343f187e510ce3f4c45087b71226491c1ed858d248235646a2874d0b5a1e4a3dbc7350fca22847e987e310ce110c3db858c925f0d7452647b786be2e322c6cca90f6e326a1a6d239066a1ddc1a68e9b0d4611b4015801f0ac62ae22bacc9b0b4231e21a6c289247224bc2c6834d202e134c1d5923920561cd422185a1149211ac2368abf18f203140148741063e055c2ba85390eb233fa524d01709a61ce439a877708861a8c1fd836b109e1834524831f0e9a0d7c2ba8d730eb208ac1284a49995628961b18a248b1b48e42c6834d869a357a2c6c3ab051248e449784430b4229241cb8a7f08d633d406384cf0b5a411448d81970b1929fe1d58289247224bc22186a314fe0dac72c835f1a962b94267891b0b1a065c56589068aeb44d42ee8823119e15d444d4a7f8d46110c64a85ad104649946524a498b4229245618abe94931a8c93289a593662b9c1af8ca4925f1ddc6ae85a11a061a8c74d909686d71c941b547b78d5e392c2ad867504e60e5c3828385032e162a384c4cf1531195e357874b0f29156e35786750e021e521d5c3ab0512156c32b8b6714fe1cd46ba8bf515be35a479c85a7022608f46bb87e1208621f4448834112921c1c3848d6f0bf213d4325892e8ef3041c0f245578cc6447a1d5c2890ab6195c6928d7517ea35a41c8823d1e7235dc1d58d010b4a0f7480d864b0c9a447c6b743ab97ea08f41c88d750e6a110c3db8d5b0ef20eac3f08d4710fa155c4a48d6f0f9b198c3e647b79aea06dc80087b70b2e351c6b787290e961ac44a48383116a0e5c87c492f8a761f323dbc755036e269422b859720760ae43928d968ab71edc53f855b07b2195c39a8443125e34945fa8adf1a0245e492f492f87e2156a3dbc55b07920fc4656846c8ab7156c53f86570e6a349456f85a702261f8444887b71a2e3ce46bb8669086e14ec2ab84f5098e351a3dbc7770d463ce474d8d768ab70f4c19fc9a5067e1a8c4c943d38cae40ac39a84431a4a356c5fa877909920e441d587e10fca351c44888a11bea065c1e98f391aee1d5c297853b0ab613d40878a4887a71c9439483d3115e11b4351860c8caf195c91c84d50b2e3ce453f819709aa1cd42218d7722a624ba32bc44320562ab432b846d07a61cd46ad8bf51aee34041c887b68caf0fbc556902b0e6a110c6ad8bf51aee))) (q (ReplayFast.packedGroup 6 0x6dc4c5872907060e9c3bb8009135a02a45d685c698530c7c3a9889a97c30c7c5f047f782ae1fdc81f80c9074a0e145facccb075d1fde3ab8d1708d214d400f854d0fed2fce76d815b004e0cc45134be1a11e31322b3d11d0e36159a5edc3b50c96448a5d6c0bb228d2ae64d490a30f312a4622482a6942f041c11c8348855708e481442a38bb61b9415182ab223626a24e4ceef1351271e04083d91377110c2454567824e159c27f49b5a3fe26a24d6c69f1d2926a62ed8676933f1ddc8348a26931706dc71b859b14fe2b224bdc123012607a2243c48703cd25ae3f185db215d23c60db8a9091170fbc5b948239116144a3dbc8a70ce91dae03288f08cb7378c3f0455b84721ec20efc44907ba47a455c8893032e219c0ef838689cb1cc466f43d3981a310c50b81470b5a3df21a6c1e503ce011c09e433f85f645d219ac0bb0b8d009601281b7066a0f4c4b58335004a0d3419f83d3036e2f8439c877709ca1d5c82a84db0b7a1cac2cd8331104513963cf81b714fe171c255859b0e3619a43b54335804a06dc57341db8b3e13241a4860d020e49420b9c0ff02b501561cb82731c11009602a875d02e600941f886a3066a0094351926500aa1d740b98329069a3acc2728d5b1a3635746ac8a4503b619442a18e0289cb2e241a68b610b3e13241948eb30cb6076e4678917175a2e1a012c0550eba05cc1948a49069a07542ad86670d3a13944bd8023004a26a44cf89bb1392065c4c584c90892275c0ed88a5138e241c2f091db1369156e5bc8b89069a2d8402a834d03aa1d740b9832909923acc5c5855b0cb7241c2a189fe8ab7229446789170ab62d4a210c3291d6501565c48b7900aa2e343cf83aa80ab2e3432d866917e6309c224879f1d8610846068a1718861edc2e085ad028e01545ed89ac97e70d345b0866917e6254c2724bf389920ca4334834d03aa1e7c3b583470f961cfc3aa81070a7649041d884f5072e43e44464bdb9db63df219ac66709120cd4272c3291492139434e8c29187218240d991a4920f22444834bd987b21222483c90709e92b9e1948a91915e1ec2524c12f049e0d22483c107068d208e234801f0fef04f40f2465b8666196a3bcc77909e91bfe1fc860a8cb70f4c3fb89ad0f3e0eac39a834d14922b9c32d839117a22f6c5fb8bbd063e1d344838beb067e16ac62689170dfe1774411889b088631a2483c79f0e6a11245ec86ffa2162fca32dc34d07a61fdc3cf83ab135a292457387350dfe1fac3f687e5122a21ec42b89070d5e196c2ad8a91067e16ac6314a918e6a1fac48a8c9b0e9a1e5404583971521196e1a683d30fee1e7c1d589ad14922b9c48386af0e6a1bfc3f5891519d631e43a68c4d0f2a16ac1cb833f070a33e4139865b0b0248d2483c73507a61e7c1d586ff0fca215c3f58915069a1fdc4d68a4915ce442c48346ff869a0f4c3fb879f075626b45248ae703aa0cfc2d5910b03aa1cd45fa85a51a46321c3a485dd0dfe208c18f8915088623a4634c4c50b352fd667f88230116110c38d859a95cf1cd45fa8d7518ce0e443f5891501161c743aa83831ade0e5c0dc490795ce35c4483833e98cf34942d28d0098c71e4c3cc8701072e318a5e0c5a51a052b9e6ae8d031ae211241ed4a498cd20f4a4d6c69d0f3619944bd871d0ed525ae33486a307e225aa3fbc73507a60d340cb81b70f3e0eac0ea87f715ce26b41c88bd117d62ef4224831f17b2491c5f949ad8f3e065c39a87eb122a196c64d874d135a35743578a48935b1e7c52486ab1359196e39a87ed10f61f84448879f09923f5c5e08587063e16b48888cf519fe1d5c85a865b18d2319a573c1d50e6a2f6c1c887eb0fda1f9448a887b10ae2b9a3fbc79f0e6a34946ad8bf509920e443f6887b0b0e16b46a390b50fed319e2648fd709ea043c51a4ae79a3633ac7eb855b099e349c68a879b0cca1082492c3f109110f4e58d83d3069a05cc633833f0b5624945734c4d8d5e1d343c94ae78e6a34a46828bf91aee35e465585a507221d343578ac38fd624543c9492595ce05cc1e98c67124a3d0439a833f0b56313479c4925924a0f4c2d28ac2924b0d344924c67836e319a63dc4ab08d1319e5f0869d0cce30e44bd83f907ce1ca41978331203a11a42cd433f836e0cfc2cc4c63870a09cc33b4c4f8bc22ffa0b9c173163530b60838c2c989b1abc3f28fd3238d30e634e8e7a9853199c34e897b12d60cbc198913082e70f4c56781731705307e697892b85f609a20b9c17307222fe232fc41b087d05ce60f865f1aee14ec2648735069a07543f288570fda21ec682817308923fb40cb8a330b5624ac572465f983e0d340ea87350fda197c1ec87e510ae3f4c43d8c291aed30b60cb81e498533414224855b146619646bc4c1f869a34a260bc35f165d2f3e1138bce980317843054bff883634ba5ecc4c903b609cc60f492b97c2197420d87590c8a14bc81d892a95ff1a7479649a58d3a183a0eac1d5134905ce68281731abe3f5c6bb49d789923f5a4d2cceb0b42346a4bdcbe1115e1822483c5ab0dfd13962f385e517b10f4e1e98be10d460fc43068907012601340f4441f8e9a1e521e9c3d30d46024c4eb43d389ca107c1e983f10d4618348d58251065e0e021e9c3f107a521161af8b2a87a713941e9841f836606bc0db85e70bca40744228bd887a7) (q (ReplayFast.packedGroup 6 0x115c2da80a8890b12142cf85a119e5121668f85a519f5120626484cf1a3110761af8c5486fb16b45474025914e3f5a004c00900490aa6113905e84f32ccc13bc35f1639033e0678a19181d033e1af82a8801300246528329019e3e1c62c40cf994a0cc4197831d0e52033c13b853b09fe13f4083813107b209e442089791d6109e60678ca50e5209dc29d84ff026213f4194832f07ca2ada13bc27704f2033c652831d0e520df424085db047a10741af85750e822b14384865319510df613b8279019e329418e8729036e38dc4c5859b0b7a12142408107105509e60048ca50652317439480cf17f20c742ed8cab13a20cc4197841d04f22afc427802d07d2140c093892e84f300246528cab0e520c742ed80cf065231745fc874d072208f42fd8917119e27440db8e371316166c2d585bd088612148a48c4d14661aac1be8d78819f09dc0678a3f194a0c7413c8bf306be321c27584ed108109e613b8481147d09de65283291635033e51f8ca5063a09e4067848104ee0d7c643859f1935033e13c8a3f194a1c5439481b71c6e166c2d5844309020d7c64380cf125a31e45558ca884ef176c398823d07220d7c13b87ed0fc61f943f08c870ebe21c442c87af208613a44c64279947e176c65283290e2a0c743988ba9181a30dc3a387cf189609e426482a321ea285c1ee8aab184d1f3e51f8ca5065230343a385db065e1c9c38a8729036e38dc2cd85ab088624b48a48c5b0d56292c3e74841847a0e4486b8ffa905708f41c88341108221647fd83d924511ece3d18c3c883b1cc453a437d8f461c543238331065e1c9c38e8131005a10743d9863f06fa1bb41d944858a0607a4242882a995f1d6439585eb240532b634f83ef09112a3e26787ed151e21ec1cb924d0b0d329651f8acf194a2c6a653c1b70705329651f8eb3192b27fc1b08b3097cb16b45f24ab98ca61d1c55c4c8987d2140a4adc95b0a252fce3988bf2941b28341b08bb894170d8c50542a38d5e0a8a23fc8f511e6228c7e9847f0b0d318e13988cd135130765878bf786c227c25f9c76304ed283e1b08a0e97c3305c58c4bd18a963982523c361148d2ef67598b2f06c227f25d6ceb3174b2cac573c36113f12ae6155870894972aac68b87b2948b1a7c5fe4a43883610da51fc009171928e626e85eb14f908ee1ee823b1df128d63578c4d214619da50bcca906be316a151c653054527262648906938f0ca44578387069209cc08389c885471cc415187eb0fca337c46f88570dca22c615089a8854b2ee41af8ba485470a8c46f88b7119a432c15289a8864f0c9c4d4483b8ca628fa411c64f170d196e398865a8e131d947ef90ca8d731d9447a88b7111e432c50b84f48caf1a7c8ab43d38ea6051c1e9457d847a2c6a2b3c5ad0e110f4e411858686ef0ddc7fd4323903a3be2004c009004b00945c242ada1f22372004c00917110a9e0a188010b61002682b80090bb61cc401285c1064615f432b86b905120ab41e98be5192a310c67a823d0e9a0c7c2d084490fc23f9c15384c50bf634521e9c5db0e621d2c26785ad1fda309c63c831f1fce07542b3835d14690ab61568be50722310a156c5db0e62133c2d6883b184e0ab4224856717e60f4a41dc4cf0ef60e445e88bbd08921c266148d94855b1dec5d48c27186e11241ee8585055a22946fd887d054a3fea35cc79f0e6e1aa48ab46578bb6312c5f58d3d1936271c11e874b175a1c240ea457d864600243cf8737004a0ca482d8ae717e640a41a38197026607548ab83b507621aa437686e7072e22c43e58db50a7615f46448cf503be34522becd3d193633e45228d1b1ab2051c1ee86b51ef50c8e00485db0e621ddc4d6865717ee20ec1918be117510c8e0048777135a195c5fb883b06ce0724191859f0afa32546218d150ace0d74521457d80121ddc4d686570bb62fdc41d836703920c8c2cf85c10e6200943a584cf0b5a15f411e86b90ace2fcc51c8793122e30a45984a398d5e32a46318a4a8d73349c51c8c868afb195c58d43238bb61cc43f28fd3064632546218d490e9a0c7c3578c4d1fce15f463243238fca22847e9874b099e16b45478fe715721e4c2c38323063e1ae48d8483b8bb6312c5f58d3d193608f43a5831f175a20ec68d87098ace1c2241dc5db0e62131c3d788b510763fec2788340975b0c7c39887e11fce2eb42638d1a97ef176c39889c716360e445f0cbe5177a2f845fb4a399852245c62649c798960e445f546578eee26b400485c10f3e0ca482d8ae717e640a41a381970472041c09983b507620bfc30d8397183a1dec32b859f1a2a321c8828a388caf2fac32b89c71ab9307660e8c89192a352468a874d0d5e13243ca8915116e223c86584f50c9637a2644c74b099e16b44ae8796983b34f432b8a451a36245444790c297af009c5eb49c78d5e176c48a88b7104a23347fd82b5138e19d25f0c74b099e16b45f046579a7a195c6ae47f7812607aa004c7370eee06dc00487572002136c4cf85bd0b7e058c194833112a61e7c82a87f6957330346268c5a92f706dc22d897b17a900260db8737004a1e7c57391570012262c35487250e5240fc1c18387144e0e5c1d383a504e640ec01180c908ae02a42d584b3095e30749208ab898fb21f44a44c698f3e1f4a631c14704a63dd25d6c31f0e6230a426285fa8013) (ReplayFast.packedGroup 6 0xd1a497d0d90c1124b634886c3052923ce30487270bca179c1a488f1823a00b2458c32b065a00b2453c6d70de9229617d826a8b870b9c2e148a1a2820d24195802c9133045c0f141ad835a078a449c097091921ee092834a90eb34542d68d1a9083017465e48218a7a2c5a07bc0f701f21caa3c9c74113190e6e10f839a8ef3138c2cb467b874a339a2fdc69b0ee611122c5c00921fe020a2c3c3971d4d120675084808acf381470444eb86ba2822041c009010615747428008890f14d46c1852e89030fbc83584d70baa1e1424490150b9d0c8e139832287a706dc2cd4323888619ea164c23d1619030638e905281070b2404180c1155a2c82164c08301820ca475982a5966e0d8450241df8b5a0f4a041c5db00121e9406087310eee020c394831d0e2a0ca43c481df0cae159c19182a50e820b242cf84c921ea0f745db835f17450a9632b85db0e6212042cf84c9054a13242cf85db0e621d0487a83dd1625120658c8391047a0d7c3bc8c7686470ca443a41df8eee00243d280830e2a1e24194831d0e52176c06087310d52121c24081df0b161d042cf84c90f5e3f9c410888d24ad077e2ed87a50e62161c2cf84c903be0a961c887411fcd077e2cf87a5054617ec609408381820c8c275879303be0a941648af706be020a0efc4eb0bb61cc443a8be10b3e13243a0808307220cda041c1df09d62c4c3a080090f4a1a7c4c585d30106023c42087650c9625048094875965620ee1af8b148f270c8c00487a501821e4c410835f022a282a410c7a5176224bc496479389d6120400487a50b0e167c3c982a318260d8c08a8a2c8f27167c3d2835f054617ee1b081151439161e41d835f10423142240c2a50bf612046478587181112063a3835f187e194c24082a28bf730d468e8587847a194c3a0870889d706dc27588988647002406088f106462eb439e87a50cae2ef40ef8b290e7a1e9432b8eb30aef0d844fb432391e23acc00487770f4a393c06086a90f260c8c2c5859f0aee161c5e245778992167c3a385771421162e4108bec86471e4c00487a50b1620ec2cf84c9054617ec191483b99422086329880d926a144c3cbc397220d162e3c987970b3e13244838323914a40a411c88af068e0c8c0cb81e107b226ec2c547978e8e1e5c32987650e12144c47a86af11611e5e7598a468f273acc5068797101a1e4c64786530e821206870851309021c22406cd1d157232123cbc7930546323a3c9ceb300121e943a3879311e63f4c1d88397125e1e5a3c9c7470eca0d8441d447f8b3e169463b40838d3e13242cf88f508fe223c2d591e901062f6211ac74111ea245411a87648ef3169432d42c985922e9a35cc551148517ee4e48ca08b0f2eec3a084c90aef194c35c45138d5e3bc48704481854215da1e9c4cf20790306004877701821ca418e87150652161c2fd87a10cae1e242408567090a2e745c183d30992176c3988513131a43d2289c3dd0a261c2e2b58e648acf06dc2cd91bf0e1512060048731136234e46798c411922176c38584851a3e11241e98d190902159a385ce370b6e16d43d945fb8182161c38a80090eee17ec35484448bf700241bb83290e2a0c7439480090eee1e943c485fb0ef2121c3858c031aa6359c1c8859f18be0454528470b80121e9439885db131a2e0c240859f0f5e1c2c446887b09ea041c0f281972182174a243c1b7090e166a3bcc3291a3226c469c87791a3e12042d687928ef30ca41988729036e166c4bd834c8bf71e943988c4118da312460a85db098e1d4c3858875022a174c50f85ab2079161e004871d0bf50f4e2a88e64818303041bb800886fb22dc92443778f4a2032191c37723d10306060837d07a6208424283231aa634446b384c707ba16b4279888d1142161c0cb88988647121439885db11261de40ef83dd17de35041918c528ef3121467d8cf7186212042d6874b0ef23202449ceb30a26077c1ee8d41098e13cc449885905563be2289ccfb19ee28dc64085ad0a25208600480c10f4a06dc41043d381820df43988d191a7233cc2ed8899032e06dc2428d1f090216b47eb88a519220f4c6148a411d66310244cc0090f4a2086513838703ce007480883b48647131c11e832286fb00243bb88210d5219ac44e40c1801225e4275837d0d3e24a442085c9018212ac244848d00121e9434f892910821754047842f202521060d78a7e86fb13ac39888411a72300c6a98d6706fa16b41c88c6d1d6629442898cb6908300243d28bd70e62256c240889917d2355468c86af0b3e174c2ea85ab0ad62104624834d0722065c84a48418b3e271c4c6819710811de6614831f114a1c2c2c38871032e1de244cc5ad0e961cc444c87930b3e0df445386af180a0e4463747938e96176c3988d3b18821abc3c989171852324244cc5ad0e963acc44c859f114e1abc52985131971226669d8a4119221abc0a3889892b713ac5c148998e96256c3c945138b3e131c3a9814707a6144c0cb889903ca223c886437d8b3e0df24c6c74b0e9a32624c5c69f091a020c2558de492f320ac004495da2ee1b92458c8cd116124be2d585d2914f16b44278793032e24546318386909f1d2c2d684cf108325743c9482b8f3a15a42ea47cf81761722275c1b707060e941d384ea8bf71e748814575922a1e52275c009036e289c81f80230192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2260688ceb08ee02225bacceb076e0f2420484971da92d8e2ec90b28e5b1ce439b873b0e5a337c6984ad18f0617524a5cad1021e2a6a0d1c53b0e721cdc0d18b7716de194c5b68e6516e9068e325853b0e72252c0d185431dbe3b4c50086530c9e281c5b18a029dbf252c32587390e6e1cf476f81131d8a2c745b1864f163d3b7e325873914ca194c3278a6b16c6299a769c7830baa192c39c8b851da6208a5e9c8231709068e29d894b0c96041c39c87370e7a2c944b3810f022628245368edf1bc62f4c0d1870d0f061e1c38980bb082e404c29741a38e6e259c3c1878718421e0c3c381a30df53b7e39b853b12961cf4592811314da043c504864b1da7041c388870d0e26106c29a852f0c7e19140aa8ede96c71c34388841b0c7e1c4c29784b30a6a082c3c187870d8e3b4c5b14bd38e1a1c4c0aa8bd30a653bb636386f29dbf12cc17d8b6303d6037c21f4bd397a61e0c3c381e5040e404a5b1c0610191252e32587390e221c343c187370e761e1c389894b16c62dac329864f16d22d9420d85350c7e14bc10584b30d8e0324769c6fb01c610fa68ac73b16b9310e39d873d15a6310c0898d149abb03746ae4ecf8e9a0e641c7909a9d6b3a9c89b90ca9d631a6c756c5e90d193a7e148829304a93a5e69b92230de534263568d0922693a2617f8c769cff1cec3c44e7b85f241d4134822f2051398e07b802c9cb3166c722d2050b2938c61cb837295df0e345774e2d8c9238a68338de89c4b0cac8144e218d4a092c8e54e1d8d4a182270dc3fb09f902a622f80a894ff081c53f4e1581aa1b846ac4e138e7648da5f8c03f17e1384602784fc9c070e6419283729bff12cc6e34dfd8dd248526fdc6a30c1d37de07a80f90b2d37ce32686b10e9240e26f6c1d703963ca26f4c2f904d121de25288769bcf1ccc2d387ea9b87370c7d18fb70c3a3f026e1cdc31f42184c7d24dc38c2e18547dc4dbf9b86386c0eb8dbe9b87074c0e58dc2839b073478d4de59bca3c420e6cf5b039a3d526f2cf53039a3d62456cf191e223c6c252821b077222b26f1cb93172a2e7c3268b9a85932e541648b249727378c5c98651171d378e32786531731371e17e86d29b6b05ac0be81811df936be07b8136838708141bf81c29b2f18b41354d958ae607026c6c2e50fa135ce2ae84fe86eb0c941ba41bf840e06fa6b8c20b02b9357e0bb8f4d2345357616e908904f909fe10e82a104fd356e0f887b50291356616b83089aab010c12b82510d4a181a6a9c79d0ba9353611682f304d1294607d8a509a9701048134d49808204f26a3c4a9079e083a6a2cdef0816350e007801511a13496692859b0b2e182c6a0c3c918f532f634b8cbc9a7b117c2cd4d3b81e6056a69bc2fb04dd2fd633d8bf51c1134d63ac841b0c91154e3ce85529a5f22c40168119068d23f6263853d11fa13d2696c7311c1e1c0466d4d2b825a15942804d258e4a165c2cd83d518f5347e2558466989b1abc8e38c4d195534763b986991d350df6357837d2195346e3588ebd129222dc68cc39711be4492687c71d2051342e3cb8ea69a1311cc37149e393c60d3c4a44d0788ca165267ec201073e33f2681c4df0a6925260dc9137129134061c787ea99ff29e458f4cfd81ba12648454c778bb621644338c770bf12576357874107620e5c75389190f76257267bc7751c9d25ae398896a99eb0e0c38a91570d321a9c8224cf380ae43aa678c22504d10f8623983e099df0d4c2034ced892e14346684ceb893a0efc204497781f625da673c1f7029524360ff890c85731a1c15c4cbd8bc61a3265cc7c523bd32a61fa8c38994b018402f8192994316ac4884c818b4e13e263bc9a9047209cc1664c6d8d421e8c18a86f298c71a948ee860c98bf1a6c709446b88d61a7c6f24647841a191c1d449e38e92278a13ec2dd04f903be1a980ee8aa71d5c2a94879812e36f2158c2b110f1316635391ee98ab1a8c72c448f8d32123a5ddc6a517750b0639a82c093b3016486f48d980b24732456c61d11b2461a001c16913b2408445680130006371a629c07b01d9312e0219060987b13340044c358836156421f4c318e621faa614c313061a03222a9c5530ed130361968346980b158427f4995932a1bc2488c91121c1300e4fc83631629012e025804f03c52fce38d871d0209023e047848c97e3037c04e43ed8bca0fb43034bef97e2078a5f6c4c909ed2f662d585d097af16542cd8dc1040e03225dec15503252eee2f382450c112ede0f581e701ea3bb25d8c04f02792b965728d5e975b179c5474ba9805a06cc5ef4ba789ba0f5a5d1d07f1aa52506127894095df09ec1574abf87da135c2814ab98eb248ea55bcd290b4a3412547c69d23e929fe10683828ef306d43bc4a7585d60a62018c03108d1294e17582f10d19294610181589497089c14d4a47840603ec0ab4a3f840a071a51bc0271bcd28ce0f381eb22e2462a516c46d0bca0f243064a1d8296002c3e84a19862a0b4a50bc38b15dd28463a08e0e941b19c41404a0b80c2082407f87df02bd274639483468f9f02dc3e749c98e6a3a7a4e3c2fd0dad26ee28880ec93630e348bd498d88b612224c5c4e3036a262c63d859a931716542cb8469036a40724bdc1b10b2d25067f988b1128125e635a90aa92670f1c458492d8d3a0a6c496893292b703fc3954941823a) (q (ReplayFast.packedGroup 6 0x3ce620586171e493cde78a80dd05ba1b7c3d4830505423c4a799c15f1e11202624d8f268a3f08947878f31045a00742168f250462109c30589891e6615ec78c803d0f5a058410c851f053e090440487f303da3c7c78680db0429147e112822d1e1e10b47928231084e182c4c48f33045e10ac4b88b050f460d242ea851e9e673c4c7878f1505960a845824f31846208b4789823901c63c5416582a1085a109c792860b13122c12797c7911e453cb62848f2b886a3c82794c0d700d93c0e06e86e109813bf621a8f249df71a1c36b4ef7877e0eec78d84271e313bc602d87dd11a21adc00a84549ddf01f48e9427d9dd620cc13e4eeb8c3a1294887916508163b9600a91869dbf037417388769db303640fa83069dab125c78f4ed18b2640aa649cf0d03e23c242948eda921f185489588171052243c33786711e3a3b44815490f99260dee24d8f1e860f1b7430a82d9060e01f403d800d1e263c2c487826106fe0bd414f8817053220a433786bc860f0b6402d88d10eda0c1c10c821f10220a7c78986bd1dae1344337837b144d2b3630a8d9915993b4674885931d8f3c8c760c1f51e193aa678680e503e631cc78b48a99e3e184416c8d9900ce0bfc6dd8db91bf2125c24d84991e363c9c79180651e1a03946398f1711523c241058ea89b3300040068d989d7701fc24a8df89d53106c751c15f22c603f431a4e799e1205c473c4e9f83e207bc78489779e1607ac4bb4e919e1639ae0f78f0c9cd335347894e5784fa1b7c06e8d85892e361441c4e51843e10b48c38f1a9c931b6c78f408d811a07aa71fc04d027115f62a18d208a3f15f45c245178a3e145c3954e398a46149c83348ef81ba23ba71ace2b1e0605bc7b74e2b83063bea70fc52d0e5511f67e58f6688f311f47b484791e3d11f623e84731e39235e06b88d71abd38060158231151e100a5b7c51116dd37ee0f8850d029d37c624b84c09bb3126c54a4dcf80a2100a6dfc047027d36f62398d5f0ce23686441857908a13676027813e9abf11cc8044acd85ce37e254ac0d7098247ac8ef49eb94fe0a22009ccbf11b2004c204410f93d62b340878a949a2b1c9c34291fc98cb0f243484c5d8d2a294c36186f2988f3d346af8ef6988b0fc46fd44f5898e14f427a4c438aba3992601c3f51d46396a5eec3f5175d2dd62ae8e6e84ff037413f47b788921edc2c24ad18e623192546c71d0e4e18fa0e9c1d31e6129be3d18e92839b3ccc0e649c39f3a185c7d749899e1e17d478c4911a21e102a422c6a317b9201e35186068e5b046c0a9854f032116f61fd91dd18a913b616882d31d52332a10bc02909c206fe2cd81bf0b29072e537914c83931abc32987410eca144c74488fa82f705ec146899082f700b40de8bde82f30fa422d8dbc82ef0a444e1814d85a2038404d40e98bce091462a40698f6239cc0268e9e8067085c0bd803300d20cf40a6835f0e5a044c596810701d229620a6c783076a085c0348113067a00cc0bd81070e6e2ddc39b8a6d01d307ac07485591cd103a639c873d039101a601987370e7a01a4624873d0e6e31743c185550ba901a63c183b500d21e0c2e9873d163501a6019817b020e01a407481950a3a062a074c78307620bbc071805f0e221e1c39e80e9030e362c63984ab1dd61a2c76c814d1be23a443388b20829b3944083873d03ca38d40e58a5681d3041c2ac818e80d300cc0bd81070f060ec403480e9031501a610683970e7a16ac0bd81071db607945468dbf1222038403440e9841a0e5c2d580e3122201a639e89890f061e1c32580e8806705ec276803302f205dc1b18e511b3a01a439640e9a0260532034c61b1c7e10d472b87390e7a10c472485f5163900ce3c183b50e7a27c42768033067a041c39c873b0e7a300c08989e503d608442de403389da041c39c873b0e7a00cc601825302260b0c0f589e4806700cc03384ed06be0cf40bd8e3f1cd201a406991f71c3e03a43e28a510a3a1fcc735880583ea08522dec1c91b4113b62de84ec8e5b1e0c1da45bd8f0605e40bb8d9d0b7a0cf471f870d8c360ed22dec1070e6e1cec39e8c41021a3b5454d44ef8b563f52074cda101d238020a6c7390e7a31143298c4681d3201c07490b1029913b639b8a08867727c485d8a08842f1cdc39d8b6b0e76211439d873d1629068e20b853482f705ec29d8107034606520e4c2c304a5068e0bd81a30a76041c3c1805f031e085c03a81c907b234541da83b105de2b44388870d0e761e1c39e87131b16105c2978c730b7a12ac244868b03aa2c5439d833b067a2114396421789de07260d184ed02f601cc0b087390e7607246218ec71dca109c06d8ed1092e085c3ff8805221e20545ba91b50975310e39c8737085a10cc75d8ec1092e036c10b87ff100a443c40a840d0982184436c866c89db395c2198e488393072429d878302f601d40398107031e017c3c381d70396310c2198dcf1c5602646e2925b0406122422b84ec988714ec3c185d502f601d40398107031e017c0d18dd91c7202646e2925b0406310c8b084ed98520ed20bdc17b09d93b560f582111b3913b639b8a0909da1cf44f844ed8e761cf42768c0299bf30a41d944ed834613bc2768cdf0e72280266fc33d19bd3b4e85685f699bf0cec80d47db85f20eba396c7370e761cb469c406f8fb601ba068c5291a8d) (ReplayFast.packedGroup 6 0xb941ac807b222e276488781691de602f621a84311e4a240c78c40039e3e3c3406d849711b63c5c1028f0b000605ac6294003817a3c7c786849701b6000c77987b51e42053c78880c505ce0b7c7938f130862103478c910f110a12ec26084790db20ae205ec8db1e2e0814785807b041a3c8c78f8f0d092e036c0018ef3029e3c4405b80bd0c22185c30e8f251e4e21cc78e816b1376097407648db9e3e3c3424b80db00063bcc3da8f21029e3c4417280110c2e3bf23dacf0d1e3e07b406d816d0f6a05b40a78f111bf6236c7ea4fdb84123d32673c14f1e223ee479182630f7e457484889cb1e2e08241028f091e16142c7708ce69faf3eb40a78f1100b607b41aa807b1e16080c1028fd6959b0b9c5664fb9829e3c440f6820b041a3c247dc8f169faf39e478b4fd586b23c5a7dcd21b1e19036606c8f0c91b707b41048205041a3c2477091e31e450e2610482051e1a236c784414f8712053c77943899e1a05f47dc83891e1a034c02b820b1e46082478b81ed23be45746a68f131e823f0624c8f1e9f73030c01a8cf11e1d3ede81087c504c50e261c48fb896df05bc7794b3f82d63c321c4c14f1e1a3bcc78481691f6d08be24c8cf2829f031405b80c304de09a46a68cf1003a08bc28f87ad1e360e247848f0f13be063c0a78559086a3c5c7928c01041a26245b78f2287133c4c1048203041605540c38f171e160e247918f2106de142459f4fb9818609a27dbcf0d1de60894787803501a6477c3e287f303da08527d7c1811e193eb6790817f1e193d360b78f08921f05f478648db91b63c2a414c2b70635035603280c91dce0be41778f131e223c5403e821f10520354487919099db124c8b78f1e80df009c1048dbb1b720be4118822f044a362c787897102ae124c01a850702c201bc78d91631c3d01be309806f0819145e258820e815b0b8c79382d71e2a02b428b49718412057a473c4ab1e45035e24b80351e521f2440a80d711ce3c9c36d84c091cf12cc79188ad806a3ca43e287f31e1a201606b817d10090f7e2168f24843b3c344398f1d0d56036c24b8405086a10cc7908f19115a0ee401e8df109761b6436f84711e2a25c41768f0d01b6125c9118611081621a43f98d4d04d211ec758802b02c231ec10a81f51e4500f601e83b9092e0174442910f19da33442058f090a0e14243088f230f52082c789807d043a005c073815e85d33c0c79240ed895a0bf463980c91e4608142888f0b00f6239c0768f1305b237f478a414f9e3e017478681f102d6125c06d8fad1e220d447a687b5029d0b6e1df840a829f3c340f8805d029e0524288800b1dc23c8c0a1820705b60ba478a8f2701c60f7a7a6cf0d01b605ac0f88f4c9f5b0d4410d82e504be204c8b29021222e002c0a44fa586a23c227d1c7911e4d3e862158f1a9f3b10cc78c48f988563c82414c6170c2a3c6c47c8f2681bb0bcc789807d05da3c5417d8f2700b20b5406380c301ba126c36f87dd235220a43fe86bd0ce21e4478e8f230b9215cc2c98f0b1dc23d161b781aa802307f402c83591bba445c8a891650022099a6eec00b001a42da6c2c2f904fa3c424e2c9c501ba01f416a85070c22106c78d805d232d271679384a508363c6a2e1c4a10b8502b631e8f1b0c5a3c9406580bb016e02e40568ef31eaa3c7c78a86e105ae0a846c28304815b032c01a806d015a1efa3f8c6e11e3d02b678f80ad092e126c78d863d1e4d02b67868f1f019602dc01a861100fa36ec6dc8f9d1e36271479485070f8a1fcc3f880ad05c63c9c31b863b12b63774784495b82be03f44ad47f180ae1fc47a287d09f3b3c7c01a8f290c221efc3e490bf102a3a8c788863d0c663c9c79286db22dd3a8e10e82df04c11e3678f80b71b7636e424a84970932126c78e8f1b1e463c9c2948ea31a8d145e0718ef31e1a3c7c06580b91f3a3c4428b8fa104d5145e06580e31de63c347ce8f1101721e3478d851704d51e3678680e31de605a40f8807d00ae3c7c06580030a22478479187bf0f9245743e888151e820b8c78b8f270f1a327228bc0cb01c63bcc7868f9d1e2208bc118802b02d202ec6dd8db9041e145c79091e10f8a1fcc8e74fa19b7636e424a849709323c7478d8f231c72351a7cec1f105be02ca7ccc16102d23e1e0ab8f089e67141c2888f329ecf3c9437082ff01ca01d42158f2103023d9a7c2c5291e453df624c8ffc9ef73c347798f2102fe098a7bac20d0d0e3dbe2cd85c89ed302cc7884f67940e39944ff4f5b8cde0a7250ec8851102439c50e4f59885a21cc78d4f5580be038c0644f5383e60b6c3e84f4180fa0b8488b4f2d880e3c4a443c161030646e4790487381b60efc02e849500fe017c4438f151b2e3d044398885222e07cc0fa81f103de3c5c7918f091e1637c424a86d90dbe3c9c6398edd0cde11542b981eb24b5221e06d849508663f2c44381f103de3c2478584bb110a443c67585071db5221e796816108663f2c06d84950976221c7a6c7f304293cb67968f2308663f2c78c80e301b6125421a87ad1e42006c25d8885221e33ac67685071e12082c0ac4f2d88663f2c06d8495097622148878f2d19d53d068878ceb0a0e3d040f88f4583de3c2476d8f0a9e83365c02e807f092a036c3e8888101b612547a084ba9b2f0b5416b82d905ba3c4c7888f27045a365a7a0c4331f95))) (q (ReplayFast.packedGroup 6 0x126406d835b1e321094792826323d63c0a1adcef300ae126406d803723aa0d6c54a915d1e2e3b0436c86df1e823c9c1f0d2151e250d6e254803709322a5436c86df12163c9a153c0570a76126406d8003222e1f448ae888123aa2314068816102e211c429b8573054e141c0ae423189363c7423c80d10ce20eec6d0406f8056083c6a385170176124c2578f1d1e4e01fc1ad8f11045a08c478986930ce201bc21684251de63c647e583bb1b422312037c22d1e260b8c1128f0f04623c8c06d8f2507c23bcc01a822f03fe0804784806f1e2d0f8679284270856173c30589891ad10d6e03f84af1e46124c06d805b05ce0d6c79286db1e1a07d47be439d8c2a0b9c1308817102a33b21adc42d084a3bcc78c8fcb006e375a170c66d1bc63c92138c05b043e01f406d834f1b46101c785916513963d0479181fd1e1203ec443826284073c4c6c48f16807b3c6c10186110c2618747928f11086a42147908f0f007a1ac4460420383ea16ac78d83b9092e036c001840b10d2443c400888511821b6c79284351e42173c28485b10d661e442b9820313ba3c5c03e89b71e163c4c298837f2119096678c8f1b0772125c02e80db000612ac12c8f271e1a09c402f80e31eaa15ec66582ef1e223c4c78b861d03e624447a0427184b23c9c7868f1b1e323bcc13886110c3a0a0e9118f1084e3125c06d817d1b9109662558f1b1e32000c1788f55087610e478686e9000612ac1788f551de6125c06d82590c2237240b081691e1214746b84259806e125c06d9215193a3c4c78b807d03e60b84679417f903621b478c80db00e23c6c02e84971be20ee466886d90dbe102c2848f270c223c8c90a8c9d1e263c5c03e81f31ea61fec138407181b601c4791849903ea230478184bb0dbe3c942388f270a6e18ac2b98d470a0e16c2038cf1900e210b41418ef31e4e00dc0bf86df1bb101c61e780650a76036c6dd8db91e4a11043708f030986126c2388f271a2e457c29b80710cde1a1c33e8d630b1e3c3c789804304b2145c31c8635045622c46aa425980861b840328dbb1b72149c625822b0e5624f419682591e220a7c10f88ee8507036c03282ff085a10947798f1902fe47543e287f31d520852068c0db1e3a11e424a84ba80e30194068842d05fe01c2068c06505fe0344038cea900e10346792823900ca109c78c898901a23c5c7b38c7281a31b8406d88bb106620d441c885b0fe6205432a91cf0986184478480d108f101c6779817f00e10a06258800304270bc47aa40d381a605fc8ef420b894a0174171807d0341080e06d805d08663c3478c81f52225068606d8f0d03ea4314402419985da0c6c14f86ab0c5210146dd8db9095607b478e8e6d10ca44b42bc82030c62082c78982e30ce211d40cc828306ce0e740d08f171e16248c716420b89563c74736886d0f92036c15b8d9f1e1d080e3d4826b1e2608641718a0c83db036c001861103da3bcc1018f1105da42143d4915904d60c6c7878f13096612ac10c829f006a3c9c78e82e30ce20d6c140420383da3bcc30880db0006187479384b305e2327478b80c905ca018478481fd016507b60018f0d10e63c74255857b1eaa3c44178861d1e4d073e46c8408829f126c0a740bd80060b5416e80bc829f07c402c80db0db6287426040bd9eaa3c52001cf1f01b602f424c8f2300063ee4779400380063c6c47c814f1e223c7c05e84991e46083478b820b1e120d6478682071dc2036c0b68d5a817b3c7c06d814f1e2207b405e8f0d07c23bcc10187b51e2e0824102820d1e123c2c7708f2302d61f5c790850b042632fc0a581cf05ce1fa440c85470a8a379c3a085748faf0f8477980031f411ed678f80db017a0f8477982031e1a000c78d814f1e22016c0f682e502861fcc10a842b1f5e3c82228c16d1e41080e78f80db00063c6c0a78f1100f6029c7858203040a081c7848f171e46004428588f887c33c3478f80db029e3c441f0807b0002002c7858203040a3c2478b8169243236b21f0cf1f01b602f40a78f1103da37e41728f17041208147ed8f091e160e2613187bf21221f5a076c4251e31036e06d8f0c817b18440018f1b029e3c4406280c301da3bcc21684271e4a3c6430a8f27017a000c78d8f1f029e3c4402d81ed0712351c28383e102861f444008881097611c429b85730b7e16c479143e180063c6c1e7814f1e220b9416f8f171e2608141068db287133c7c0a78f1100b607b40618f1d08f20eec25d88851106220443085790fa20f8422882df05b23c3c3378f131e2a089c15b829681db03b40a78f1105ca097478b8fdb1f6e0e22076c61101da3c847d68ce700023f5a076c0031e36053c78881ed018a030c21484231e4a3c6456680371e4e33cc05ec07d00fe3c4c77d8f1c80073c7c0a78f1100b607b406280c3092e000c78482090406082c78b8f0b1e463c34172807b01b602f47798f7d0db203b4793918f0c221b52076cf1f017a3bcc0a78f1100b6000c7848f0d01b6125c1018f0b00f607b41048f1705ca445c8ae910f121e18748ef8007081502f678f849700063c241018f0b00f607b40a78f1100b63c3406d82091e2e0b9488b910f04163c8c06280c31efa1b6405e8f210a1210344dc86110daa3c9a001cf1f092e053c788805b03da1ed47908f0d01b6000c2888f23041a081c78b8f0b1dc2) (q (ReplayFast.packedGroup 6 0xd1416d8f1b03f23c740588f2702ca3c5c07f80fd01ce00a46dd8db91dde3c4c1d48367035615cc237866f0d121af43958e490a5a3c94317820e85b702c479380210006069c06480cb014e3c4407d8f0b002e187425282da83f302c479384a10042000c0d380c90196059478b80a71e22016c07d8f0b00f603f400b80e706e23c6c0fc902f07523c8c1b381fb219a26f20fcc0b11e4e128422180210006069c06480cb02ca3c5c0538f1101f63c2c07f801701ce07e47b78f2286e302c479380a71e2218741b840b18006059478b80fb01fe03f46dd8db9073602c468a872a8163069c22786d50db2000c07d80fd02ca3c5c1cd83bb1e3a008406480cb1e16005c07391fd07520d9c8208f15061220c43fe89bd1e4614ac058444f9b7236ec00180fb01fa03fc0b28f1707360eec78e86110c6a0dc478d43bb8d0e47f21cdc1a702ca3c5c07f80fd01f600a46dd8db9138e1b4c30886351e360dc478e8683236e191a1b8c0210006069c06480cb014e3c4407d8f0b002e127416dce6b1a8907e602d807b03f6050c1a283a906ce26f20d3c0a71e2215d416d8f130926016c07d8f0b00f6005c0d38f1b095e12a42588f231e3a3c9c0fd85811bd619c43ee87bf0d6e07e20d3c0a71e2215d416d8f13043e124c02d80fb1e1601ec00b80e71b6e0e6c79384b3095a3c8c78e81fb0b020efc0a191170fba23441a2910f0d6e186430f89bd034e33ac227836d06e2143c25f439b843e124c07d8f0b002e461c30e88171dde21b40fd839b1e460efc2558f1c85b703ec7858e6b0926029c788805b01f63c2c03d801702861db488b87dd068a427488786b701a63c9c16d84a91e361874772839b8926102a16dc0fb1e1601ec00b8493014e3c4402d8143068a1f7435b80d31e4e445c88780e7004e3c741cd829d06ce26f416d439b9e3a3c9c249807b002e016c3ee86b7222e4574887866f03f2160416dcf23095e3c6c30e82da83f3124c22a83bf07763c6c78c842708463dea069c49301ce009c25884b3095a3c6c7918f1d0b0226f41df80d282cb029c788805b01f63c2c03d80fd002e039c013839703f205942ba858f068a0e6c24984b1096612b43ee8f1b1e463c7435b8581137a0efc1b7854708a90e6e2c7834502ca15d407d8f0b03f20e5c0538f1100f603fc07e8017004e000c6dd8db90736184431a8f1b0c723c4c22985170cde1a1c7918f1d09461604778463983f2005c0738029043e0dbc777912b0356127440785731e3a44b4237866f0509145e22986850d0e1cac2cd86b28737163c1a281650aea03ec78581f9072e029c78880ff01fa039c01480270c72145c1cd8f1d0cfa114c80a8f130ae63d121cdc02902ca145c3158f1b0aea03ec785807b002e07e40538f1100b603f407f86390fba1adc1df86d700b6000c6dd8db90cde11542b986b30e561a141cd46b38a56172228bc1650aea03ec785807b002e07e40538f1100b600a407e80ff0c721f7435b858f068a0e5c07380271b7636e479186b31e3a16044de836f1e26114c342866f0e5611541df8f1b0a5a145a359cf0b0cfa1a0e2cb846e8cfb016c337868707370e6c78946399b7636e431c8f230946127c78d8f1d0a8b145c2a28e1e8c7318ac318ced51e3518ae29485168b1f05942ba80fb1e1607e40538f1100b601ec07f80fd002e36ec6dc81431f823c8c78f8497092a3c6c78e85290c6a351a0b2c1650aeb036c78f45478cde114c78941659e4e03ec78581f9014e3c4402d807b002e151c2ba876d222e4274887858f0a0e18a478d861d081e00540b246298a523cba2c7cf2f014e3c4402d80fb1e1601ec00b81f90aea445c887876d213a00a46c78f1b0c3a0d3c133ccb104cd15d607e80fb094e12942508f231e363c748178d468a8f3c9c0538f1100b603ec00185470eb205741bd8f0b03f201ec00b81430fe605840fc82151e19151e79380fb1e1607e41cb80a71e22016c03d80ff01fa005c0738029004e36ec6dc872b0bd2114c789821f06de151c14286711e3a0dec0a18345035615cc80a8f2e8a8f01ec00b80e7103e44b41a291a90356129425085731e3640ac78e445387060a72078c76d01e21f62069c45506ce3d6a00bc2d5004e09a400b40ab967e0522053c02704d1005e16a8021004e000c78882e705b20b7c7938f151e26005c0538297061e1b4a053cf1105be3c4c1728f17014e0dfc014802100362f5400b82e71e4e009c0018dbb1b721a140558f230162137c91e852b020902c67ba84e30b9102ae78882df1e260b9c79386871e3a19bc1728f17014e0dfc785836705b23c5400182d5002e3d547798f0d1e3e02c40738581137a1fbc3fa915d0d6e11542298007077e3f2c78d842301a63c82053cf1105b23c5400182d5002e0b9478b802101920b7c78980270626134200bcf1105ca3c5c16a800307520b9c79384ad1e3a12c478d83bf09663c8c0108f1f05be3c4c16c8f1505ca3c5c05880ab014e039c014801b06ce2f541bf8f0b0b0226f43f787f5221e1adc22a89810cde3c649088f0f0436005c01a8ef308663ce22a2c4ad0d0640ca261c49901b6205440d84bb08e214dc2b98ec10b610d6e779849901b60d6c78a84c31e4a109478c91d51d821efc3e488ab102a16c4462857308e214da261c0db04c612a424c80db0f92205426086d90db63fe4793435b9de6) (ReplayFast.packedGroup 6 0x3c32069c0ab1e1600a4013807d00fe3c4c0698f1c81e315d400a8f0903fe01c478d8511002e039c08240ed802a3c240ff80711e36144400b80e701b23c340788f2701da04160b58cbe81db009c03e807f1e263c7407686871d5503c606c80151e1207fc0388f1b0a22005c30e80b081db02ac78580711e36005478480e706ce0dfc78b8359121a06746ea40d3895a1a1c14e81bd08dd02c66f78d43081d02ae0388f1b002a3c2402c801700f607dc0588f1501a6036430880ab23823c8a055c0711e363b540558f1701623c540a880210006036407680c9002a3c240fb807b032e016400b80e70052006c8d487fd07520d9c5ea81ab020a15cc0a540b1829e3c9c0588f11002a3c240fb801700060bc42ba80ed1eaa02cc77940ed829e3c9c00a8f0903ee01ec0388f1b00b2005c24984ad09661f7478e8f2310da0efc288840881a7005478480b11e220d4c0388f1b1daa3c540698f1701b2053c79380151e1207dc03d80711e36005c07380210006454428385110a1a3c8c79084b318e632748bf86950b8e03942e584350df5034e0a880d9029e3c9c0588f11002a3c240fb807b00e23c6c02c80170042009c001817f2352066c07680f10ffa15e428385111e260d9c79180d3053a032433786871e3a0efc22a85730f9d05fe038863082a303640a78f2701623c4400a8f0900e23c6c17e82f71e2e3c4c1ac8ed501d9053e2ba80151e1202c4788835300e23c6c25280151e1207dc00b807b00b21f74436876d213a02c4788861d04cd052e26f87ce8163009c6f480b082932cfc4ec40f1802a3c2403d81f7002e01646e540ed802a3c2403d81f7002e016407840b19e2e02ae0388f1b1daa00542ba8f0903ee01ec02c801701ce050c81080eb0155029600a83531e1101c605280151e1202c40768071002a3c2402c80270c7a18cc3ea8d4d04d23c9c7928f151e260be436e80d91e2e07f482588371ab103b605280151e123c7c07680b080e33c7c00a8f09034e01c207fc6d90dbe327479340d1806e036c46b84bd1e3a11c48b440718052052410780ff1e46146400a80711de605c406d85071e12039c7db814a80e300a40a4820f01fe3c8c28c8f210a0e0054784801701ce10b421381511e1a3c9478c81f1029e052c79387e90502205440d8f1500e2034207fc0db0052052410784df0a0e00547848059002e039c2d581ff093203fc779842d085605447868f250a66173c65f8a1d11821d5c4ac865113a503fe0148149041e141c00a8f09002e039c0bf814b01fe32fa0bfc0151e99052605280151e12009c063826b01630d4c78840a5802a3c2402c801701ce029424984af095212c47918f1d1e3e3c9c0ff807f01b61f748a888150a163c8421184291e323c9436d8d5e814b00540a490210f8a05fc77980a51e2202c478a828502e2108c6e98f18850b036413141f9884a3c92076c027093624f479340b1804e02c4176837b01d902960bf8ef3029240843e287e7213a005c14281f91e2a0294058417f82921fa440a842708563c3478f8f191e4203440bf8f1501620a0440441f9802e07e403642859ba207e6002825e829300547848149034f07c47864149802a3c24073814902a22dba0b2cd990afd054621584511e1902c600a8f0900b2005c073802902a20bb417782eb1e223c5c78981fd00fa02c42ba911682a30054784801701ce008400180c91eaa032c7798f0d02d207c40a489d901ff40840008cb881db3ba479340eb802a3e92058d0e722ca05444829166802b005c07380291b7636e407d80fd01fe3c2c03d80b1034e005479382f105fa0bdc17d8f151e2e3c4c78880d906de016c07580ed1e3618ac79185451e3a26f424f90cc81db02c400a8f2705f63c4417e8f1705ee3c4c69f80b1002a3c9c17d8f1100b603ec78582fd1e2e0bdc789836f043e0bc478a80d9034e031c03d801701ce00a44079165225a1ff488b82850356127433780ec81d702c400a8f2705f63c4417b8f13043e0bc478a80d905fa3c5c06380fb1e1603fc07e80171b7636e430886351e3618e40758260802b02c400a8f1505de0bac1768f171e263c440b2880f03f218441a7916683f3059440780b1002a3c541768f1105de3c5c1758f1303f23c6c1a788b283f302c400a8f1501f60bbc78b80fd018e00a4107902f1e5d059607d8f0b0162005478a82ef1e2e0bac789836f05da3c4410f81a7018e005c0738029225a1ff414281ab0cde19c4076c57308de3c7200ac0b1002a3c4417c8bfa802b03640d380b101f63c2c03d801702ca3c8c25380151de603b478d81f90c2a0f7a0fcc0d91dde3c4c17a91f91e2d03b613e8f1e802b069c02d80fb1e1601ec00b9117221e1db484e800301da3c6c30e9187002a001420783550a0e05840ae40ed834e03ec785807b002e33cc566803701da3c920b2c37b00b603640d380b101f63c2c03d80ff01fa005c014876d106e42740b28f171e1a22ec36f8f1e82cb036406380b905ea0c1c7898f25043e39448c38ef302ca3c6a0d3c0fb1d2105960018dbb1b7203542948f250c4e083a058cf0d01623c9c1bd80fb1e1607bc03d80170042000c0d380c90196029c788805b0fba205416d8f1b03f23c740588f2701fa059430886b11a8e40bc79188c11e3d05960538f1100b603ec785807b002e008400181a70192032c3b688110286)))) (q (q (ReplayFast.packedGroup 6 0x3c9c78682f705fa3c4c78b912b204622ea0a4c0871e36004c79280ef1e22185c08287f11e2904160438f1b007a3c9c786805f00060bc40a58f1f01923c7406d849709660efc791840b03ea21a488787f3110a085425d81611f9603fe02287ac81df00f469b8f26810f004c01e8f2705023c540438f1f1ece3c32075cf851e1102f601683c7079e03bc78c4087807a3c9c1408f150962004c7928f0d00be000c06482d505f60bdc17e8f111e263c5c10f80870c2209848b288330fe222ea043cf0d007a3c9c17e8f1703e60bdc789807d05023c540098f2505f63c4402d82d501b23c7c37088bb106620bc8b287d1080e125424c83591e3a3c8c78483cf0c5500f60098f2500be004401e86110c2a184c7888f1b0f523c4c78f80db09361b6c0438f0f0086089401683b7078e0f3c78c8dbd1e39021e0098f25007a184c78d86151e22184404380b91e6209aa043c0131e4a00f430886131e363c7c36d849b01b6185478887a91e260b8c00184271e3213041188889095220dc2bd8f1505420c1201ecf1f017a3c840438f1b00263c9472b8f150db6036c78684311e3203ac01e910f1e46221412c80ee817b03fc4ac80871e36004c79286db01b6129402e8df1110a2054887840b081a0efc284850d1e3a3c8c7848105095602f43ee40ff810e3c6c0098f251cae3c5407186db01b6129435580030c8615ec07f8f1908623c846f88885221e102c20683bf0a12239c78e40ff810e3c6c35580130c863c940018e571e2a038c2bd86db01b63c34075803d221e3c8c44284ab01df357c78e4087810e004c7928f1f0db612bc20c8b9912522e1a043c003010e3c440778f1501c615ea077c0871e22147c7868de91e2e07cc78f849b00263c9436e82ff0d563c7c37a896312c23572043c0131e4a02f478680871e4607d40778f1702923c5406c86dd01fe22ea0a4c0871e463c340fa84a7017a017c00180e319963c4c2ba8eee81df129c0098f251e1a000c76c8f1505de3d52043cf0d010e07bc6498f0a810f004c79280bd010e3c5406c86dd01de03fe02d805f002220cc41791651bd609848c48f1d04323c3c1e780430059021e05e805f0006038c6658f551e260bbc78b834f2256204c42a880f0af20044001808707463c2c1b381c70ae6164c78e84a11dee22e2077c0d9061103b616c84970c2e3c0c442910f22ca32d2009c0ff02923c546cb80ed1e123c7c78680db1e56125c0f8816d0a1a03bc007801281df05b40774149829e0524793414f9e3e3c34001828102963c6c4398f1c829310cc78c8f1f1e1a10b478d803d10e63c8c12c8f1c81db3c7c0a48f0d01da07d479185291e3621cc74f8f1c81db05240768f15086605440a78f230a5209620a8cf0d1eb23c720a7c0ed1e2a000c0a58f27085a03b478a84331e3200f4786414b895a084a0a4c011000605640c38f21085a3c6c0a48f230b9e14245b641499e3e10b478d8f0d10e63c7408280ed1e2a10cc12c41059e1a07d40f789771e4503b607680ff885a3c6a076cf9d086a3c344398f1d092e01746cb80db1e42060407682151e221ffc40187fb1dd620dc3e88d4506123c9c03e86110db20f82076cd971e1a3c841dc849701b606040778f0901da3c3c10e8f2701e318b469b40ef83e214340e740ed80223c3400190751e2e487c6788d4d02be07cc31689c51e2503ae24b890081cf3c3424b84ad1e3a21cc17440d19e363c4416c805d01b6124c008800304fa3c9c25684b31e3a3c8c03f83bf01a1034e79384ad1e3a12cc79183bf00fe017406d84930022000c1168f1305ae03467609117221e3ccc20440b19e2a1b8406c84b109523c9c78e826b044a08b47878da51e2502ae91184af1b7636e478a80ab041e38e413640ab81b600ac1db83c7079e3c6478e84950f5222947898f270dbe36f2053cda91e45029606c801100064574131816102ae05c2038cf0303f1019e06c88a880b33c6401b853b00ce03fc46b8f1d08821f2440a853b05b203646a384250a0e3c642618f230a523c240108f1701fe03bc05781f701a23c2a010cf0903fa39e200bc5e30c19005600880030c520562008c0711e363b5400880591e4e034c2ba8021002a3c2400b80e71e1a07c4082405980e23c6c0538f110c3a15d401080151e12005c0d380b0802300840538f1100e23c6c00a8f09002e15d402c8f270c3a004478b82ef1e2a361478f40598042029c78880151e12005c07382fd05ee3c5c78981fd06b206a2010c575002a3c240d380151e12029c7888353002a3c24283801701ce03ac0108f2701a60522010c0eb014e3c440388f1b002a3c2402c80170c3a008488b910f22ca099a010c0a51e4602ac7858021000601fc78e84ab0b261f3c06440eb814a3c8c0558f0b0006031c075807f1e3a164c2e440eb814e3c4400a8f0900b2005c88b916501d63c9c17b8f2c81d701c478d80170c3a0992053c0a51e46029c1798f1305f63c9c03e801705da3c5406c80151e12016417c8f1703fa1f7435b80eb018e039c0018f0d020a141c2e440eb81563c2c0388f1b0ae6164c23a8f1c814b009c0528f111bd215d478b80711e36039c00a8f0901d6243487380a51e2207fc2888059002e45447a08f1305e6034c7d140a5814a01c478d80ed1e4e187400a8f0903fe144400b80e70aea37748a840ed81da3c5417880d301e2) (q (ReplayFast.packedGroup 6 0x5478884951e3a019c6a3403d800a3c6c008800302be14a4017cfc11e45001e008800302c205147c340059e3e101400980151e220b640078ef301b2000c76f80d1092e3c9c0038f1305ee03240308f09034e247c02b87d1222e33cc42f87bf22ca0014131814704bd001e00a8f11001e3bcc0098edf1e4e101406880071e2e0bf401781a71b163c22017c0151e22087c03e8497001e3bcc00982d901b2015c00880030fa2445c42f87bf22ca141c131825f02c2051c0174007802a3c4410f807d092e003c779801305b2036402b80110006001c3e8911710be1efc8b2850704c6097c0b08359005f05647844007892e003c7798013002a3c4416c80d90022000c0fe8f09005e097c40b90bf0f7e3744131800702c205642838d9a805f00541a78f10802b005417d8f2700263c7c36f849b05e63c4c03e82f91e2e0b5403180d9001e3bcc0088003007a3c3c1128e571e3600bc79180ab0c22106c0af8f0903fa0372017c00f1de6015c0088201045e1f440178881017900f601a82a10799005678f806300260bfc00180151e4a032401e80b11e36395c069826a807b3c9401e84191e3500f6308800f1de6004c37080d91cae3c9c25686c91e3a39b443588371c2a0c2c789829f2075005600980151e3600f4308862d1e4e0b7436f805301b2003c7798f29005e001c01b8035113e3c64787886b0c06089441b8255053e0c12029c6df092e03646c3403d802a3c6c00982ff001e3bcc00190491e1e00d479487c7106e3cdc13580d322b1005600980d9001e3bcc319918101563c3c79180350932005479386df00a5005600184b122b1004e78a80151e4a004c01e8f110c66488a01ecf1f1e2a004c032803d001e3bcc001806d1e1e01bc789912b217e1efc04380c905e20bbc7938f17093609c2043c2df00fa3c7c78a8013001e3bcc02b8493095e0684791406f9e3e3c540098065002a3c940078ef30006332c043898509521b6478c8f1d006e235a036cf1f1e2a004c032803d000601b43df90bf1d4646247898f270962332a036c00f1de600d4794401380263c6c01e80031e3e01b478e806f1e26332c0078ef31cda21b43e480db1bc2098a037cf1b007a003c7798f1f00da3c74736886b213a01bc8958f1080df004c001857a80db3c7c0378013000615ec7888f1b007a01b479380d705723c4a06bc497001e3bcc06d82df231d021e175882880df004c001857b1e223c7c78d80151e4a1ba4793806d85ce003c77980db10ed004e01e8f1b001e3bcc78f80db00da12b4009406d89263c6c0078ef3007a3c7c06d88cb1bb600547928db91e4e461c788806d1e3a12ac791820b1e2601bc15b88ad1e1d01be15d80c706362394377915680db124c78d803d001e3bcc78f80db1bb6232c79391871e2200547928dbb1b72110c25a81990dde1bb43c4405d801e3bcc8fb8f0c80a7361c794403d807a3c4400a8f250006014c37483111e4e3c7c173861d1e36019406484af09523c8c78e807f00d9014e01e8f11002a3c940298d6106363c9c17782eb1e263c5c0078ef31e3e126c0434053807a3c4430880151e4a000c1868f1f00ba3c6c03280531e2601f416f806d1e4612bc064406d884a3c642148f21001e3bcc76082a680a70054792842500ca003c0088003056e332c0298411082e01bc80e405d802a00f47888f1f01b61844792800f1de60044001861d092e07b47938f2300ba0b8406b8f131bfa0adc78e8f0f006a01b43df90d519d6141c28885091e123c842b7815881af3c8c0078ef300ae035a02ecf1f092e0a7c0078ef300ae17cc02e8f0f056e3c4c06bc07d05be0682043c20304e1017610d80351e52090440587c6807b18449114015802a184414180150006185430b8f271e360bc43b54015802a018c0078ef31e220184784816f06a6062c493401580ba3c9c325800f1de6000c073803d1e22190c173808719960324789857505de44ac78b90bf0f7e098c0b080151e1207f41ac837b02c900f607380030af6106478d80d70079039e073828281af003c77980d71e3d039e02e8f27001e3bcc00182e7010e332c0648f130aea0bbc8958f17217e1efc0738f1b094a463a073c00f1de6098c0368161006e005478c842302e1021e173800f1de6124c2ba918f1e3612bc2548f1f1e463c7436d8ebb073a07ec100821f1e163c5c789837f200a086c787405d801e3bcc00182f11e3e017406440139e3a39b443687c9002501762568f1d09623c6c736886d0f92036c009403d91c63c3a009c00f1de6004400182631f323c32007c0ef0c22003c00981051e29004e78f800f01de18440438f1b007a3c9c0098f2500be000c24b86e1029e0bec06484ad01ce3c7444283bf1221003e077803d1e4e0524788863b0c6e004c79280e31e2a3c7c0438f1b092e18440018dbb1b72003c7848f03110a443c206850712b5003e07781491e223c7c0718f15019618440438f1b00263c94786800f05ae39a2007c1f1092e01740a590d50fa2003c205414b8dc245120a4c0871e36004c0a58f2481df021c78d80131e4a03bc78881490297038c78a80ed1e3d05260438f1b00263c940778f110c2e00f47938f0d00be000c0a4814f1e2a0bc40a58f1f01923c7424b84b3077e3c8c2058fff1181053e788808700be000c0a780c901a23c7a0a7c0131e4a021c78d8617007a) (ReplayFast.packedGroup 6 0xbc638e87270c810bb624691ed0911000e22f800285d7136409b42e99c361c9462a42e78aca3a92172c5651d410b8e35f8a4485c312b423342df97763a0a16ec4d309f9042e16e894b021a042c62042dd948227b40898a1e85b73f4c80542d985b23e2c36e8f9485b31b8436d8f8e85af0d7c59040fd81fa25c216ac11b025600b206cc75901b1085e22d821684e3009c13842bb8be6162a041c5f301050ae62ae8480845b159411640ef8f4603ba156c6a719ed0aa615e82a8854f06146a542a18d422862143c6971ac5069625981a5231600ec17884050f8208347aa4285a36e3a52141c59f15210a062d38eb884fb158474242718036262a0efc74b03bd08ee2d2823a84df1e8c610426b89a6405c2ca81c084cf013483042658d3a1b1420c887e81831e7c060426385f209ba130c12d00c5097e09385651cdd09663ab854d0ed109063d183190d3a199c37d42318e7243ba117c7a31c2508b609583f70a01086e2f091990c7e0bec10d42218422311a10fc7331c5d08761f284fc843712cc36942158b4a0a1a109c3950fc1083e39c91288417044c6404203840635fc35a8d8084071abc3588d7c83ff1d6429a41fd97ae118c06485bf12f507ee1ca80850b523f7415a41f987e230e20fbc6910d160bdc36a41f5855a1b8a036c6b100d901be2d0806e83e728dc90941f18bc229f20f6c53501e6121a0f4c32107160d020e7c1b7144d030606090288357157c3b840258892009433a41878d62061a0d4cbf10315005e34b8016834f16ac92241a1847a22dc41e8aeb0bf1067600887251a79066e8208e8c8333147452841878dca23747e98798830717240db83a882ff0e541c78bcc80cb019449941718e6643220b6c01d004e04e2087c10f02da04340898a1a82db28f40858c3a82d31e948ab41658d5e26a20afc667243905660f3804703c90546026804903d1053e13d8766829703e43ef41498f42385a0a2c67721720dca082c221138e0e02077c6a11c2503ae722909281cf389c125805881bb03d40e0409b808e026a06dc7a1016103662ac83bc81af16dc4bd40d58d324712069c02b052a0a6c17b91f281a317c400840cb804e006c12a40bd8d360a4416840b3849e39da058c7731d3102be3d186a1062a1bea056c6c3199d02ae30587270691029e1ee85f6814b178432e86fe811b106c8cc4087810e3dc40b78f04810f05f40b58efe80e30f6c2ee89be80df112448d858880db19342ec86e311c217da033cdb51c69018e2a78e6080c30e5492f405d872a02142d4922e80b31a9430640578f46393a029c71b1c6500f690e8d24806f09ec1928399071a0dca01ac53d005f131c1ee85a509e5008671b83d314fe2b2200ac20d0b8d004e34d82910d21004622f8d64801f092409a8348801b1a6435380088017264c69440078d4e224a002c6cd0daa12b434840038d323732000c00b1e22000c7848001000a001c4718f0f015a39a2005c00100220b9416f8f171e26002c78581eb2019002e0018f09000a003c7798f0d02d2032c1c44001800202bc0018f09000a032c0078ef31e3e3da476a8f1b0932126c7918f270c7a02aa000c0031e12003c779816f00063c240d38001001a3c4400980050196003c779805700160d52009c005002201f403d8f131e1608b4806808d1dad00360018f09000a032c0078ef31e1a07c4059400180063c2400280cb001e3bcc78b81fd1e1a05a40008f831e2100060078ef30002002e01a8f0f044a001405c82688003000c7848f1703fa003c7798057000a032c8798f1700063c240078ef30002002c02e87bf212205bc4d14003801e3bcc786817d000e00dc0018f1124461d6400a4003800600440ab8037001e004c00690d5000a001c7868f1f006e141c065800f1de6004424b89b919d610347938f1d0c22185c7928dfd1e260b7c42081f5014d005600690d5000a001c01b8507017236ec6dc92230c2245d42928f1b0f1a1032009c1950a423c6a006c7bf000a3c34065800f1de605f41314007801e0394002c0051e36003400384af1d8d001e0068f1f000a3c6c03280151e22004c0078ef30006008478481fd03fe3c5c7918ee718e63c4c79386df005e001c1e1402f800a3c6c00a8f11001a008478481fd1e2e000c0328ee71e2600bc3df90bf19dd008601080378022000c0af402f801e3bcc14280128043001478d841b005e3c5c0068f1f0042001478d8065001e3bcc00980151e22036400180371e1207fc791851918e63c840b88f2701aa098c792842500b100de2838f1f0042001478d801301b2003c77985210a523c84791818306b6029478e8885097601c47e5402f801a001478d81fd040203aa006cf1f0042001478d80650026005478882d9001e3bcc06c800300a63c4c01e8f19006e00bc67987bf00fe003485f8f1d04be12a4773834f1e2d00f60298f130042001478d80650026005478882d9001e3bcc06c8057000600f488b807f1e3a12a406482f71e4e01843088d9880c3001478d80151e2210944ac86151e49014e0108013002a3c4416c800f1de6036402b807d222e00f60078ef300263c7c8ae802f1e32001478d8423014900be01b8f2880433c7c7e08f230026005478882d901b2003c779803d005e008478b80051e36019424d8c731e4d00be01780051e36146478f800f1de602bc0028f1b0026))) (q (ReplayFast.packedGroup 6 0x1340f548318aba3a1219bc4c70a7a0cdc64585d724c50cde3978336905f1a9422248299782349a3e7c5290f9d207e3ba8e52903b40ac21b481b96ca19445b448198ad6065240bc81716ba15044fc48178a7a150c4fd421b8efe1e3c10d85d2902b2d3c2d48a5e9027169452e4811963e1944591480f8c96182c055880b8bca179c36448098d4a0b7a402c0c3100702dc18d47ff94061944503421b8846086a3fec5510cbd1fee59e838d15f91fd625985d28fcf1a7432589a100360fe463587e7087615ac30d47cf85aa30122dbc5b70ba51b6e00d84010db61f3a3f9c6c90a051b6e32583ed0e72181c392871f0e321b6a3f8c11f0a051fbe32585470c26181a058c7a301611fa6360917c8ed71dac5b047e78d3a192c3078bad0a8d068e2ac81a28fbf1dfc3908e928fb3109c3ebc39d23311f468b682ce8f9f192c30786090802184a3e4cbbf0b8d1f1e396802c8f7f1b8434f87bf05e91f168978bf108811f061ee8170847f1e84370869f047e0bd23dfc6ab14751ed61c98113043d1af62b28e870d7a3a7212ac02b003e09523d9d13f0f53218c6ab4799a40e12ac3c647918362451a2bec57d14011da63b4839107162be23c6c4d51cb11e1e18c86fa8ee31e8c1da476d8f46192c29a8eed0191144634f851105e90d963d1836522791dae2d28b528ed32c441c68af4866b02dc19a47038d2a1afc378447388e6280237fc3f70882010428243b7876e2d8237bc43f18d61eb2364c1350d910fa61fe84ff09fa0fa416a43fd89ae14a416a83fd0a091bbe2e382070b351ba62d489f68dc31e8434f86f08dbb384427f46db84ce140a369c6d31426150461946d38a7a150c50a46cb8d8a106432146c9824200b235ec3e505a91ade2b58e848d6716d48ec4683823e00b233ec5a715b519ee299902889bb137430c467781ea04e2338c465002515262bf85ca83d31cbc50887e102e2410c2fa81e885bb152416e45d18a921742337c0bf1c86426410691d8861304941a58973061206520c5c125069625cc184818a8c5304cc31484fe8c8f025c0f3463d84f626d21bac3991fa6211c82e85ab06ea065c903419f833e168c31e463f84f60592286c6af0a1918f63f2884722f518ee2f48ee28c731b2436580c88c6f1cc4859463586321bda319c3bb115d18c645a8857135118be26986188c5b140c01184d909ae0924121802c8c57082429c462982662742313c20503c905b60b683488777070406e80cb1ced006600c83ba8c3f00644be41d78032075a1dcc0190771099e00c826685ab006416a42df80320b7a0fec01903f9039e00c80e6829700640a54619803232ba0cdc019033502b600c80ac8c2b006466f417b803205ea309c0191c4d172e00c89908b1f0064614458b80322fd22c4c0191a5d161600c8ba88b0700644794581803225022bfc0190cf515ee00c88b08af30064450457580321eca2b0c01917a9157e00c8bde8a9b00644224547803244c22a2c0191dcd0c3e00c830e8a6b0064820453380322322296c0191fe514ae00c8ff481930064064402d803200b2294c0191f99149600c8fce8a431a9c727451f898e14f4483451d8e7a02c228bc6530ef60f7428b82148a331a9c74d45178e021c0c40e85f6842b085486745118132007c80a43db87b6432a287c6a7012e0b42286c7bb1d121b921edc3db117d142e04281dc8a1313cc1bf8d3c82c712cc0b144f38d32117c008868f0bd232720e1ce4101521c9422f801103861662261c01903ae341c01644c18e5612fe00c8582897b153c74344b58d361e22254c1b31131129e00c8dbf005a3f34252c3e909f9128e00c812f11e1124e3d086f088e72e541b18b1c803311cc00c8953092615a4060449392a611cc249919e892f193468d401992a611cc2b4801882fb04e41a34019994a467c239879f003105be780817d1ee505ae0b7816b1e0d125612586a5125d11ce4b38953092a11ca240c6991ca511ce4a28361124102fe3d283b4816b11cc2c2402389020d2200cc939017e02d400c8023092d128684c83b0892f393c1da82c5092e0c6a24fc69b0d19127634f805689371a8c49244978462095224ac56b1949124e2b68ca4891b14fc8d744818e52140a23ac1330a0911c61948ca688ab04cc4e8850288a71a84727435186a20d3c7bb435586aa3e7a228c5d90c9a17da227c293070d10b653d8bab072a2a4a215c4d51fa1103e1c6838f15050cfe393871d0e461ca4322833f151906a676d81a8881b2ed41ca8a9c8817179c1128608880f2b5c2d68ad287c31e1c3c186f087bf1b6c3708fb487b720b457741c783c600240e343cd8b5213921e3c7cf0b9d0f0e30d8908877f1cc43998d30877b01f403c807f1e850eee7e6850287730b5428041d789c6138401640898d4e124201cc03903ae02221dbc53d16d90e8e1e483f1197a11a21cec8e320ea0eb21cdcf971f2218747c443898b42177435687b686f7004c2568c5e86e30e3c1c58a9a86df16a4531435b8d3617c4147868c86b349046ba428985120c5a1aac3531ef1017e02f80411cc501160228402868b456c2d385a5158d0c2e2f784650d250c260218da6860f0c1c1848a2f0a7a288a184c53f0a863262183ca211906150464843059f8a1b747d842f9818602dc1048d9285ef0f8c4c642f58f421bec24680e105d90bce491920509fd) (q (ReplayFast.packedGroup 6 0x1e8432582770e721a7457f8e930926174c47181a5088909de13b803b053208663d88219017d0a66337803a84ef00ec137c25305321c2c32580bf04de106436587d508f6007413b42998f42192c37081750d8a09be721866f063215fa11ac729065a121a097d029069604bc2bd41ad89460d22066c20d041214c201dc03b006200240cd80cd0d3a099432c8aff0eda0f9c89381ad0ed21d8c066869d0f461cbc1d883970fd608d20d6c2470a5a128c0d640cd80620024066876901fa09ba13bce01087509be0f4818b95ee0e3459340cd8062062c066419b817202dc05d83a9033503f63d180fc83171e8c64a80fd9d66062c18483b10ab203f20f4c36113fd033601d803100121d8c4428b37164e2cac5948b0f166607a419e865a808b15ec25183468077192c34f80310b1a00243d1826f148a05d414c86ab0d8a14d40228e4f0e463acc01d872320520be441983c10c36033201dc72f166e2bdc593823b071a39c4387847b0075011601887a3148a1aac2c68009110a2cdc57b8b2704760e344b58b3280670dbc5a94031806200cc32582f51d5e011413b83610dd2279217ac033006204243d1864b0d3e29140ba8cf70d8a0c6417a82b0806700cc132865907ce0fe4018869d15fe0f6454c864b04821e8c3b686f10d561d0412382f10f4615ec34e8763068e041c1d8839706221fec27c888f04690c46397909a84772c9c59b827b15ed00d68148347019638fa019c771006200cc1888035107a296a01ac03314b21cbc3f2884714d2295401b8a5a806700c401a8033072a0e3c57c87a3047608641da40338ee2192c0188035008a00cc11d82ff1d5e08e410c872f0fca1f8c225836515f20dd40cf8a0e86cb1cbc0fd82af06ca09ec5ac436586c228c211dc73d0c9640a41a5832b067e10543644035806200d41ca838f15f208ec188c329043240a2178c0c3052e0b5a11dc7a30c961ec41d79075074e1b2c2ba42198622192c4718e050d960b5c29a416d865605b201ac0330e5e1fb4438844704321c2c732855106c227dc4fc8a01006a27ea10cc771088e00cc018872f05fe11ac11c821916b207ec58442198e8e11ac471864b0d9614d417c83bd04720bfc39787e308961fac3d18d91072e08341028365046a1b9c1788643068e106c68b81070b3208643d9887515de08ec57d446b8e7a1d74325902906961c8c38e872706560cfc20d84150af6017c02781290ae21102223c0310f46192c34f8175148a33dc18c86c5088e0bd634f82f508d6144449444478f46291436286ab0e5e00cc7678218877b192c29d83b70eb2106c8e4864485af0e9c70442199b2220e45a140338066310c59840458f461a7c0ba8a451cfe0fbc65683190d8a1f0c248801f013100ce0188033166e2bdc5948b2b072a1cbc3f68871008a08e432d8b32808b1cf4325834b2052041c19f84f508362cb2019c7a300621cf45228b3715ee1aac1ca8af70d3e1cbc32587e510ae2cc417a81690cf100c6308803315321634132865915fe00c41ec83f9225e07cc12891ab04320ef4022820b8222082c16b835f15150b5e2d4835f1849082e2d385a506be2a22088c11118ea16a455041118b4e169454f4109902a169c4094045841617cc36c8044811b1d6404640458caa231c022872f06be2c8452b893f16262c5404280610002111c08481110f55011652c8b0f1656216c5944033808a00ca15ac67d1a41011613b82b5008a0d7c52b85a916250ad61af8a570b4e2c542ae8b1a808b192c7328045050721145b042778c9629642d385a916562cc4594855d008900ce019820b95ee0d7c57a41dd84162cda022c3ef195a3a8440e40338ec6122c435888709160ad401985650c961f1444382530e5e09dc1af8b2114ae2c4c042877d0fda3cec3fc886f0bea120c2218449163213540ee8e868067192c41d82d70e5e1f841af8891163a2c4c1ee8283006a13e458c8b1700661dd43ac841b0ab2290c61a833f07960112245c2b5166e1d8c105c8650e5e221c3f0889110fa094c325820b165615943e28a59161e2ccc594823d010a3cea105c20b23a22a9c77c8a9e84172c3c5998b2907ba082a15ac2b510d61e8c08a8884856b2cdc32587a3148a1aac0ba8319110e1d7439787e510ae222442082b50a760c1c20d86f6856b221c3d18a450d562cdc397864b0fca215c44488411656122c15a87bf0e0a176c3da8c0e8917279c54242b5910e1e8c52286ab166e1cbc3f2885711122cac3f08891056a0f641058b0e856b221c3d18a450d562cdc397864b0d3e1f9442b888910822cac362817506321db417f875d056a20b42458211088210ec20d857091132b146568679888619e2443c391072a295a442c35f163521063d18115166120b622189eb0cf32b4433c827b18e10ad6397877d105a192c38a833f083621042488081056a17d459948838e8a1d1c64b487f960e0e5453345d18b6617421b1c36314511f463e882cc83bb166c083819703b921de3c68e868353405c09381eb03520792317c73b0c5d018e16a806290e72194435c35f17ed21a6364834690cb411c58748638e821e52430ca6b072a2c2a42fc5551d09216e04281130001215664285a118e921162d38a629083322c0b884c70226302a2b3c0c3074e159a41ec38f071a295241cc3a70ae920de1b08a00906b0fac40348338092) (ReplayFast.packedGroup 6 0x205c09e82f5103514ce30885330b0e163457385a50aed161e32880311036167c2d28b7d16ae1a8c40f45338e8e184439787e51fa60d842c38a0483ff1d1c3088651006207fc29983371036379c48a8b970b0f161c72141ff806207fc084858d066e169c40d41ff8e5e1f841b087ff13f215c427c851f20520d1c4fd82470272052c2a8841b01e607fa322c35f1d890cfe092873d0c963acc1a5833f09f2106c021804917dd18ce32581251d660d2c24a832b065a093c3f7878507620ed40f582ef156918460188611171518a609690d08c231adc2ca45f58aba18a2292c20d21310f4659c8361140d04f62a88c4f08363b7437b40a58b1a02fc1e891cb014a3b2c0f581e701ea04f21e8cbb71066086e1618ec8813b027472991150e2e1f6410d409d848e15c4710858d0c0a14940f281030d720272081c10307a214b2292c3b50946390c177831b01c6105421d409d83d6079404e82111d9602e405b80bb23b210ec8a585c91da20f4c1d443d180560f4429245c787e2201c351871f1c9d16560188b3906c200c450345338062014c13480738ad6192c72180730ffa0ad2039ce43017e0bbc325807309f20d1c814839d0b2a01d420a8533063516563218dff1b610ad666481938412064a134c0530c9611ac2b884f9056a313c134808c856b014c235857109f20ad43978347020e1f844488b6d09ea2d8227cc73d0c9613e217dc747165909a617d8269048e40a22b8c24f014911ae2358653170913e619f8447882a15ea029c053183a0f0635b853880a700c4223839300a60cde535865114cd014e22383930a7200c432583370aba1bfc27c86b700a6299219bc44707220e4c3bd80310c9613e45328a5507821a9419b44f98ca629aa029c55d0e762dd42f0906f00a636ba223c44708ab20c429c444788aa11b4223445588aa1634084835f0a721cbc3258a591656044c3f0889109ea2cb43b186b907b205c222ac455088d025626d85b318550246353849109120254048845709f114e65678b1a89f315fc0bd43ed87262aca15ac031232a13e41f6858d0ca60ad2288d17703f513e61f686511a46169c56e44ad895a29742d08a60895b16a42d18b5089430bfc8a5449389260d7c5914493955e304a245ca650b522d5219bc64b06be1d0452c8b2d16560e4c19b4487871e067a23dc811155e11b63288cfe88d700c45c544558ca6293a223c031155d0fb669385a715c10f0620d8bbb0bc2307c04643bd832a03cc0c9436f87ea26921b4c3ef09210d961fb804d0a0908762b284ff0aca087416a433d8c9612520ddc1bb067a16643948a7e867b06ec2cd4311849204a473b423b865219ec739403192e600c20e9c715067d039618c807501c90576327815c839b073430b8de51bda074c7c041d5864a27520aeca0306c22cd202bc743110500c602b815d00621a7465483f50db61c943f886128063057434e80310c9607543d08493132a12cc8ec41d582ba015c34e864b03aa0c245248583048e1fbc014858083ab057411d873900ae1a7461e803103a90c26393832b065a09be2a38c3883ab1dac0ea423b82ba07e438f81c482bb015c13787a102ba175429d823b010608fe5008361166508ee337826e83bb2d143278b4682bb1c2c137405782ba192c01880570f42077434e8493132a12c438587e7095a12cc8bf8c030eba3a5c70387ad0fbe154421d875b07ce15ec39c8347125e04e42ff80f682bb192c01880570f42077434e8493132a12c438587e7180604ec3d0869d0926265438584b3018a45fc70387ad0aa2057462389f106be27ca0eec05718860774325803100ae1c2c11f823a85eb150c501423b85ea042401a832904760d84500864f140507763b180571886192c0188057047e04240ee835f0612193c58e430986be2c7a02bc64b04de015c1fa89a51952179c39387250d3a192c1f6886904a208b443942f590fe09dc327883684772cdc11d8b3516661ad44b541dd83ba2bda02bc0570f461ddc018823117a50a661c9839114a909de52c839515ed08663d883290c65015e3d180310c960864137869d1d2e09dc120869d0c9624bc12782470fde00a42c487ad00ae1dd423687de84ef46540eac72f110a075459a8b37164e25e457b426f80622f4a10cc0310f46192c34f8175132a031425040fd94b60e5457c403ba02e0862018c031007603f4132c13308aa08be1a383f707ca15ea0eac1d5071a0e2c5d041d5976a0e4460340fd806200ec07e81d484331d6420d854b09a607b45e841d5835221ca07ec03100761a7c1f79065159632b4445864b0f5a10ec117902a8077192c07e87390d3a1634132865915fe0f9c234803b0e16268430d88e30fbe111201dc0fd15fe19641f380310b1a00ec0ea819b04e214b41af81a4838b1a741b441a5986e169461340fd8ec603f40d282190cdd069613780fc833731e42d28c8681fb03f40188009033600ec0ea87910f46069406390fa834b07143d1864b0a6a03240d285c70d8e345c2ca871b0e4a1f6c32041c58eea192c3ac841b09b6069406386c50d960f848ba41a58f46192c29a80c90d8e1f6c32140fd806200240cd87a300761d74325869f148a05d47f886c50a6a09dc02b80fd034a15c43c787ad038a44820d2c717034909de44283b1165608342cf897b16f1069620d82f90762083429c403b8076))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9447a888f116e1c2475e8d4f1a1a00bc69940ad815a1a320ebc1d7079d034e25f80d300591f6e2ec86228fb312cc0fb47d58b4a330a3e2c6bf03fb17a45ff408f88be023c0fe419d84e6065c0ce47998e622d8a3c7c69f06d11bf606189988dab09fc37240a787ba1bf4053463387ba18cc05340d781ae032211ac71d083608d2343c3e50d9119ee09a87b686b30d64920879889d334e433d8cc682e31f8c0b88c8b10b213a2208c5ef01a7034c3c743d7817202ec36a429b8d0e0a6a1e7c46507ad0b361e7841103ed05360a682cc8f8733345d18be88f7f1a6424847b78a5201ca3dac0ad0dc11ece3b988ec8f571cc466d4383948e23fc1c14217842e00b23ccc6b11add1e462a884608c571c74394820d0c551e3e22e8d64887b104c21e478d8a6e10da3b8c3dd00c11db63c2917308621242097d029069611842a58cd4808b04bc12182490089103e22e8af082ff103c0bf8abc8acf159c65b4065809e0192063c0c701760c6a3a1c7730bd21d0a37dc6950df51d0e55c84dd005911f68be81f688f311e423e8f6489471ec41d440ab8c1602ac2f385e509451c3e1b08b288e0b462c86e907922d9051e504814716751bfe6a680f11979159e6bd8af319d21bfc6b342198ace086237fc731090d1ba62bd88688dcf001434646e1897e1a3236dc79f07691b2e687808a87671f546f483b282df1c7401a416b82d605ba02bc0571c1d0ad615a83b08d8f238c83a83ae8d7333541a545eb8bd6190c4e683d680a30adc5e7404f809e01441a541f58d5e07d2067c0cf1f923ecc36f8fc2828f051c5bb467d96b611245c1448d8e963a9c48a888f091919ee13d8be28cf3031c8a74015841a005406383a88cb740a41a3804d200d1956534838f169107fe0ff834a8b7b0ed41d8909905de200a074c0e90b7911be2d085a915ad03a61fd86a3157e1244024801901d2026405d846f10b919462d185a1158111fe23f88548c8b2a942d18c9a84d309a48a64635873206e2319c70509ed184629e82148b0f092c1f544018cba161a1ffca0b0a610fae35190290e4e0cb4195860d07d60ffc0164023957e008c20085788b2b355c2d18ada824f049c2bb82d48b17092c747902907ce0fe42bd43fd81d20ff470d45838bb622dc47490cb063a0aaa2c0c3fb1cf915de197828d0a9b0e1c4bf80dc8a67164c10391088a3f0e6449a450f85d2386c1fd85330a09039e12583f501cd12a635183eb131912062bd902888f704c408f861288db41d46a68e08839734240e5446b8e3a08d2230c71d046a104c2bd44038d4a1824393840284d308e41ec8268880729242c143df98aa202c2de40e7a282039c02c8727001d0efe34f863483430e440d0436f867a15321b1c66706dd023632e808c867f1dcc2404271805209c219ec5e510690cde39783be8647135c64440718d6a01c2030c5a900c107f626d81fc81d7136c07542f58b421eda0bbc69b02ed0a163e1828485bf160409742698a1e0c8c43c41ff809e33520adcd3b181a056a0f4c38f14e1062e0998e6082831e3423480c502821e620bec04f080501ce0398e5a82db1dd426d8618827b04f42d3859f154504f664285a31541040e35788df122a342c37240a59552169c646409d9772379c538407387ee0f9436485291ae5014e27e850509ae1b22018c03100e60274029833d08f5014e039809d0d4a192c2f08e2123960b7c02980a503660cc41c382bd095221ca052c64b00e602747108053014a04f458d838b16850276039813d0062192c04e80530ed2040c408839104d1040e00480a58d6e20c4052409d80e604f4018809d04d20e5419b863307a200c4039809d027a09a41ca83370c66194459a83610ffd0276039813d0062192c2f0857109f202740b686332052040c0ff416d8b2a0276039857109f2178409e80310c960274319902901fa040e1a38247115e159c08c87ef0a8e00b408180dd0f0a10541eb84610b1601d421d409d80e615c427c80310c9605b40be87a50bea0bd404e902882fb04f40b6800903160d844f7838d13e905b6039857109f204f407e81e90aee05b4513833f037a05f219fc13d01fa01cc2b884f903d215dc0b682f1944e0bc406e834683d304f40f48276860b297c1ca8afc81fb20f407e42699616194458340cf87be0c12039c0310eba033c59c8645019e1d740188de308d601cc1e840cf88d61adc067865308d600c43ae8b330caa378a0ffc1ff15760e3454041ff871e0e545e5413d867e1adc308865103fe04f41b1813d00a607fc19f82690c9611b4052413d83fe18443288b350c9607fc1348031067e11b42b8858d0e5e2cac59484f90b4a1f8409e851f165911b62bb886486c70d8c608433f83fe2cc2134c6110ca62ccc0ffc1ff00621d7432282691d5e19e2134c26903fe00c43ae8644819f194c06742698cb611b433c833f04d119e6308865303fe20da04ac5510129196e23681ff0c22194c018865586c201cc500446d83fe00c45c941ff83fe14e432a846d0c960fd460081ff0ae2091c2948d2b03d105b6123816c8cb302dc3c8465583fe14e4236857109f207fc0f48eb304d1161e046892b189d11b63088651170e07fe41886b708da07fc029864b014911b60ff846d0c2107fe0ff857787ea2dd472d880f0a67048426b852c83ff00c40ff86330a650bd632880310c96) (q (ReplayFast.packedGroup 6 0xfe3ef8177017a00fc0ca41878f4a21cc0c383b11b62083443980bf061a1e941d885fb0751061e105806b0e5e061c1af829916562ca459a874f1665061e378887309261e9405f83b105fe0e5c6d88b1f0b56061a37bc3930e9d1b4e3ae86d306be0c1a378c9730de2015e3ae87b100ad1bc63858872868b05541a246bf8eea1272201c24b080516de3d285b6877f1e8c1df46b38a0e1e4a252c4d7094918ce3988ed28c1b19743eb44a7808e129a2e3c7a50b8d142628481c280e31d24038446783ce07ac07a8a3e85eb133c17a40d78d66035a009c01306f6119a2fdc1770fbe02f401f88188a9f22f43558c7689631cec2fd41dd80d6193c32980310c961cf4397881b091600cc5c58c6d0d561afc0ee8a671d9e2cd2245c0310d36192c39780af03fa2ce45358b4b090e2e0223fcc6d0d7e2c7a1f5c69b0522317c4bf86390dcd04a61a59029025213e21e4c73d01610ee65828653161508d62a8823486eb2c143278b06868b16fc912430b8f4a46320c4c4d30a9e0ee20afc5e30d2e1a443f48cbc828321dc7438e9d07920502088c72f0e82426a035c47f00d6057c598406b82be04441ba830b0d4a04bc1a28739017e1e947218e85088a07f40b482ff21b6426429d8a2d0926079410684b107d60624035447f82be0dd435287390ee61114598415f825e22141af812f068a057c2f2842f9642390c74283970a7624d42494375885e0dd4598442f825e22141bac83106e90fae22a8513178d0dd62f28345025e04440af837507d63a1429d87a5108210bc23f86330916183422a463398262f14306c39114210fae418835f0e8e3a1429d87a5108210bc3b288f5111e228c22a83ea8bcb1ce43b98697088912c64ae8c9e891725745e1447b87f20f9c2c2445592ba2c821f5cc51185e30fc1f58b2080b3016423d8c62885f00240db81e702b23b2c05f43eb93ae30b486343758e72111438f860d231628cc83c91268617199c057415f8d3a1ce4723871f151d0446217812f068a04441ba8493166e11545984111861610bc088812f02be2964587839307d510be097834506be10bc1ba8493164214e422ac7a512b910be185812f06be295c084815f08aa0e5457a8315017e10ba22ac12f07d714e422a853b07d511561a28a10885f04bc58d43eb95fe1a743d186670482308437886d7096212cc6d886f686eb04bc1858017243a21cc219842f032a0ef46ce430f87260e2c54e430b825e1152082c105061e1bd2097c58b0f6204ba184c65d180104be184882d025e0c2c18ec7270bca179c0d6430b90760c2609783e705bd04be3d8812e83fb1e9491b412f8eba0fac02bc057061240a41a58729063a1c74393832b025e041c07e872f0616042424580310ebe1d8c329837503fa2cac3e08b2883fb1df4428864b0732380c84d82730d5607f434686951bc5122e083872f0fc2122c43e889109d22cac3198b2889d3284429d872f06c20e6489e85ab185614bc209811913f227dc3a78a02825f0d2c7578135025d122e32a884516850c2e07e872f09162d145998b0514ca08fc3be839920fe067c767811910a20dcc5c88b7b0d5609cc18543758062192c0ee87c516950d16325921d0061015e814805706120dd419b83450f2605fc195831d0efa1fb44288871107a0d2c0838837108a04646b68ae319563b3c1cc8e030d5644fc1398ae5061613a43e184c70ffe13da41bc337068a1fb44388836907b0d146708cc7199a33041ee84c721ed0dd6184805720520cac394807314e605fc5a683750e622e521bac7930fca32ac1ba839915ca44fa27ac3992135015e814873d0e82015c18484f5069604a441e8845101603f4707803109f202c45c94845817e390c2928db090831e942de483d8d6e465227ac05721d240a202bc30900ae08fc41e834b020e04240aec72f0fc222440ae83610e1e2cac183802f165905764fc84f513f5015e3a0872f20520cac394807300ae00cc41e834b0fd604d447a84f9101e1d9202bd02906121ca41958073047e00cc41e815d00ad20f632a81e9071e1d1202bc80f00ad0c2618490289077183441cc7850b790c26393832d0656151c3068785061216f241bca6d16ee2dac88c8a0889831dcc2604835896210ea416c6671349207e108861b059d0ffe1ff852e901f203c5c6408594da2d6c0428b0c8a1700cc5818a6316a60e5428547fb82f60f8c3fd481d9b8a063240dc7df1ced046608c8129005918c631890ca87770ca41c3897f077514de29b843a86db228c46687eb06da275a10dc12506960ed40f5804904350db61b68fe082fb05f46e783488e8b0d844f2440d94c60e3c5a141e9881a0e340f445718ae22b642d08ac68ae316a42d18cfa888f15c432e844703a50bee3a282fa902f176c2ee8b8e902b09b490f8e248cab2c9c1b089f4839700c43b288fb0f7623d4466872f0fd6340432a8a6714d6072c52e48138e4a1a2a3a7c3dd16c51ba61838e0f0dd20e3c54f46e9842a383c1c78aa0801f003c81482430dd116062c08c990e9e32ca2c0c7510ea63542074c58101d12046123826e8dff1a5c13686ff0815203e5b6854113fd202e1db8b8c84df184c13748038c960a1c01847ff9a520f7468247fb8d4e26340bd47f998fa1f823f8c53b1cc91fbe39888ea845f152c269822f0a011f9e0eb802c8fbf05dc02380bc879f) (ReplayFast.packedGroup 6 0x2cc2052c539013b070c3a080130f4a0c0c04e836103420ab442289e1039603f43a28de713f1027618187a503861d04009809d055a21144f080fd054a0f4459581031bce296204ec3030386004c2498873017a0bd4508827d013a029435381c88607004c19f81a18d6e21ca04ed0e111ea1d0470780a5013a1c240d0823d18110bd629d82fb1d420bd217dc5b31ccd0bd635b86d2834322dc2d38a85237a13c40d041c392e6004c35f853903863a1435589290a7613ba176cf3d0c3a3d1a16dc56507d101ce750855d00e50ade14985ca85330a4c2a641dd8d4e0c542a740918d4e0bdc04841c38b6e1a7c1df920105da115c29a4171852238341bd83030afd02f618780bc80e7117c34c84d519a60fbc18b8d3d040e1f22019c2911c1613cc0e140138be600cc0098b52806707743298013006625cc5c5403380e6077432980310066139c1e48186806707743b18073002600cc329803f04721cbc13b8b6907ba21840b84277879200c20eec01300e607740fdceaf192907a613b83610e8a0e544f741dd80e600fc009803303f6077415b839516061d0411c897316622e244a88b8b12aa2d84357837d1d6a0f7425b84b907420e7c845920e83bb00fc11c81e903b907ee0398013053200fc0198239192a07ec2068329052208ec73985ef0ce2153214cc2b700e6004c14c83291ce601a40838387032e00cc3978b030a160e5471e42b78026298a14cc013006600fc11c80fd03f7406c1ee8b6082ab1b1420c8f348027004c35b81098e1e27da009c75d00e61cf401f8239021200c4329864f02aa378c2f481fb0d36122c0fe801283f7194c327815514d61cbc0fd83b8832b0bfc05f41558062192c3d2872f015e1c0c37d837502aa299a084c19500e61e9401f82390e5e0d840848eaf0aba1d141b287b70486052628889ee821306540a480730f4a042414c818712ba2d9a14cc03f04720f742fe88b5116e3f4c1b087470f4a072c721839705ea41720e5c3d102062812084c073007e05240ca8109039609241218361053227e452f80bf071e1624189830d167a17bc19483ea85331d1c11c83dd042a17f429d88b51fa61cf434d81fd04921d1c3ae8e43017e0e5c15b87950d560b6a0e5c30510c243fc28b410980e604240ca873d007e08e439781e905321a6c0fe81cb203617a41ee801314be2d7c2438b3c853300fc11c872f0f16297c57e81fb817e055617f81fa80270ca41488e4d002625fc01481c082930654039803f06c205540f481491d5e15743a28365072a1edc12189ee8293052407e832904171c2c01a41e986c200fc11c81e91d5e1d141e68a0483d300fc11c810909ca406c1ee8b6683971eac80d85d907ba2d920cac20b00e600fc11c8195039607740f4824304921edc3d282390532390c1cb82fb07ba323c4ae8c8c85f717f445a8fd320c60bd62d58db085331d041e88b2b07ba08542a185fd145622dc0814279805213720f4c73d0d5207a40fe8218832b082c039803f04f209dc39e869b03fa0924258824304721d743a082991c8615ac05f839705fe0adc16d86ab0f2a245448c88b70f7617f492e83dd03290b6e34d8eb10dc21a3c336844d0f190a663d2873d0eba0f4459584970a2e150c1838a290f221d0a13cc1cb007e08e414c84b104f10a6601f807304aa1e9410582391a5a14ec13c83651b4e48242bd901b07b23a742a685bc84f3406c1ee8b2a846b39cc03483290a99082e039803f039608e40aa81dd12e609da0ffcebd05b622d20e5c5a914b1055639e80da80e704a4039865302aa00fc557897304a50556039864f006200fc3ae864b1d8a11fc1294073839616a401f823900e605541c9835f03bb139459b415580e62c8429c803f0472432c45b87410f4a040c0ff4073839616a401f82390e5e01cc1c9835f1a5a406c3d587e10a760f641ee870720860d040838505165501ce29c803f041607743d2803f046a2c7c2f4922110e601cc3639213017e15540c7831302aa18e469a423584a600fa105c7a5007e08e424b81ff807e094c0a4849283bb12c412941cb9566295a0bbc44304e61a420aec5ad05e9015e1ee84f6807f01ac02b803f1709015e0ae87b100ae00fc206405782ba015c0ee8176832b0f447578c8e830f0f447578b6882ef00fc0ae902906561c7439487b1069600cc64a8eaf0eba2cc45a18a1109d2202a0aec03f0a7104a6589835f165102f6603838f150900fe035875d0de200fc05e8de30252015c0ee823e817b00fc378806b04f2194c249403f817a09f405e806b007e05743d8884482bb09e4039c07306be0bec5948b2d0c222caa039cb1516260dac4108214807f01cc01f90290f6202fc721841b0c56426201fc15d07da1e9405e83b10de21554039841b019a05dc3d280bd076202fc378849308aa00fc84c4177817e1e941d882ef018e3d540ca83bd1b3a10e20aec10921fe284205ec07300d621cc11f902906961ec419581070caa08d433d875d0e8204240ae838f0e8a1ba2039c17700ae01cc05f8e430ad60c3405e84a280e740a439487b1065601cc393875d0e82015c1a5873d0de201ac33687a503fe08fc35c8655008204240c390fd0395061e34d92370a6e1a2c41a81f682ef21cc13e81870de201ac397820b02ee10ba0c3c87304fa061a0bbc35f16562ca459a8b330dee296205ec20d0b9d))) (q (ReplayFast.packedGroup 6 0x6748bd40a98a5a04ba02cc0590606180c8e140598b0e1a9402c8e750c8e03d406880a90629034673a864701ea025c35280d086070cf41818e7501ea191a207ca530fa110361eb8ff90fa107d675389190f7626d475a86d503e90c463a68399062100ce2bf803287ff164c68f435589f62ec21a8c35106a90fce309880687db15cc2e042bd857a3bd454d43eb8d621d347e9885303720d3c3ed43e9841a15120b8c5e318b20a44207856102e10f8e125812e879f0e640a243cd967613ac592424d879a29ba122c24d048a00b21e6c2230dd60ec2111c69d04450f2e3c28490879307ac0f380f51a910a6e37d88a6852b0a544199208852b1ce434e866705361e8426682948537199c1e48287044e0f2c23d900505361bd21e5c227126213420a8c15124110f260048a4a852b089c14a900514961b0c34a86f2878309ec5778e5f135107de2a88e66830f0fc42f181f90b1a1a8c0c381f6877f1ccc63f43bd8f4a0ee639c85ae87431574752437d982a0d7459d437b88361d640f643758a760bec64a43718a4e148c115417d8e7a0f2c0be436f8a5214020e8c4b303a10dae3d1869d1c9d0d963368de30ce50b6616c8f931f2e1b7c7c640fd81fa1f9a18ac61323090c46101909a861f04ec5ad810b08f10c0e5dd802d049a0dba10dc3031719007617286bd09aa0074115821a80b30fec02c43058132006c024836e8607289458d42f78bc61b9a17ac5dd214d0a6e7f28685053624b2175c5e301a90b8e376866c859f242416742cd94da0e3c5a642bd9dea2ba2089c11316d50ade2218fea856b2d842cf8b7885631ef444642ad8e921d2c5b8408f8d32023a152c9f707ba27e20ffc6b503fe3b34318404b8262012c28142a387e6024c247427f8bb21fba13cc37118460e4c55e427784ee2ecc1c68c2284ef0e441c58bcc84771dd428c421d8d6242f210dd0730299081e72080d5002234f419a82070c3d07ee23781fa8363035469e8e410d821b0c0d88335019108664f285a313f9085606c8c5683f7194467c40ad8d2a02b20f4c7230e2a3f620eec7730969031606180c50dad075e83582eb1d49072e294821c83871a6422e83e3091103ae04b8e7501d6079a09ec7d90d15029622e802c813b0294392809c824b004c0dd8265024a1e8c09e821b02122e943a081c3192a1fc410a41c3837609dc092413d824a06ec009873d0be62aac0df866f192904960dd801304ca1cf409287a51c863a141cb853b0ad60f445d287410ca624d410a82a50f660422092c1bb002617cc0ee81250ca600c40eb83d0824b17cc0dd81dd0eba004c132873d192a049443d842104363acc0e581d703d608e43bf87290e3a1c9c1958249008a070c161853b0ec2202c1d68413072e19e47148dc707fe34d42d591390279075e092887b04363acc0e581eb0f0a1c9c02282bd18ca075a0e1cc9503ba06ec00982650be6049443d8eb30396070c2ac81eb0e521c7402282c308260eb42978397194107760dd80130be606fc64a41c383761d04124824304721cf400981250842086c75981eb0efe1ca438e8727065a0b0c0f283ad1db6189c00a83a9147e38a40c782fd03ba070c1e741dd8ef2130a0ebc69b0492090c09284211d6601140f5832d01fa079416181d7147e0eb20e5c1251066369a0e4c0970f4a28cc29041c38c9210a432041bf824a21ec0548e751b4d06ee1e08872834306cc08b81e4833f10cc15a41878d32058e22c8488827b3af48658d6e8203427c1d840fd882a0b32075c0f5176103465d8849081971a7c3d187b8817b1c5c71140a982461fda052c45f07a502763b9845f01aa02a40db81bb02c500ce15b8584802700cc009809d014a00c419f86531715029601980310026027419f87a305c6208a04ec0330ca6124c019864f002600c43d182e319fd00ce04e803303f614e404ec7a513c200ce019875d013a029405e880b0a7203445c48c950e7a1cc42f98a6316f2121c5a1877706521ec47398219062208ec11c854d04f209cc0658b8681a3029459840cb8d6a18c205ec033014a0ac404e87410026438447d80bd17121c2470782390f6203f435381dd0a1a2e2a05ec539014b43fc04e80330e821cc487088f5014a0d840d086b7054a27e44fe84c90b05029687088fb0f4a02740198741002604f435b82a5101a383c1e881dd03d1027601987310be60c0c29c8235013a10345bc8a63033e2d0a04ec303166101ce530838f168100ce04e8367002600cc5628073014a3abc75082a507a214ec05e40a5802600cc1728872806702743ba874100261d742f981c30066029419487b11ce608e402680d101d6202c5c584db01961a9c3fd824305ee0e5c2c48eb50549032e11c83290e7a17cc06592090c3238241cb8eb512922e5a075c7410e122e22068c7a50a421adc01a40a58926029429c40bda1c223ec3dd88f5119a1d0438486af0a26059413f86e2814b1e9422a895d155900ce0e1809d002617cc052832900661ec47398069006a09540688118814b070c04e80130a721a643d281fd07621c4c284409d8386004c05e80a5013a139c75780731d42061c15286550a76147a04ec09d038603ac206828300261cc43f181010d4e2e2c2868b8882032c0c5c582a3171103ae04e8283014a004c3ae845f01d6202c2068a1081d7136c0759093037e04041a340bd813a) (q (ReplayFast.packedGroup 6 0x141c01c8dc31a8211a42e780c70e92000c1d681eb072e0af484d403980722d6c0cd84771e92185c79f410f83c604f40d2803905da11dc68986ad1a21001607680d50a8e089c30285ff073a023408782fd0009043e06a80ed0a8e0e7430285ff011a089c00286cd14a60eb2076c04301d601d406a86131012181c3c28559086e105c209802d044e15242de40eb81aa010c30980eb0786181a075c0d500861eb43098809017602dc05c861b04220e7404691b3084e0fc41fa83e70a8e10c4302852d044e2ec41eb82f7074603ac5cd80310346045c08780ed1ed5045e74281c681db07040878f6d1ec23d8c7ae8f5f1eae07bc2e140eb8f5a0f5c10885071b8621cc07640d581d610c40c485ff0c0a0fd41f8839d011a46cc08b80d483470dd40678b9881ab17fc02187ad07ae02ec30d860501aa11f417d81a307a20dd406741a3973e0b640678181149904f60e68a6c81ab1ce402187ad016e02e430d8029004e04f42bd824b01a903b6101803916b6066c4e184771e9203b479f4039873606947df8f6d00723d2a09ec0430f5a02e40138a37103e0a740b4821a822f10c421384df0052009c1ce815300ea4894681871d034603d408b811903e6377c09e8d410d9a06c46e18129171a390c05f92110a4904a601881a5092604a435884771e9506c60d88b9a827b04f4255917d0b7e163c064828b0fa106c60da80bf036106d601892110a4a0d4459a41b194f208520d2cfa71f8e18747dd41a382a6277a0cdcfa90c2e3ef20c4c0eb0052009c0218241015e03fc2c48a3681d703ac03a8153004e15641ce828709be023402191b301f228dc6aa86a512e6175c38c91c9201e068c20285ab03121d0401886cd0926066c8e38fab1efe245c1a988950c422cd20cdc6b10d5e2e5a0c4c04301f228dc4b980271aaa175c01481891392066c2488b9d16762e7c5b58b5b146a169413985490275066e07c8a3712e6272401491ad0586152405f800302772c9459d8b4d07160c4207cc029004e1622075c2870052010c8d982110f5a186c05d80eb146e1a94248846917ba2edc439830e81d702dc05c82870052009c747857b01ab0a5c1a383ad01ea47f2068c6ef0b81032e09d813701f213f204ec40b125500de39887e48017072404b86a70d6e0da40758088800f08e490e40038ed602742c682b5013a001c00186ab0016049401b4007801604940658007006f00dc65140cb8016032c3d18125013a16346b586af1ad1032e0058125013a0ad43ba83b9194600dc35580031ad21abc5228d6a813b032c003cb3105060ad4005809d0eea07141af8006813b12a416f40078506001c14f809d18b6306c1cc82eb064a066c59040cb81a2002c0928ca3019600da068c00b024a328c1af82b50eea127458d40cb8506032c15a403785060ad4003829f013a33641cc800b10c6034448a8d69109200da065c6ab06b206d406a400b971a1dac065800a833709ec04740cb9a3a2e2415a8775135a2e2c003827b0aae0ad43ba8e9b0d461dec5988b87102e0c943568ebf0289002e00582b50506001c14f819b019602745a140cb85060ad43ba8e9b000e0a7c32c8303034a00240db847106520e9434b806923f9002e15a87750506001c14f800b0e72032c0cd879f1d3616bc34b80090605066e003829f05062adc04e8cdc81970ad43ba800b038a032c55b8d79033635dc1758b3a8337001c13d800b01960c840d8808e81970c8415a8775038a1ce4003879f1d3616bc34b882918ce09ec04783990335002e0058b84811f1abc3bd8373028a2144380891d1d4d002e15a87750506001c14f800b1d362adc04e808f019633740038d7704f61dec10388d510a2380c65542079aee3374003863f1af106c61cc8caa8197002c14182b50eea3a6c55b81b50196035606a87250e4e1c4438c82a30981032e3558283056a1dd474d8ab7000e0a7c04e8cdd01a22cea047c283056a1dd40058e9b000e0a7c55b809d19ba08f4199877b0f46032c7f881b10c9608ec6bb80d5040e1b0c047423b864208f4865827b07b622d417f88471c620eba0d8c2b505061dd474d8ab70f463fc491b8007053e027466e823b036235dc12d827b04d106c606587a3036108ee15a82830eea3a6c55b87a31fe2032c11d81b183623174047423b85060ad43ba8e9b0f462adc91b8007053e027466e8d7704f608ec3798a7504d3094c72e423b85060ad4003829f156e027466e8d770d56441c1e0400b971a1dac003823d056a0a7c141877b013a1a6434f8b4306422e242ed827b04760e5c50b81450016212a11dc69f0d321284003823d0bb60f0457788270017210c3aa8358800f1dac5818283001609a422f800680170a0c3b58b0300b208ec0058315824a2e12134cb0304761dec18a812519561d346bb841919ba0e64134864b083a065c8bd8851123a1e5475386ab18da35e220ccb030ed6482c141426985061dac581826904760494655877b083109a62ed884b109a21f4433826921951076141876b0c8e2c0a18ac2830ed62c0c02c823b0ef635b465180310e820c542be876511ea212420c920b19b110668bd81970c8d0c5611d82830ed62c0c02c8d6d037e1072175c2eb0d56034211dcb030ed608ec15a41b5836a138c69e409d813a0022181c7d5197506763a683990c7903463a6877b07321e5448a88491c06) (ReplayFast.packedGroup 6 0x3a0433e402f82c21e140328781009e114c5cf873d03ba2e7435786a716b601045ca873116761d3401785a91d9e2d3419487b11ce611b411c824904860b1415f89e322960b5c1c3854d17360e5c1d281bd0cee10ac07d802d0d0e192c20a85ea809f1e140208b950e622cec0b080650e7a2c340628b9f0d3e02c45ad8b9d01da00bc2d4804f22022d32027c69f16b62c343c28b950e62013c3d840ed80822e540b0806501fe2d3419487b11ce60e0c041870d01d903fe1b380f58cde2e32062c7850db216f40b08065167601045ca8b0d01ea192c07f8b9d0d321b6433685e906521ec403482551c120e1c1cb81030d561a4c1ff80c482072cec3a6879512322e343dd81950dc903fe3c2874d0bb61abc081819d116e2d342ad85f881eb0584010404182c20194020869d173e2cec0108697173a162c586864b0cba18045cd87b101ea2d32020c16100ca162c39e8b8d00821e9491b86670cba2cec5868b8301fe2dac399859f088a1ddc3b98b4d071a0c4207fc55d20de394a07dc6af03e903d61c6827b064a1d442ee86ad029e27a40a24021811e002c01080eb06c22e32075cc9514990086047802106ba002c4ff40218042002c58d4021801627fc047800b223e022c3cf87cb0d96415c3a68b870e361c5c38e853b0ac608e45b6834700062d840838733098e430c44688911fa6225c0ef8b7901d62e142ec89e30f5e2e2c19289731686008401a40eb892a2c0c1188b8b0c6a084c5a1802114c5023e0058b3080d7049411f4005804a091c0028547087a14b2005c00b00822274504400b8082002c39780130f4a01ac11f85c7092a04bc0848239011e05243a2408f808227ca035c75d00820cea02fc27b011e41fa020c0410aa6017c032c8730799017e02087a50aa2017c1a3834b065a11ac386841302ce15ec0ab824905f20ed202fc0410aa21e94005805f0e1a0d0c035806680bf154439e90290e461c74393832b08d6104c032805f088101ae079865b1b063862020c0f50a7620c444e800b01d601ac020802f16762ddc0a38b6b0ea6131c88c89ab111a16ac2d688971706145420281d3068e40a46fb8e3e81eb20c444e800b00d600bc3d28b3b16ee2dac5ec89aa81db060471540eb80d62274075835d164903ae035889d06f901ae439836100d50106020889d01d621cc1be40eb913a010459d806b913a002c01787a50e5e004c59985c7092a01ac5948af7009f08e42884041913a1e941ae836117361604592881513c222741b0800b06ba2c940ad8b77028e00bc5b584c7021a446429f89ab111a16ac2d688971706145420280eb1bee04e40278041087503ae7a886171e9d00be52c836114d9002e0058e43017e0bbc8ec820d019203840f38377041a060a005c89d1c8602fc8ec852523b216e425787a5017e1fd47218e8501761ddc2ae800b0e7a393c19490291cf61c341628643087633943ad860502f9002e05f91d91d0a157472187770b7216ac1cb853b10e62ddc5b586b301da03ac005847316b60ac401740eda3b212bc3d287f50176031c07683e10cad03b6742855d228e06cc076843b224e0d540f540ed97e20f22075c739105d026624880991832122206ac04701ea078409b40ab8cd21b2a040c1b90f2e1b9201cc5dd0d6a00e2021ca471ae205cc2cb403d83760b2201cc27b064a0f3a012cc4500d646cc01c8b0d015e009201ccc4500d646cc5ad802506c62dac2d28733151e48745ce8aff173600e41c88395164a0c745364039a1060e5c1264025988a01ac90e91b30e7200e45ce8b9f16b62c340408b9b0bba1ab4021860b0e4a1c9c38c8bdd16d600f45c1867d0992009489a819710ce267c5a6838d077d00f6622806b23662d6c0218bdd16d61694399860b0bce1c9c392921d173a2e7c0408b9b0d5a177401c8b0d007a065c06a80ab039e1da48548b4c81ab01ac3058727010a29b414090291649010e8d98c4500d648745ce8b9f01022e6c35685dd00722c345ad83d907ea2dac39980d501d629b40308443008503ae26d806b243a2e7401e8197036e2cec0ea8b4c81ab2d6c5ce8b9f170613241c485ab018b47645c64081a366311403580050ffa2e3201cd1b3188a01ac90e8bbb2336387435283d907f20fd42a385d70bc22e6c01c8081018a05341388485173a2e7c5ad867d0d5a38ec33a40c5810209cc5ce8b9f16b62dac3b385a511a621bc24184430cfa010e6d58b8c80731a9470e85e100d62e6c90e82d104e62e745cf876710ce246492285ab03ee2e32002c039000a010c307919b018a038a021c03900861a9406a807501c71e1448483b105de0c6a06ac0ff018b038c484404388620fd41fc842707b200e40028c4500d648748d985070c12472c02187270c2649a48e48b9b01e603ec6a081530692084407f81e3017202ec085813d0da2043c4cd4043a396102c1364039800a20b4547842707f210c48e4861302a609043d640058072001434e80d5073a023402187390c2609bc8d081f9044e109c1208a6f0f5a03143da834502bd03163d180c50762428467140398446001607686050bfe0f9c1fa83f101d603541ce808d23661ce42a382450a5a0014113868d0ab201d42138039027e04a42e785388253449c1ce8d410252370a09fcb871fee111201cc68d224e010c1ce8039027e28cc08bc445171900e61018b9b1392)))) (q (q (ReplayFast.packedGroup 6 0xa846b682031bc60c9c5ce407580da0f941fa84d3045a01d42e582271d5e095a03ac06307ca134c116854b0e7601d4115802d05aa054c0a2819080eb405c2a5807502a6046c5f982f3244a109c0c640758eae405c2a580a704720f94269822d005a090c0dd82790eb21d5c5cd901719a615c41fa83d904fa09fc6b6406da02e152c669806d019a01d403b8679017901de036807517a2046c2a583e507ea134c116901700c6334c16a8561051a18bc0a6878500ee06143e9890905c61be203bd1c904c608da03ac3e509a608b4031873b00ea1d6406c822b02a600b203ac54b00da03341f284d3045a405c03a84330136028c86884bd0b8a19e439680768147026c2a5806d019a0fd4269822d202e028c057867904fa1712057c12d0aee095a051c11b00ea0f941fa806309a61cec133875701de19b204dc0750a9601b406683e507ea405c669891317a204b404d8127051219b204dd0770cf242646ef8545059d01de08b802c80eb2f442a5806d019a0f941fa84d3045a405c669812d04ae089c04d80751b8a01dc2988c7b01460bbc16740a3875203246e081268137152c21f806d8a96109c0c9806d084e109420d83f519a6134c68b83e5202e018c39d809b004e090c114822b06e2089c3ab826b062e0e1c160827d015e07ec18a813a8137134c11687c680db334c80b8417013602f4269822d0396105c20d83f519a6134c116842507ca15840829017007e0f6414f8027051a05341c387850382096413085d1173629cc0518de312ca03c45ca806d167502f683b90991bbe1514165409b884e152c5de40638a96334c26987770ee61e043ba84ff175e1b741f28a97231619e483c80bd202e018c0ab809b029a0b4c2768d4d029d055e3b98775152e462c3bb8705044a42640a7c721084e033205ec54b0eee1dcc5d7918b010219e438b84d309fe41bc1bd80bd138e10942138c6d06c9051e34682e10d21051621384311a05045e1148227198a40d2060c05b1b1902e605c80bb06320a6a040c79f200619ac7428081018208e40a2879f01e2125c80186691709020607881450102491448c87bb0d621e7c5ed9002810302042d585cf163502063cf90030cd603c4040814f028d02063cf90030cd22ccc3cf81452006045c35883d90c96114445a88b71fa6237c040414f822e1e7c8018e8b033d045e3cf9003028a045c3348735029e0ce424b8e851945053e0a286b10f3e400c32590530e7e1c6c0ab8e85029d055e84d87eb1a31045e3cf90030cd2051432590530e360d7401c8117029e2e144f1833907d600da0a7c4fd0005051e1ae8038828b3a143e68b86825343fc09485388283129407483fb0d4604ac74e8098825304a475783b682531d7487f880e81d704a40fd80030eba049432287a906be0d840748b1b025a03aa094c031080e04a41ca8a1082532f945f540cba00a01a402840bd89a607b205ac5e3093e0bdc1eb840e81170fec07482e9009a022a053c4d520d60502045c0cb0a09013e1cc841e8073052441589fe8057052401580f1014e27fa015c14900a61cf40768a010f3627fc28e8a050bb6022c38d87170e3a1d543ab80bd135a1b3c50189fb00721ad44fa804f1c6e073c2da83d300560a12045c1d913fd014e0768a01025202d402980ed0cd6022c4b9816e816b27fc07880a7016904a60098a08814f1e940768a010aae15a450180c10472125a029c0a700a602d605a8a0880a703d40768a01028a014c33586630e5203c4501906b025227da029c1450556014a0a2c1ab13fd014e02980ed14021cc4335866301e21fe450140b581da004c50040a781ea27942d482191d4227da029c0ed1402053c02989f7014e27e407a80ed1402415c4fd85570f96280c33580b480a7029c4fc80f5028a0fbc5768ea508ea014c4f2838f072a27d42bb89ee814f029c0a38a090c9622744ff414f824a2822053c0a7029328240a3c0ed024a2802053c4e7028a03b450090570f3e155c4fd89f314060ab426385d9014e27d41c6832513de3adc3198239054a07a481440a781da28042ec84c7028a0ca43d88e730472041c0ff80a7140a27fc19f89f6828b27fc415806481db27fc06280f101da28242f287a5140a00c44ae40ed81da27fa094c6d9016a27ec4ff879d0fa502d62b180f10c9a17644ff879d016a27f474e83d90bee22d47e981a70b9902d62d084cf0b5a37cc9228915116e228c05a845080731a844f78695140a00e44f940f182522e2a04ec0f10139015e2d28056827f167c5f6413d892631ba09cc24f1021029e2d280a6826f183418441299d0a20ac5cf856b07a1045e2b68d5280730e3401c406180ba05dc030410f87ce4452086c3fb0a521fca085c73507221fb2084c3ef19a6396c2ae89e1079613541e3908082073b0c01040ff84ce41ec168406d88a222dc46f88b51fa61ac40dc806d248a33f437240fb89fa141439484d705320b5207ac55d0ac6159407540ed8cd22272062c6670e16002a027c9f713fa05745024045808e012473b40418e7207c2017c57f0701007e0b08065003e03d439e8777022d007e0208b950e622cec3a6816100ca1cf43c08785009e114c0ee86a7173e2e745ad86af005e01141328029003e2dac1ee85a5018a2d341cc8ea7091a24545bb88b706da11448a68b83173613e40b640c58d4e1ec411c82bf2276) (q (ReplayFast.packedGroup 6 0x36a011c11501ed006608a8444802304543c4400f822a1caa006c06d0062008c019806b022a003c0218cd30b82008c0198011001a0fbc2c686a30a1e039c1ef875b0a76091c127810d0a520064244841107aa0cf41a180eb086a1e9c395403385ce04b4018c00f0a72008e5c6800fa44e1adc1d08369008e0fbc72d87290aba129400881d7001e02d2008c26507de2dcc032400d8022008c01883ef001a419419187f703d6025c019800880630044011811f026200c40168049012e070c00440498022008c006836880630fbc0068031092100ce0b180328063025c0f081050011008e00883ef16e60ae41d085f50f7e047c03a80d50209004602183ef004615741d080b51cb6129435380890aee136400884a68047010c66980230d461a9c34c8049024a04a4018859514220244216404980461a7c34c86a70d46010c6698ad515ca35b439880630fd624546bc8c4d1aed008e011804319a601245728ad501160b0403e80648117008c02183ef011618b473b83bb05520da2045c3290046010c2a6836905521ec2008c1350d9200442bb809880fb0fbc02180130aca0b9c16d84fd0aee131415e82b70911008e0218049004603041f7856501f6022a024cac519a61d04092872f0086012409480310eca23dc03e8595012201ac17382db0aee10b43f040919d5e08fa03ec11507de1ddc669858d01d21d6c045807d01520ca45f384888117159404e407d81de022a024c3ef00220b6c035858d002e028c050807d04a201241b4407d821a02a4059406394da0e545fc404385ca010c2c6806b00fa3a82021c0431d42024422d80f507de39f403180ab015304840548022815703bc75040638cda1afc0314091893632b433640439d4215741f782e519a6010c10880ab0875010e75080f500c6045426a83ef1cfa1dd46698133026a04843ad80430d4e0244727817901fe085a021c3ef1cfa04d409982e51d421e3c021902d0eda0ed2021c3ef1cfa04d409083f319a63a8417280431bc605ac07a40ab89aa351c18b84af01a102761fe814081271a5c04e8116807f04540fe4013807e004a039c6af1641004e5c1812500262dec5978c1706c22c6407683e3084202942de87a516f1017e35586b10179004e01f8b8300262f8201fc0810ad22de2009cb7910562e0c01f8013165e2dec1b080a501d900fe01f810901561cbc0098093165e2d040788b0116f60c941b0812f049e091c02f80ed16fe03e4069403f807e08e408480ab0e5e01cc09d801316f629845808093095a2d44088805d0d5609cc13d8cbd16fd04ee0558b40811f0d84047410987c6004c5bd40ab802602aa05ac109074102ae5bd80ab0652050a055c235165e04bc123823907c60ca43978a6116020d8473980ed0a9a046413980a100ba2d42039c0ab16f601cc0098b8280e701cc3bb813b14c21e7c0a280b5076902ae09d8147029a0f8c125814f071e02ac56c414f8156335a0a6c14d14ee0e3c5e4414d871a0e54558414794c2051472a813a828b0e545804143825e0f8c12382f0827729841c98b18802317c40138293065e04140088cc4822f353475641158e6e1cf40328783022a045c39b8b8c824f21b406641178e7a06ea089c6af119e245c6308164820b0cbc22740ef80c603d206cc665020503060318038805700ac06040cd80561f72064c02b028502f67568b9a816b1ec41628e9a815f20141d640a78f3e1b2c03b870c8137026c1d740a58cce1a7400d8139125d028622e818681371ec40658e088037006c07c4093965e0e645a0407f82262c9203dc0c3074e06bc91f81e503ce33d480f83848047008c09a812100f6135c296848080470fd4011824f048e0dbc03ec01f01e901ee1fa8d2b00f3007c0a44045808a0282015c947012601e403e812512ae0d8403d802b025e091c1278eaf0b1225341f388030eca14f44aa885f129d01f63a0809280f7024c4a3835f128501e604d807912ae0494049407991ea228c0498079014a0f8c09783290472091c12780a700f627044e789830eee1ce4049872f00fa0ef40fe89a70d2e01740e7893a80f701ec03f8df5135e1edc4e740a78eee0daa052c0791262024c4c7835f132d01e647a8849012601e41f180a7126e02944c340a792e6267203cc849104a01e44ce80c5168501e604980a7025e08e403c80a512dd01e603c807d071a0aca053c93700f625b44d88986814b01ec03e837881470a440b880b4813723d4466807f00fa392c4af8093024a255c2f2895481272554415896880ef15bc04040758d32122424880930149014e02980750a8615045ae407580a62dac29f8b7680c7018c1ae8361003e20ac58d406d8ac60202031cb3110560584032401d80da018c00e806480db2ebc00e854b09a61d5c5e881ed084a1dba031c06304862ebc1f286c9045d018e5d783f707ca15e400e854b026a1184814401d975e01b439d80b100da0f94269822d17a2046c25f802d00da1a6c1f2901700c6334c39d828f06b61a440a38463003a1d64206406d80da01d418587a50b7616e430a407599a6405c269822d00ea01dc1fa806d007e152c0408eaf014e09e40e580270ae2018c7cd809b04e608cc3178d6d0ace080c4b5409b95be053203bc54b0102405c6698075007e01b41f283f507b2134c116855f0b9605ec92d8273051a049c86987cf103a) (ReplayFast.packedGroup 6 0xb43a480af0a0e023c05180a901221ccc6f38ac321361f8c46188df072e08041cf844b1c1209cc0038301005e087431186250932177c0938408805f192c6f18287243a178c34b83d907e208e4030809c800f1b94157864b000e378a016c0e101a50076069808b0162420c02a82f4801f02543bb8329001e14ac020400f805a1ddc04a832900921d6400e800f0bda00bc08c8e72803b137c072801d0f6100be04a8329001600d2016c777012a0ca43ac85e9008e003c0728069065200b2013c063004d007619488af003a1bf46ca4027812a022c00587a3004e0cdc01780d30e921ad40578031072e3824139806705e900c60578067213500be3d180270652002c0178045013600d2017c6610f460ca434f817501aa036c3d88051005d009e3bb8230804303b41858078803b009c1979035044e25fc6ca400d907e010a005cbdd0a96398400e800d09a6152c869800b0cc200ec153865e803b00345e8854b09a604b41bd400d98d200742a5800d0316019c634854b001a062c057800501a6176401986370c9600c43148020806731a41ec82dd014900c663480a4801b31a40028731001a0074005803d0f4600c404e80970a2202a2018cc69003a0034018400b80161d6420d803307ea04da019cbd10a96134c005837b025a00ec86982a7023604ac20d801d18d200f412986bb0096192c0e980328097134c0058bd10a960dec096801d18d200f4002800b007631a400e8bd10a96134c1bd812d016a02bc5d783d92035002e634801d0a96134c0698bdd000a378c2ec800b031602bc0258067812e0e54054404b800a1e641ec84fc801731a40028731007a002c03c85f9202e216405787e280870d0418f8090801702f400580b4805b25fc6ca83868047002c34b8018802300b40058109021a002c00c8697001201ac011869d008600440f340438016006434e810d0d2e00244e4808b00d6019c0cb80eb013a1684021813d00e6213c03780ab0b5607da021c4490722012c04740198eee00640524031803e06a40a4402d884201e2005c0a5011a002c42f80c0804702dc0d791468017010c038802300621e1403d800b0bd200b438e832f076647640e880fc805b0434021806b00e200c400585e90f0a008c03d802d23b200c4042408d808601ac038802300620434194802d035e0ddc00591d90bd2021607e85330966031c349837f0789020e35880d28097167c7f4402d8eee00648ec83870eee04340388023020a1e1433f8a7f03ca05648a385d5017603f40a5851b001d008e08680eb004603bc0828083070e012c340815101f206b407381e5005a048c1a6408381d60414077833102b200b2038c10d000a43fc041406b8f0a043434c808c80cf043404b404b81d601ac02580eb01de041434181e4804703ac021810d0012008c07a808501f212cc4094023821a002407781050eee079c0f281590b0a1584016838700e2039c07981a107d20cd407c814901be1a24011851b00cd03be07480ef01f1043603e80a48213097c060408581d603ea000c1f3010a000207fc00b0f4a083c036918b016209d2071c58b0129002e33686b70015038635880f0817f20c4070882b00fe20ac08380791ce615ac05f8e43213208240c7407f80fe02a2070c7a501c2174a008c7a51c86428400840e1820e3a140f281eb105615ac0a48199044100461da801101c20b1c07140fd8ae61722009c597002503ee2cc801281f3166c00940f78b3a004a07ac463002503be232801281db16cc00940eb836e004a074c4e10025039e271801281cb136c00940dd8eea004a05cc7a30171036e3d187868127024c37f409f860a027a02fc05f0f29035e41880a481371e8c194902901ca026c23681550afd02be03c86b70006003405740d58d8a2ff2002c0051729017e002805e80ff001403f40d3800a2e6a042c0050109034600282cc817b001413b40b5800a0af2059c00502fd02c60028202815f001453940ab800a3122054c00514d902960028b8c814700144b240a1800a2d3204ec00516b502660028b76812f00145864095800a2c92048c0051675023e0028b6a811b001415d83ab1729007e002801e811700145ce407380e604f203cc00500f101c63bc801280d713540094029805204e412a403f8802089404640058eba06ec002808f01e201ac097824f048e01c40458c9501da002c3db83610c0219745968307007e2cd400986b1150d022e0358071037604bc123824f000a02443ae8eaf0d6e022c5b0880b16da2c0c47e8107142239cc1c68b4280d7049403586b71709023e092808f00d61c2c5c2408f837602940628c9480e306ec0978247049e192c40183e70b12023c07640058376024404a812f049e091c2008377192a022c5988b03170e006c05285590b12151c309800501e2104c4018ba70c021ac42218071171203f404b8111072a0e3453184211685025e1cb8399015e2d0c739842101ba485a038c9b3069e01c204ac12500d615647428b84812306ec1f18125170a06ec1f186b700d5022e0e5800281130254009407d817e01f48ec87770a4a462a03ec313061a006416381e700fa0b1435b8e4308ce1ec4060407d81ae16448ec40658666019203ac69f0f460042032c6b700c901b608a81dc80c704540584049822a28e2023c1151571010e08a81688067045430c4031822a))) (q (ReplayFast.packedGroup 5 0x43d880cb0db5002600080810ac601dc2ab800701b225d433580b912e61c7438c86cb006a0a5400683a7015a0022006c679001a030c2ba400d800219ac3658973005225d403b8679050a415c0038015014e1c6c01c815b230603dc005c005010d000e00085470cd2000a003c82b000100162d68b6c80070a1c20180088003035c048801700020d9c00580210166000c0068005006e211c6188915066e003c069874d0732013c0038e031d4e1aac139808b0bd21a4c2218337000a00840058097011e02a43b8809c801b003c069802100020d9c00f800b002e1b64008865d0032003435586af0116024c90e8cbd050e190c802842300a6033a006c00f01a600443c9800c8033111c00d90290a5a20e4087400f802e1ac40074011807e1974012400f8e92003600080030016025c0478091071a1ccc27a4001800200440504001811e0284005800100f21adc4058099003e39cc0838003098e087c00580668007003c001400b803a0254005858b0009002e00580910e9a003404e808f002e1b6400c801d012a0f7405280bf00fa03fc04480a9090e04fc050888d11223f4c011400b8132009c002800b017e0292013c01d01c5002e04784c701221d34006809d002e002c00c801d012a015c446887111223f4c3f68023021a0342011c3290226022c70582910d360e5c02f400d801a0066399808e801b008c00c80af014202a40488017071e0e6400640198d4e0062011c01d012a01640df80788043043400880210f4a0292010c0170db216f200bc017003f025400ec0650149005e05280f1002e211403c4017818a25cc19480110415003e00f86b7029100363a680070106426a003c74d0fca426c42386ab0d5e001c701400b811e169404e4007811609cc31d40018002008c004885f00f100060058007066601fc0038333015e02d439a800d002e002c003800f0666199c1208025013e0002006c03d0019005e3bb8075001f03c400e8007066602d439a80af0016025c08587e110e2410c010800f0116010c11c823d000a005c1ec813f011d008601080a4801f1abc007401d800e002c199807e801f003c3a68090801f001c19980b50e6a02bc84d83971c860292003c00b012a009c0078007015e023c03387330039001e03380970016025400780d3004e03c40168007011e02a40158733005d00ae02d8749065202bc0058507011e02a404887331bce084c12e8ac32136087446188df11220e5c100835709321b94704830104e600ac06480cd1102200443680311136276c265840880631b9418084990e66175c2ec80050d2e12ec02e823903b616c2003c00b012a009c00780f101a6) (q (ReplayFast.packedGroup 2 0x814080400b8002415c003807702b6000c00a80390016029c043400b8002415c03b815b0006001c00a8039010210d4043400380020ca4040856300ee39cc3d8804d000619dc1c386db019619a40814003800201dc3cf87b10e1a00e482b8007000603ac1f6800a800739cc08e83290f62001c1c390350006) (ReplayFast.packedGroup 1 0x400180770181000e000879f076200043cf905700ee056c0048003001a001c005800501ba005433c85bd002603ec290806d01d211a2006c0010f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42166 : (runProg 6 (evenMask 217) (s42166,get4 s42166 0) p42166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h54 h63 h64 h69 h80 h84 h91 h94 h96 h100 h104 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R (R Z4762 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5305,Z1758,Z1758⟩,⟨Z2599,Z6178,Z2599,Z2599⟩⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨Z1046,Z4934,Z1046,Z1046⟩,⟨(R Z1948 u54 54),(R Z5462 u91 91),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2755,Z6436,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,(R (R Z5065 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2186,(R Z5734 u48 48),Z2186,Z2186⟩,⟨(R u57 Z2939 57),Z6762,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4239,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1495 u94 94),(R (R Z5169 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨(R u126 Z3197 126),(R Z7294 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R Z4803 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1817,Z5337,Z1817,Z1817⟩,⟨Z2634,Z6240,Z2634,Z2634⟩⟩,⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,(R Z4956 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5485 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),(R Z6516 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z476,(R (R Z3978 u20 20) u84 84),Z476,Z476⟩,⟨(R u57 Z1242 57),(R (R Z5084 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z5768 u48 48),Z2224,Z2224⟩,⟨(R u121 Z2959 121),Z6897,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z615,(R Z4527 u48 48),Z615,Z615⟩,⟨(R u63 Z1572 63),(R Z5193 u91 91),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2356 62),Z5974,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3304 126),Z7612,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z4866,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5380,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2661,(R Z6300 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),Z3784,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,(R Z5005 u48 48),Z1112,Z1112⟩,⟨(R (R Z2055 u36 36) u48 48),Z5540,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2854,(R Z6610 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z492,(R (R Z4126 u20 20) u84 84),Z492,Z492⟩,⟨Z1313,(R (R Z5107 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2252,Z5794,Z2252,Z2252⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6974,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z647 u69 69),Z4639,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1674 1),(R Z5217 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2448 u127 127),Z6040,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3352,Z7842,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z4913 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z5404,Z1908,Z1908⟩,⟨(R u100 Z2698 100),Z6360,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z363 71),Z3828,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5039 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5575,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,Z6672,Z2897,Z2897⟩⟩,⟨⟨Z546,(R (R Z4177 u20 20) u84 84),Z546,Z546⟩,⟨(R u28 Z1404 28),(R (R (R Z5150 u20 20) u48 48) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2281,Z5828,Z2281,Z2281⟩,⟨(R u28 Z3081 28),Z7116,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨(R Z1735 u36 36),Z5273,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2535 121),(R Z6112 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z748 71),(R (R Z4766 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u36 36),(R Z5317 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2608,Z6192,Z2608,Z2608⟩⟩,⟨⟨Z269,Z3694,Z269,Z269⟩,⟨Z1051,Z4941,Z1051,Z1051⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5467 u91 91),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2764,Z6460,Z2764,Z2764⟩⟩,⟨⟨Z447,Z3876,Z447,Z447⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5069 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2194,Z5739,Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z587,Z4278,Z587,Z587⟩,⟨Z1499,(R (R (R Z5174 u20 20) u48 48) u84 84),Z1499,Z1499⟩,⟨(R Z2319 u61 61),Z5902,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7421 u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4808 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1852 100),Z5367,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2643,Z6260,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z310 7),Z3739,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1084,(R Z4962 u91 91),Z1084,Z1084⟩,⟨(R u71 Z2016 71),(R (R Z5491 u48 48) u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2821,Z6532,Z2821,Z2821⟩⟩,⟨⟨Z480,Z4011,Z480,Z480⟩,⟨(R u121 Z1268 121),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z5772 u48 48),Z2233,Z2233⟩,⟨(R u121 Z2963 121),Z6919,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,(R Z4562 u48 48),Z623,Z623⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5201 u48 48),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2368 62),Z6004,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,(R Z7626 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z4885 u48 48),Z907,Z907⟩,⟨Z1879,Z5388,Z1879,Z1879⟩,⟨Z2665,(R Z6318 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3795,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1121,(R Z5014 u48 48),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5551,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2863,Z6628,Z2863,Z2863⟩⟩,⟨⟨Z514,(R (R Z4147 u20 20) u84 84),Z514,Z514⟩,⟨(R Z1339 u94 94),(R (R Z5111 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2269,(R Z5799 u48 48),Z2269,Z2269⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7021,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z652,(R Z4658 u48 48),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5227,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u127 127),Z6052,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3359,Z7851,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4917 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1920 u69 69),Z5410,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u100 Z2706 100),Z6386,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u1 Z389 1),Z3835,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5044,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z5582,Z2145,Z2145⟩,⟨Z2911,(R Z6688 u104 104),Z2911,Z2911⟩⟩,⟨⟨Z551,(R (R Z4183 u20 20) u84 84),Z551,Z551⟩,⟨Z1450,(R (R Z5154 u20 20) u84 84),Z1450,Z1450⟩,⟨(R u100 Z2285 100),(R Z5839 u48 48),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3118,(R Z7158 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4745,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1743,Z5283,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z6134,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u32 32),Z4781,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1792 100),(R Z5322 u91 91),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2613,(R Z6216 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,⟨Z1058,(R Z4945 u48 48),Z1058,Z1058⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5471 u91 91),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2770,Z6478,Z2770,Z2770⟩⟩,⟨⟨Z458,Z3880,Z458,Z458⟩,⟨(R u96 Z1217 96),(R (R Z5074 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2207,Z5748,Z2207,Z2207⟩,⟨(R u121 Z2951 121),Z6888,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4342 u48 48) u91 91),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1518 62),(R (R Z5179 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2334,(R Z5934 u104 104),Z2334,Z2334⟩,⟨(R u63 Z3231 63),(R Z7472 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4815,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),Z5371,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2648,Z6272,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z316 7),Z3757,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1100 u54 54),Z4971,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2022 71),(R Z5499 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2830 63),(R Z6584 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5095 u20 20) u48 48) u84 84) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z5777,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6933 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z629,Z4582,Z629,Z629⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5205,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R Z2423 u48 48),Z6020,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3322,(R Z7723 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z911 u84 84),Z4899,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1894,Z5394,Z1894,Z1894⟩,⟨Z2671,(R Z6334 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z3806,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z5019,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z5561,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2874,Z6646,Z2874,Z2874⟩⟩,⟨⟨Z519,(R (R (R Z4161 u20 20) u48 48) u84 84),Z519,Z519⟩,⟨(R u28 Z1347 28),(R (R Z5140 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2273 100),Z5809,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u57 Z3033 57),Z7051,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z656,(R Z4666 u48 48),Z656,Z656⟩,⟨(R u65 Z1700 65),(R Z5261 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6076,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3663,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z969 u91 91),(R Z4922 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z5425 u91 91),Z1924,Z1924⟩,⟨Z2735,Z6400,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z405 1),Z3854,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5051,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2154,Z5713,Z2154,Z2154⟩,⟨(R Z2925 u104 104),Z6708,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z555,Z4199,Z555,Z555⟩,⟨Z1464,(R (R Z5160 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2291,(R Z5844 u48 48),Z2291,Z2291⟩,⟨(R Z3123 u92 92),(R Z7199 u80 80),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4752 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),(R Z5292 u48 48),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2551 121),Z6148,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4793,Z811,Z811⟩,⟨(R u100 Z1797 100),Z5332,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2629,Z6232,Z2629,Z2629⟩⟩,⟨⟨(R Z294 u69 69),Z3718,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1073 u69 69),Z4949,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1986 7),(R Z5479 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2806 126),Z6492,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z469,Z3884,Z469,Z469⟩,⟨(R u96 Z1228 96),(R (R Z5080 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,Z5759,Z2220,Z2220⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z603,Z4399,Z603,Z603⟩,⟨(R u63 Z1566 63),(R (R Z5184 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2345 u110 110),Z5964,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7504,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z4861 u48 48),Z864,Z864⟩,⟨(R (R u100 Z1866 100) u104 104),Z5376,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2656,Z6286,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),Z3778,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,Z4975,Z1105,Z1105⟩,⟨Z2046,(R Z5506 u91 91),Z2046,Z2046⟩,⟨(R u63 Z2840 63),Z6600,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z488,Z4107,Z488,Z488⟩,⟨(R u28 Z1299 28),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2241,Z5784,Z2241,Z2241⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6953,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z638,Z4615,Z638,Z638⟩,⟨(R u1 Z1663 1),(R Z5212 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6030,Z2432,Z2432⟩,⟨Z3333,Z7822,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R (R (R Z4906 u20 20) u84 84) u91 91),Z915,Z915⟩,⟨Z1900,(R Z5399 u48 48),Z1900,Z1900⟩,⟨Z2693,(R Z6348 u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z342 7),Z3824,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5566 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z6658,Z2878,Z2878⟩⟩,⟨⟨Z541,(R (R Z4171 u20 20) u84 84),Z541,Z541⟩,⟨Z1358,(R (R Z5144 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u100 Z2277 100),(R Z5818 u48 48),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z3058 121),(R Z7069 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z675,Z4683,Z675,Z675⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6094,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3674,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1030,(R Z4930 u48 48),Z1030,Z1030⟩,⟨Z1931,(R (R Z5457 u48 48) u91 91),Z1931,Z1931⟩,⟨(R (R Z2743 u54 54) u61 61),Z6420,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z3861,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,(R Z5725 u48 48),Z2162,Z2162⟩,⟨(R Z2929 u104 104),Z6744,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4226 u48 48),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1473 u61 61),(R (R (R Z5165 u20 20) u48 48) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2299,(R Z5850 u48 48),Z2299,Z2299⟩,⟨(R u62 Z3190 62),Z7263,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4758 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),(R Z5296 u48 48),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2582 u54 54),Z6160,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3473,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R (R Z4763 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5308,Z1763,Z1763⟩,⟨Z2602,Z6180,Z2602,Z2602⟩⟩,⟨⟨Z265,Z3690,Z265,Z265⟩,⟨Z1047,Z4935,Z1047,Z1047⟩,⟨(R Z1949 u54 54),(R Z5464 u91 91),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),Z3873,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5066 u20 20) u48 48) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2187 u110 110),(R Z5735 u48 48),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2940 57),(R Z6789 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4243,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1496 u94 94),(R (R Z5170 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2313,Z5878,Z2313,Z2313⟩,⟨(R u126 Z3200 126),(R Z7300 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3527,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z830 1),(R Z4804 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1846 100),Z5338,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2635,Z6244,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z302 7),Z3735,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1078,(R Z4958 u91 91),Z1078,Z1078⟩,⟨(R u7 Z1995 7),(R (R Z5488 u48 48) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z6520,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,⟨(R u57 Z1245 57),(R (R Z5085 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2226,(R Z5769 u48 48),Z2226,Z2226⟩,⟨(R u121 Z2960 121),Z6898,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z618,Z4531,Z618,Z618⟩,⟨(R Z1574 u32 32),Z5197,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2358 62),Z5976,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7621,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,(R Z4869 u48 48),Z895,Z895⟩,⟨Z1871,(R Z5383 u48 48),Z1871,Z1871⟩,⟨Z2662,(R Z6304 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),Z3786,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5544 u48 48),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z2855,(R Z6612 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z493,(R (R Z4127 u20 20) u84 84),Z493,Z493⟩,⟨Z1322,(R (R (R Z5108 u20 20) u48 48) u84 84),Z1322,Z1322⟩,⟨Z2258,(R Z5796 u48 48),Z2258,Z2258⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z649 u69 69),Z4643,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1677 1),(R Z5218 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2450 u127 127),(R Z6042 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3353,(R Z7844 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R (R (R Z4914 u20 20) u48 48) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,Z5406,Z1911,Z1911⟩,⟨(R u100 Z2700 100),Z6368,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5040 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5577,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6680 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4179 u20 20) u84 84),Z547,Z547⟩,⟨(R u28 Z1410 28),(R (R Z5151 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2282 100),Z5829,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u28 Z3091 28),Z7126,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4723,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1739 100),Z5275,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2538 121),Z6118,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R Z4769 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1788 u36 36),(R Z5318 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2610,Z6200,Z2610,Z2610⟩⟩,⟨⟨Z270,Z3696,Z270,Z270⟩,⟨Z1053,Z4942,Z1053,Z1053⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5468 u91 91),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2766,Z6468,Z2766,Z2766⟩⟩,⟨⟨Z452,Z3877,Z452,Z452⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5070 u20 20) u84 84),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2196,Z5741,Z2196,Z2196⟩,⟨(R (R u57 Z2948 57) u61 61),Z6885,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4286 u48 48),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u62 Z1507 62),(R (R (R Z5175 u20 20) u48 48) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2320 u61 61),Z5918,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 Z3228 63),(R (R Z7439 u80 80) u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3533,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4809 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),Z5368,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2645,Z6262,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z312 7),Z3750,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1087,(R Z4964 u91 91),Z1087,Z1087⟩,⟨(R u71 Z2018 71),(R (R Z5492 u48 48) u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z6572,Z2825,Z2825⟩⟩,⟨⟨Z481,(R Z4023 u48 48),Z481,Z481⟩,⟨(R u121 Z1270 121),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z5774,Z2234,Z2234⟩,⟨(R u121 Z2964 121),Z6920,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z625,(R Z4563 u48 48),Z625,Z625⟩,⟨(R u96 Z1641 96),Z5202,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3319,Z7632,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z4886 u48 48),Z908,Z908⟩,⟨Z1885,(R Z5390 u48 48),Z1885,Z1885⟩,⟨Z2666,(R Z6324 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3801,Z334,Z334⟩,⟨(R Z1123 u94 94),Z5015,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5552 u48 48),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2864,Z6632,Z2864,Z2864⟩⟩,⟨⟨Z515,(R (R Z4150 u20 20) u84 84),Z515,Z515⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5112 u20 20) u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),(R Z5800 u48 48),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7036,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z653,(R Z4659 u48 48),Z653,Z653⟩,⟨(R u65 Z1694 65),Z5232,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2486,Z6056,Z2486,Z2486⟩,Z3372⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3649,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z966 u84 84),(R (R Z4918 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u69 69),Z5412,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u100 Z2709 100),Z6390,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u1 Z392 1),Z3837,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2147,(R Z5710 u48 48),Z2147,Z2147⟩,⟨Z2913,Z6698,Z2913,Z2913⟩⟩,⟨⟨(R u28 Z552 28),Z4190,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1453,(R (R Z5155 u20 20) u84 84),Z1453,Z1453⟩,⟨(R u100 Z2286 100),(R Z5840 u48 48),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3119 u92 92),Z7161,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4746,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1744,(R Z5285 u48 48),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6136,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u48 48),Z4789,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u100 Z1793 100),(R Z5324 u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2619,Z6220,Z2619,Z2619⟩⟩,⟨⟨Z291,Z3712,Z291,Z291⟩,⟨Z1067,Z4946,Z1067,Z1067⟩,⟨Z1977,(R Z5473 u91 91),Z1977,Z1977⟩,⟨Z2771,Z6480,Z2771,Z2771⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u96 Z1222 96),(R (R Z5077 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R u121 Z2952 121),Z6889,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4346 u91 91),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u62 Z1519 62),(R (R Z5180 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2336,Z5942,Z2336,Z2336⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7481 u80 80) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4849,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1860 100),Z5373,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2649,(R Z6276 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1101 u54 54),(R Z4972 u48 48),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2023 71),(R Z5501 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2834 63),Z6588,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z485,Z4055,Z485,Z485⟩,⟨Z1288,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1288,Z1288⟩,⟨Z2238,Z5779,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6939 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z631,Z4583,Z631,Z631⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5206,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2428,Z6024,Z2428,Z2428⟩,⟨Z3325,Z7728,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3609,Z87,Z87⟩,⟨(R Z912 u84 84),Z4901,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1895,Z5395,Z1895,Z1895⟩,⟨Z2677,(R Z6336 u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z339 7),Z3808,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),(R Z5022 u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z5562,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2875 u127 127),Z6652,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z523,(R (R (R Z4162 u20 20) u48 48) u84 84),Z523,Z523⟩,⟨(R u28 Z1349 28),(R (R (R Z5141 u20 20) u48 48) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2274,Z5812,Z2274,Z2274⟩,⟨(R u57 Z3034 57),Z7055,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,(R Z4667 u48 48),Z657,Z657⟩,⟨(R u65 Z1703 65),Z5262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6080,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3382⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3665,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨Z1925,(R Z5427 u91 91),Z1925,Z1925⟩,⟨Z2738,Z6404,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z415 65),Z3858,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,Z5715,Z2157,Z2157⟩,⟨Z2926,Z6713,Z2926,Z2926⟩⟩,⟨⟨(R u28 Z556 28),Z4211,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1469 u61 61),(R (R Z5161 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,(R Z5845 u48 48),Z2295,Z2295⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7200 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1751 100),(R Z5293 u48 48),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2560,(R Z6150 u104 104),Z2560,Z2560⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4794,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),(R Z5333 u48 48),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2630,(R Z6234 u80 80),Z2630,Z2630⟩⟩,⟨⟨(R Z295 u69 69),Z3719,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1074 u69 69),Z4950,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1987 7),(R (R Z5481 u48 48) u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),Z6500,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z470,Z3885,Z470,Z470⟩,⟨(R Z1231 u84 84),(R (R (R Z5081 u20 20) u48 48) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2221,(R Z5761 u48 48),Z2221,Z2221⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z605,Z4402,Z605,Z605⟩,⟨(R u63 Z1568 63),(R (R Z5185 u20 20) u84 84),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2346 u110 110),Z5968,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u126 Z3301 126),(R Z7507 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z4862,Z873,Z873⟩,⟨(R (R u100 Z1867 100) u104 104),Z5377,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2657,Z6288,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),Z3780,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1106,Z4976,Z1106,Z1106⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5535 u48 48),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u63 Z2842 63),Z6602,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z489,Z4111,Z489,Z489⟩,⟨(R u28 Z1300 28),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,Z5786,Z2242,Z2242⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6955,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z641,(R Z4622 u48 48),Z641,Z641⟩,⟨(R u1 Z1666 1),(R Z5214 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z6032,Z2434,Z2434⟩,⟨Z3335,(R Z7825 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z916 u84 84),(R (R Z4907 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1902,(R Z5400 u48 48),Z1902,Z1902⟩,⟨Z2694,Z6352,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z343 7),Z3825,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5036 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R Z5568 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2884,Z6660,Z2884,Z2884⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4173 u20 20) u84 84),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1359,(R (R Z5146 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2278,(R Z5819 u48 48),Z2278,Z2278⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7075 u80 80),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z676,Z4687,Z676,Z676⟩,⟨Z1717,(R Z5270 u48 48),Z1717,Z1717⟩,⟨(R u57 Z2512 57),Z6100,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4931,Z1032,Z1032⟩,⟨Z1935,(R Z5458 u91 91),Z1935,Z1935⟩,⟨(R (R Z2744 u54 54) u61 61),Z6424,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z3862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z5730,Z2177,Z2177⟩,⟨(R Z2930 u104 104),(R Z6749 u80 80),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4227 u48 48),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1484,(R (R Z5166 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2304,Z5858,Z2304,Z2304⟩,⟨(R u62 Z3193 62),Z7271,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4759 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5298,Z1755,Z1755⟩,⟨(R Z2585 u54 54),Z6168,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3475,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R (R Z4764 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨Z2605,Z6184,Z2605,Z2605⟩⟩,⟨⟨Z267,Z3691,Z267,Z267⟩,⟨Z1049,(R Z4937 u91 91),Z1049,Z1049⟩,⟨Z1957,(R Z5465 u91 91),Z1957,Z1957⟩,⟨Z2758,Z6448,Z2758,Z2758⟩⟩,⟨⟨Z436,Z3874,Z436,Z436⟩,⟨(R Z1205 u20 20),(R (R Z5067 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2188 u110 110),(R Z5736 u48 48),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2945 57),(R Z6790 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z574,Z4247,Z574,Z574⟩,⟨(R Z1497 u94 94),(R (R (R Z5172 u20 20) u48 48) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2316 u61 61),Z5886,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3201 126),Z7335,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z4806 u48 48) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1847 100),Z5363,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2638,Z6248,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z306 7),Z3737,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1081,(R (R Z4959 u48 48) u91 91),Z1081,Z1081⟩,⟨(R u7 Z1996 7),(R (R Z5489 u48 48) u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z6524,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z478,Z3986,Z478,Z478⟩,⟨(R u57 Z1248 57),(R (R Z5086 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z5770 u48 48),Z2230,Z2230⟩,⟨(R u121 Z2961 121),Z6899,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4539,Z620,Z620⟩,⟨(R u96 Z1581 96),Z5198,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2365 62),Z5980,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7622,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z4876 u48 48),Z897,Z897⟩,⟨Z1876,Z5384,Z1876,Z1876⟩,⟨Z2663,(R Z6308 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),Z3787,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1115,Z5008,Z1115,Z1115⟩,⟨Z2083,Z5547,Z2083,Z2083⟩,⟨Z2857,Z6620,Z2857,Z2857⟩⟩,⟨⟨Z499,(R (R (R Z4130 u20 20) u84 84) u91 91),Z499,Z499⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5109 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z5797 u48 48),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u57 Z3021 57),(R Z6977 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4651 u48 48),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1678 1),(R Z5219 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2451 u127 127),(R Z6044 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3355,(R Z7845 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z4915 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,Z5408,Z1914,Z1914⟩,⟨Z2703,Z6376,Z2703,Z2703⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3830,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1146 7),Z5042,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z5578,Z2131,Z2131⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6682 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4181 u20 20) u84 84),Z548,Z548⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R Z5152 u20 20) u84 84),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2283 100),Z5832,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z3092 u64 64),Z7146,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z4733 u20 20) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1740 100),(R Z5278 u48 48),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),Z6120,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),Z4774,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u36 36),(R (R Z5320 u48 48) u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2611,Z6208,Z2611,Z2611⟩⟩,⟨⟨Z287,Z3707,Z287,Z287⟩,⟨Z1054,Z4943,Z1054,Z1054⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5469 u91 91),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2767,Z6472,Z2767,Z2767⟩⟩,⟨⟨Z453,Z3878,Z453,Z453⟩,⟨(R u96 Z1210 96),(R (R Z5071 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z5743,Z2198,Z2198⟩,⟨(R u121 Z2949 121),(R Z6886 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z594 u80 80),Z4289,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u62 Z1509 62),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2321 u61 61),Z5926,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 Z3229 63),(R Z7442 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3534,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),(R Z4810 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1854 100),Z5369,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2646,Z6264,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z3754,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1093,Z4969,Z1093,Z1093⟩,⟨(R u71 Z2019 71),(R Z5495 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2826,Z6576,Z2826,Z2826⟩⟩,⟨⟨Z482,Z4027,Z482,Z482⟩,⟨(R u121 Z1271 121),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z5775,Z2235,Z2235⟩,⟨Z2965,Z6925,Z2965,Z2965⟩⟩,⟨⟨Z626,Z4575,Z626,Z626⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5203,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R u63 Z2413 63),(R Z6012 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3320,Z7637,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z4887 u48 48),Z909,Z909⟩,⟨Z1888,Z5391,Z1888,Z1888⟩,⟨Z2667,(R Z6328 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),Z3803,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),Z5016,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2093 57),Z5557,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2872 u127 127),(R Z6636 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z517,(R (R Z4151 u20 20) u84 84),Z517,Z517⟩,⟨(R u28 Z1342 28),(R (R Z5113 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2271,Z5803,Z2271,Z2271⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7038 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z654,(R Z4662 u48 48),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5233,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6068,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3651,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4919 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1922 u69 69),Z5413,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2714 u84 84),Z6392,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),Z3839,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5047,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2149,Z5711,Z2149,Z2149⟩,⟨Z2917,Z6700,Z2917,Z2917⟩⟩,⟨⟨Z553,Z4191,Z553,Z553⟩,⟨Z1455,(R (R (R Z5158 u20 20) u48 48) u84 84),Z1455,Z1455⟩,⟨Z2287,(R Z5841 u48 48),Z2287,Z2287⟩,⟨(R Z3120 u92 92),Z7172,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z705,Z4749,Z705,Z705⟩,⟨Z1746,Z5289,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6142,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z783 u32 32) u48 48),Z4790,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u100 Z1794 100),(R Z5325 u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2620,Z6224,Z2620,Z2620⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨(R Z1070 u69 69),Z4947,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),(R (R Z5474 u48 48) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2800 126),Z6484,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z462,Z3882,Z462,Z462⟩,⟨(R u96 Z1223 96),(R (R Z5078 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2213,(R Z5754 u48 48),Z2213,Z2213⟩,⟨(R u121 Z2953 121),Z6890,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4354 u91 91),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u62 Z1520 62),(R (R Z5181 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2342 u110 110),Z5956,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7482 u80 80) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4852 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1864 100),Z5374,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2651,Z6278,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3775,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1102 u54 54),Z4973,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2024 u104 104),(R Z5503 u91 91),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2836 63),Z6592,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z486,(R Z4094 u48 48),Z486,Z486⟩,⟨(R u28 Z1289 28),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2239,Z5780,Z2239,Z2239⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6947,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z632,(R Z4594 u48 48),Z632,Z632⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R Z5208 u91 91),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2429,Z6028,Z2429,Z2429⟩,⟨Z3326,Z7729,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3610,Z88,Z88⟩,⟨(R Z913 u84 84),(R (R Z4904 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5397 u48 48),Z1897,Z1897⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6340 u80 80),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z3809,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5025,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z5563,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2876 u127 127),(R Z6654 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z526,(R (R (R Z4163 u20 20) u48 48) u84 84),Z526,Z526⟩,⟨(R u28 Z1351 28),(R (R Z5142 u20 20) u84 84),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2275,Z5814,Z2275,Z2275⟩,⟨(R u121 Z3046 121),Z7061,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z658,Z4679,Z658,Z658⟩,⟨(R u65 Z1704 65),Z5263,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6084 u104 104),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3384⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3670,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1025,Z4927,Z1025,Z1025⟩,⟨Z1926,(R Z5454 u91 91),Z1926,Z1926⟩,⟨(R (R Z2740 u54 54) u61 61),Z6408,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z3859,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R (R Z5057 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,(R Z5718 u48 48),Z2159,Z2159⟩,⟨(R Z2927 u104 104),Z6731,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z557,Z4215,Z557,Z557⟩,⟨(R Z1470 u61 61),(R (R Z5162 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2296,(R Z5847 u48 48),Z2296,Z2296⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7212,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4754 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1752 100),(R Z5294 u48 48),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2576,(R Z6152 u104 104),Z2576,Z2576⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4796,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5334,Z1805,Z1805⟩,⟨Z2632,(R Z6236 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R Z296 u69 69),Z3722,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1075 u69 69),(R Z4952 u91 91),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1990 7),(R Z5483 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z6508,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,⟨Z1235,(R (R Z5082 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2222,Z5765,Z2222,Z2222⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z606,Z4411,Z606,Z606⟩,⟨(R u63 Z1569 63),(R (R Z5188 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2347,(R Z5970 u80 80),Z2347,Z2347⟩,⟨(R u126 Z3302 126),Z7587,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z4863,Z882,Z882⟩,⟨(R u100 Z1868 100),Z5378,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2658,Z6292,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z3782,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z4977,Z1108,Z1108⟩,⟨(R Z2053 u36 36),Z5537,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2848,Z6604,Z2848,Z2848⟩⟩,⟨⟨Z490,(R (R Z4123 u20 20) u84 84),Z490,Z490⟩,⟨(R u28 Z1302 28),(R (R Z5105 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,(R Z5789 u48 48),Z2245,Z2245⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6969,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z644,(R Z4623 u48 48),Z644,Z644⟩,⟨(R u1 Z1668 1),(R (R Z5215 u48 48) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2438,Z6036,Z2438,Z2438⟩,⟨Z3341,(R Z7826 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R (R Z4910 u20 20) u84 84),Z935,Z935⟩,⟨Z1903,(R Z5401 u48 48),Z1903,Z1903⟩,⟨(R u100 Z2695 100),Z6354,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z344 7),Z3826,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5037 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5570 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2885,Z6664,Z2885,Z2885⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4174 u20 20) u84 84),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u28 Z1397 28),(R (R Z5148 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2279 100),(R Z5820 u48 48),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3071,(R Z7080 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z677,Z4711,Z677,Z677⟩,⟨Z1729,Z5271,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3677,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,Z4932,Z1038,Z1038⟩,⟨Z1937,(R Z5459 u91 91),Z1937,Z1937⟩,⟨Z2748,Z6428,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z427 65),Z3863,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u110 110),(R Z5732 u48 48),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2935 57),Z6760,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4231,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1485,(R (R Z5167 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2306,Z5864,Z2306,Z2306⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7280,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4760 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5299,Z1756,Z1756⟩,⟨(R Z2586 u54 54),Z6172,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R (R Z4765 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R Z5313 u91 91),Z1779,Z1779⟩,⟨Z2607,Z6188,Z2607,Z2607⟩⟩,⟨⟨Z268,Z3692,Z268,Z268⟩,⟨Z1050,Z4938,Z1050,Z1050⟩,⟨Z1960,(R (R Z5466 u48 48) u91 91),Z1960,Z1960⟩,⟨Z2761,Z6452,Z2761,Z2761⟩⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,⟨(R Z1206 u32 32),(R (R Z5068 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨(R u57 Z2946 57),(R Z6791 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z581,(R Z4255 u91 91),Z581,Z581⟩,⟨(R Z1498 u94 94),(R (R (R Z5173 u20 20) u48 48) u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2318 u61 61),Z5898,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3204 126),(R Z7338 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4807 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1848 100),(R Z5366 u48 48),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2642,Z6252,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z309 7),Z3738,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z4960 u91 91),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z5490 u48 48) u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z6528,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z479,(R Z3990 u91 91),Z479,Z479⟩,⟨(R u57 Z1254 57),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2232,(R Z5771 u48 48),Z2232,Z2232⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4543,Z621,Z621⟩,⟨(R u96 Z1582 96),Z5200,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2367 62),Z5984,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3317,(R Z7625 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,Z4880,Z899,Z899⟩,⟨Z1877,Z5387,Z1877,Z1877⟩,⟨Z2664,(R Z6316 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),Z3794,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z5549,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,Z6622,Z2858,Z2858⟩⟩,⟨⟨Z503,(R (R (R Z4131 u20 20) u84 84) u91 91),Z503,Z503⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5110 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z5798 u48 48),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u57 Z3022 57),Z7020,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4654 u48 48),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1689 65),(R Z5220 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),Z6048,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3357,(R Z7848 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨Z943,(R (R Z4916 u20 20) u84 84),Z943,Z943⟩,⟨(R Z1919 u69 69),Z5409,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u100 Z2704 100),Z6380,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z387,Z3833,Z387,Z387⟩,⟨(R u7 Z1148 7),Z5043,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5581,Z2136,Z2136⟩,⟨Z2908,(R Z6684 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4182 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1447,(R (R Z5153 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2284,Z5833,Z2284,Z2284⟩,⟨Z3114,(R Z7147 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4736 u91 91),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1741 100),Z5281,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),Z6124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z754 u80 80),Z4776,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,(R Z5321 u91 91),Z1791,Z1791⟩,⟨Z2612,Z6212,Z2612,Z2612⟩⟩,⟨⟨Z288,Z3708,Z288,Z288⟩,⟨Z1056,Z4944,Z1056,Z1056⟩,⟨(R Z1975 u110 110),(R Z5470 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2769,(R Z6476 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z456,Z3879,Z456,Z456⟩,⟨Z1212,(R (R (R Z5073 u20 20) u84 84) u91 91),Z1212,Z1212⟩,⟨Z2200,Z5745,Z2200,Z2200⟩,⟨(R u121 Z2950 121),Z6887,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4303,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u62 Z1510 62),(R (R Z5178 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2332,Z5930,Z2332,Z2332⟩,⟨(R u63 Z3230 63),(R Z7443 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z4811 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1858 100),Z5370,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2647,Z6268,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),Z3756,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1098 u54 54),Z4970,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2021 71),(R Z5497 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2827 63),Z6580,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z483,Z4035,Z483,Z483⟩,⟨(R u121 Z1279 121),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z5776,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6931,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z628,Z4579,Z628,Z628⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5204,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u63 Z2417 63),Z6016,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3321,Z7717,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,Z4892,Z910,Z910⟩,⟨Z1893,Z5393,Z1893,Z1893⟩,⟨Z2668,(R (R Z6332 u80 80) u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),Z3805,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),Z5017,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5559 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2873 u127 127),Z6644,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z518,(R (R Z4155 u20 20) u84 84),Z518,Z518⟩,⟨(R u28 Z1346 28),(R (R Z5138 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2272,Z5807,Z2272,Z2272⟩,⟨(R u57 Z3032 57),Z7040,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z655,(R Z4663 u48 48),Z655,Z655⟩,⟨(R u65 Z1698 65),Z5258,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6070,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3661,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z968 u84 84) u91 91),Z4921,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1923 u69 69),Z5415,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2719,Z6396,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z404 1),Z3840,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),Z5048,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z5712,Z2151,Z2151⟩,⟨Z2922,Z6704,Z2922,Z2922⟩⟩,⟨⟨(R u28 Z554 28),(R Z4195 u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1461,(R (R Z5159 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u100 Z2288 100),(R Z5843 u48 48),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3121 u92 92),(R Z7198 u80 80),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4751 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),Z5290,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2550 121),Z6144,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z4792 u48 48),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u100 Z1796 100),Z5330,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2623,Z6228,Z2623,Z2623⟩⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,⟨(R Z1072 u69 69),Z4948,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1984 7),(R Z5476 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),Z6488,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z467,Z3883,Z467,Z467⟩,⟨Z1224,(R (R Z5079 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2217,Z5758,Z2217,Z2217⟩,⟨(R u121 Z2954 121),Z6892,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z599,(R Z4359 u91 91),Z599,Z599⟩,⟨Z1553,(R (R Z5183 u20 20) u84 84),Z1553,Z1553⟩,⟨(R Z2344 u110 110),Z5958,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7488 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4857,Z859,Z859⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5375 u48 48),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2652,Z6284,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3776,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z4974,Z1103,Z1103⟩,⟨Z2033,(R Z5504 u91 91),Z2033,Z2033⟩,⟨(R u63 Z2839 63),Z6596,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z487,Z4099,Z487,Z487⟩,⟨(R u28 Z1291 28),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,Z5781,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6951,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z635,(R Z4595 u48 48),Z635,Z635⟩,⟨Z1659,(R Z5211 u91 91),Z1659,Z1659⟩,⟨Z2431,Z6029,Z2431,Z2431⟩,⟨Z3328,Z7821,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u84 84),(R (R Z4905 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1899,(R Z5398 u48 48),Z1899,Z1899⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6342 u80 80),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z3823,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5029 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5564,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2877 u127 127),(R Z6656 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4167 u20 20) u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1352,(R (R Z5143 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u100 Z2276 100),(R Z5817 u48 48),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3047 121),Z7066,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z663,Z4682,Z663,Z663⟩,⟨Z1706,Z5264,Z1706,Z1706⟩,⟨Z2507,Z6092,Z2507,Z2507⟩,Z3385⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3671,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1027,Z4929,Z1027,Z1027⟩,⟨Z1928,(R Z5456 u91 91),Z1928,Z1928⟩,⟨(R (R Z2741 u54 54) u61 61),Z6416,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z3860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,Z5723,Z2161,Z2161⟩,⟨(R Z2928 u104 104),(R Z6733 u80 80),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u28 Z558 28),Z4223,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1472 u61 61),(R (R Z5163 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2297,(R Z5848 u48 48),Z2297,Z2297⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7225,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4757 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),(R Z5295 u48 48),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2581 u54 54),Z6158,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4797,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,Z5336,Z1808,Z1808⟩,⟨Z2633,Z6238,Z2633,Z2633⟩⟩,⟨⟨(R Z297 u69 69),Z3732,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,(R Z4955 u91 91),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5484 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),Z6512,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z473,(R (R Z3903 u20 20) u84 84),Z473,Z473⟩,⟨(R u57 Z1239 57),(R (R Z5083 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z5766,Z2223,Z2223⟩,⟨(R u121 Z2958 121),(R Z6896 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z609,(R Z4526 u48 48),Z609,Z609⟩,⟨(R u63 Z1571 63),(R (R Z5190 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2354 62),(R Z5972 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7603,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4865,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5379,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2660,(R Z6294 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),Z3783,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1109,Z5002,Z1109,Z1109⟩,⟨(R Z2054 u48 48),Z5538,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2852,Z6608,Z2852,Z2852⟩⟩,⟨⟨Z491,(R (R Z4125 u20 20) u84 84),Z491,Z491⟩,⟨Z1305,(R (R Z5106 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2246,Z5792,Z2246,Z2246⟩,⟨Z3018,Z6970,Z3018,Z3018⟩⟩,⟨⟨(R Z646 u69 69),Z4635,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1672 1),(R Z5216 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,Z6038,Z2440,Z2440⟩,⟨Z3351,Z7832,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z4911 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,Z5403,Z1905,Z1905⟩,⟨Z2697,Z6356,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z361 71),Z3827,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5038 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5574,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2888,Z6668,Z2888,Z2888⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4175 u20 20) u84 84),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u28 Z1398 28),(R (R Z5149 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2280,(R Z5821 u48 48),Z2280,Z2280⟩,⟨(R u28 Z3080 28),Z7105,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z678,Z4714,Z678,Z678⟩,⟨(R Z1734 u36 36),Z5272,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2521 57),Z6108,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3679,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z4933,Z1044,Z1044⟩,⟨Z1942,(R Z5460 u91 91),Z1942,Z1942⟩,⟨Z2752,(R Z6432 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R (R Z5064 u20 20) u84 84),Z1182,Z1182⟩,⟨(R Z2185 u110 110),(R Z5733 u48 48),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2936 57),Z6761,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z564,Z4233,Z564,Z564⟩,⟨Z1487,(R (R Z5168 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2308,Z5866,Z2308,Z2308⟩,⟨(R u126 Z3195 126),Z7292,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4761 u20 20) u48 48) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,⟨Z2596,(R Z6176 u80 80),Z2596,Z2596⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42166 ok42166)
